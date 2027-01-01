"""Choose registers and places on the stack for the instructions of a function, and write its text."""
from __future__ import annotations

import os
from copy import copy
from dataclasses import replace
from typing import Any, Iterable, Optional

from ..backed import as_list, items
from ..diagram import Unsupported
from ..partly import pairs_at
from ..shapes import ANY_SHAPE, kinds, rows
from . import holding, layout, placing
from .execute import SYSCALLS
from .convention import ARGUMENTS, SYSTEM
from .native import ARGS, NOT_EQUAL, PAIR, RESULTS, TOO_BIG, TOO_DEEP, Compiler, Function, TooMany, pair_count
from .moves import HIGH, NEVER, PARTS, REST, SPANS, WORD, gives_rest, left_over
from .lines import NAMES, NONE_WIDE, REGISTER, REGISTERS as POOL, SLOT, WIDE, name, shown, text
from .lines import moved as at_once
from .pieces import ADDRESSES, DEVICES, LINUX_CALLS, PLACES, SHORT, Held, Hints, Piece, outside
from .plan import after_each
from .select import Block, Op, Operand, Var, block, stores, variables

TROUBLE = 'rdx'
GIVEN, TO_LINUX = (as_list(REGISTER[r] for r in rs) for rs in (ARGS, SYSTEM))          # for placing.py: where the inputs of a call go
ORDER = as_list(range(1, len(POOL) + 1))         # in which registers are taken
NEW_ROWS = tuple('heap.array.' + n for n in ('store', 'store.over', 'store.parts', 'scan', 'scan.over', 'outer', 'rows', 'matmul', 'of'))     # they give a row that nobody else has
VECTORS = ('x86.movdqu.load', 'x86.movdqu.load.at', 'x86.pcmpeqb.x', 'x86.por.x', 'x86.pand.x')      # those that give 16 bytes
# 32 bytes, for the boxes of x86/vector/broad.chyp. `where` has the name of the lower half, and the text the name of the whole
BROAD = ('x86.vmovdqu.load', 'x86.vmovdqu.load.at', 'x86.vpcmpeqb.load.at', 'x86.vpor.load.at', 'x86.vpcmpeqb.y', 'x86.vpor.y', 'x86.vpand.y',
         'x86.vpshufb.y', 'x86.vpsrlw.four.y')

OTHER = {'e': 'ne', 'ne': 'e', 'l': 'ge', 'ge': 'l', 'g': 'le', 'le': 'g'}             # the opposite of a condition
SETS_ONE = 0                                     # for placing.py: it changes one register and the flags. 3 if it may change more
PLAIN = ('movq', 'leaq', 'addq', 'subq', 'imulq', 'andq', 'orq', 'xorq')       # they only change the register that they name last


# ------------------------------------------------------------ registers and text

def row_count(name: str) -> Any:
    """The function heap.array.keep or heap.array.drop, as a key."""
    return ('quote', 'heap.array.' + name), ('pair', 'number', 'mem')


def numbered(s: Any) -> list[bool]:
    """As `rows`, without the world."""
    return [r for r, k in zip(rows(s), kinds(s)) if k == 'number']


def operand(o: Operand) -> tuple[str, int]:
    """What an instruction works on, as holding.py takes it."""
    return ('v', o.number) if isinstance(o, Var) else ('n', o)


def given(os: Iterable[Operand]) -> Any:
    return as_list(map(operand, os))


def numbers(vs: Iterable[Var]) -> Any:
    return as_list(v.number for v in vs)


def written(c: Compiler, f: Function, ready: Optional[Writer] = None) -> str:
    """The text of a function."""
    labels = c.labels.copy()
    try:
        w = ready or Writer(c, f)
        text = w.run()
    except TooMany:
        c.labels = labels
        w = Writer(c, f, spill=True)
        text = w.run()
    c.hints[f.label] = w.hints()
    return text


class Writer:
    def __init__(self, c: Compiler, f: Function, spill: bool = False) -> None:
        """With `spill`, a piece that needs more numbers than there are registers keeps some on the stack."""
        self.c, self.f, self.spill = c, f, spill
        self.frame = 0                                             # how many this piece keeps there
        self.back: list[tuple[str, str, int]] = []                 # labels: from a piece with a frame, to, and its bytes
        self.blocks = {k: block(p) for k, p in f.pieces.items()}
        self.short: set[Any] = set()                               # the pieces that end before their end, see `cut_short`
        self.sure: set[int] = set()                                # steps that are made in any case, by id
        self.asked = {k: list(b.inputs) for k, b in self.blocks.items()}
        self.rows = {k: {v for v, r in zip(b.inputs, rows(k[0]) + rows(k[1])) if r} for k, b in self.blocks.items()}
        for b in self.blocks.values():
            b.ways = [pairs_at(outs, s) for outs, s in zip(b.outputs, self.handed(b.piece))]
        if c.reasons:
            self.cut_short()
        self.trim()
        for k, b in list(self.blocks.items()):
            self.count(k, b)
            self.settle(k, b)
        self.apart = self.limits()
        self.made: dict[Any, tuple[Any, Any, Any]] = {}             # piece -> its steps and `apart`, as holding.py takes them
        self.lines: list[str] = []
        self.placed: dict[Any, tuple[str, list[str]]] = {}         # piece -> its label and input registers
        self.compares: dict[Any, str] = {}                         # a piece that is only a test -> its first line
        self.jo = f'.L{f.label}.too.big'
        self.jne = f'.L{f.label}.not.equal'
        self.out = f'.L{f.label}.give.up'                          # when a function that it called gave up
        self.deep = f'.L{f.label}.too.deep'
        self.used: set[str] = set()                                # which of these three

    def hints(self) -> Hints:
        """Where the inputs of the pieces are, for readback.py, which does not believe it."""
        labels, sides = {}, {n: {k: {i for i, v in enumerate(vs) if v in self.apart[n][k]} for k, vs in self.asked.items()} for n in self.apart}
        for k, (label, regs) in self.placed.items():
            if k in self.asked:
                where = dict(zip(self.blocks[k].inputs, regs))
                labels[k] = label, [where.get(v) for v in self.asked[k]]
        return Hints(labels, sides['less'], sides['more'])

    def wanted(self) -> tuple[set[Var], set[int]]:
        """The numbers that somebody needs, and the steps without an answer that are made anyway."""
        sure = {v for vs in self.rows.values() for v in vs}      # each piece says itself that it does not need a row
        first = self.blocks[self.f.first]
        # a function gets all of its inputs, and has to say what it does not need
        sure |= {h.word for h in first.pairs if h.owned and h.word in first.inputs}
        # a call that may never end is made even if nobody needs its result. What it gives may be known without it, such as one name:
        # then it has no outputs, and only what goes in is needed
        silent = {id(op) for b in self.blocks.values() for op in b.ops if (op.box in self.c.running or id(op) in self.sure) and not op.outs}
        value = {v.number: v for b in self.blocks.values() for v in [*b.inputs, *variables(o for outs in b.outputs for o in outs), *(b.test.args if b.test else []),
                                                                    *(v for op in b.ops for v in [*op.outs, *op.args]), *(x for h in b.pairs for x in (h.word, h.kind))]
                 if isinstance(v, Var)}
        pieces = [(numbers(b.inputs),
                   (as_list((numbers(op.outs), (given(op.args), int(op.box in self.c.running or id(op) in self.sure))) for op in b.ops),
                    (self.exits(b), (given(b.test.args if b.test else []), as_list((h.word.number, operand(h.kind)) for h in b.pairs)))))
                  for b in self.blocks.values()]
        return {value[n] for n in items(holding.needed(as_list(pieces), numbers(sure)))}, silent

    def trim(self) -> None:
        """Drop what nobody needs, also what is only handed round a loop."""
        first = self.blocks[self.f.first]
        live, silent = self.wanted()
        self.given = list(first.inputs)          # a caller passes all of them
        for b in self.blocks.values():
            b.outputs = [[o for o, i in zip(outs, self.blocks[k].inputs) if i in live] if k is not None else outs
                         for outs, (k, _) in zip(b.outputs, b.piece.to or [(None, 0)])]
            b.ops = [op for op in b.ops if live & set(op.outs) or id(op) in silent]
            b.ways = [[(kind, word) for kind, word, i in way if k is None or self.blocks[k].inputs[i] in live]
                             for way, (k, _) in zip(b.ways, b.piece.to or [(None, 0)])]
        for b in self.blocks.values():
            b.outputs = [[o for o in outs if not (isinstance(o, Var) and o in b.world)] for outs in b.outputs]
            b.inputs = [v for v in b.inputs if v in live and v not in b.world]
        self.live = live
        self.world = set().union(*(b.world for b in self.blocks.values()))
        self.given = [v for v in self.given if v not in self.world]

    # --- numbers that never fit
    def cut_short(self) -> None:
        """End a piece where the program always stops: at a number that never fits in 64 bits, or after a call of a function that never
        comes back with an answer. Nothing after that place can run, so it is not written. What the code did before it stopped, it still
        does, in the same order: what can be seen from outside, and every check that comes before that."""
        live, silent = self.wanted()
        steps = {k: [op for op in b.ops if live & set(op.outs) or id(op) in silent] for k, b in self.blocks.items()}
        ends = {k: at for k, ops in steps.items() if (at := self.dead_end(ops)) is not None}
        if not ends:
            return
        self.short = set(ends)
        for k, b in self.blocks.items():
            b.ops = steps[k]
            if k not in ends:
                self.sure |= {id(op) for op in b.ops if self.checks(op) or self.seen(op)}
                continue
            at = ends[k]
            last = b.ops[at]
            called = [last] if last.box.startswith('call.') else []         # that one has put the reason in place
            kept, need, seen = called, variables(a for op in called for a in op.args), bool(called)
            for op in reversed(b.ops[:at]):
                if self.seen(op) or seen and self.checks(op) or need & set(op.outs):
                    kept, need, seen = [op, *kept], need | variables(op.args), seen or self.seen(op)
            self.sure |= {id(op) for op in kept}
            there = {*b.inputs, *(v for op in kept for v in op.outs)}
            calls = any(op.box.startswith(('call.', 'checked.')) for op in kept)
            b.pairs = [h for h in b.pairs if calls and h.word in there and variables([h.kind]) <= there]
            if not calls:
                self.rows[k] = set()
            b.ops, b.test, b.outputs, b.ways = kept, None, [[] if called else [TOO_BIG]], [[]]
            b.piece = replace(b.piece, end='stop', to=[], trouble=None if called else TOO_BIG)
        found, todo = {self.f.first}, [self.f.first]
        while todo:
            new = {k for k, _ in self.blocks[todo.pop()].piece.to} - found
            found |= new
            todo += new
        self.blocks = {k: b for k, b in self.blocks.items() if k in found}
        self.asked = {k: vs for k, vs in self.asked.items() if k in found}
        self.rows = {k: vs for k, vs in self.rows.items() if k in found}

    def dead_end(self, ops: list[Op]) -> Optional[int]:
        """The first of these steps that the program never gets past. None if something that can be seen from outside comes later
        and does not need it: then the diagram does not say which of the two is first."""
        known: Any = None
        for i, op in enumerate(ops):
            box = op.box.removesuffix('.jo')
            if box != op.box and box in NEVER:
                known = known or self.steps_of(ops)
                stops = holding.too_big(NEVER[box], *map(operand, op.args), known, WORD)
            else:
                stops = op.box.startswith('call.') and op.box[5:] in self.c.hopeless
            if stops:
                after = set(op.outs)
                for later in ops[i + 1:]:
                    if after & variables(later.args):
                        after |= set(later.outs)
                    elif self.seen(later):
                        return None
                return i
        return None

    def always_stops(self) -> bool:
        """Whether there is a number that never fits in some piece."""
        return any(self.dead_end(b.ops) is not None for b in self.blocks.values())

    def calls(self, labels: set[str]) -> bool:
        """Whether this function calls one of these."""
        return any(op.box.startswith('call.') and op.box[5:] in labels for b in self.blocks.values() for op in b.ops)

    def comes_back(self) -> bool:
        """Whether this function may give an answer."""
        return any(b.piece.end in ('ret', 'leave') for b in self.blocks.values())

    def called(self, op: Op) -> Optional[Function]:
        """The function that a step calls. It may be one that was left out since: a function with more numbers than registers is looked at
        again after that, with the calls behind a number that never fits."""
        return next(f for f in (*self.c.functions.values(), *self.c.behind.values()) if f.label == op.box.split('.', 1)[1]) if op.box.startswith(('call.', 'checked.')) else None

    def seen(self, op: Op) -> bool:
        """Whether it can be noticed that this step was made, even if nobody uses its answer: it writes, asks the system for something,
        may never end, or may stop the program for another reason than a number that does not fit. The functions of the heap can't."""
        if op.box.startswith(('syscall.', 'x86.cmpq.jne')) or op.box in DEVICES or outside(op.box) or op.box in self.c.running:
            return True
        f = self.called(op)
        if f is None or f.name.startswith('heap.') and not f.name.startswith('heap.run'):
            return False
        return bool({'mem', 'out'} & set(kinds(f.result) if f.result else ())) or not self.c.reasons.get(f.label, {0}) <= {TOO_BIG}

    def checks(self, op: Op) -> bool:
        """Whether the program may stop at this step."""
        return op.box.endswith(('.jo', '.jne')) or (f := self.called(op)) is not None and f.stops and op.box.startswith('call.')

    def steps_of(self, ops: list[Op]) -> Any:
        """The steps of a piece as holding.py takes them, to see in which range a number is."""
        made = {v: op for op in ops for v in op.outs[op.box == HIGH:]}          # not the lower half

        def look(o: Any) -> Any:
            op = made.get(o) if isinstance(o, Var) else None
            return (op.box, op.args) if op else o

        def what(op: Op) -> tuple[int, Any]:
            if op.box == 'x86.subq' and (d := left_over(look, op.outs[0])):
                return 6, given((op.args[1], d))
            return self.kind_of(op), given(op.args)
        return as_list((numbers(op.outs), what(op)) for op in ops)

    def kind_of(self, op: Op) -> int:
        if op.box.startswith('call.') and (f := self.called(op)) and gives_rest(f.first) and self.c.library(REST):
            return 6
        return SPANS.get(op.box.removesuffix('.jo'), 0)

    def needed(self) -> set[str]:
        """The boxes of this function that become instructions. A sum that always fits is without its .jo."""
        out = set()
        for self.key, b in self.blocks.items():
            out |= {op.box.removesuffix('.jo') if op.box.endswith('.jo') and self.fits(b, op.box, op.args) else op.box for op in b.ops}
            if b.test and b.test.box.endswith('.jne'):
                out.add(b.test.box)
            if self.short and b.piece.trouble == TOO_BIG:
                out.add('x86.addq.jo')           # it stops here for this reason, without a check
        return out

    # --- numbers that are not at the end of the range
    def limits(self) -> dict[str, dict[Any, set[Var]]]:
        """Which inputs of pieces are less than some number, or greater than one, on every way to the piece. Those are not
        the greatest or the least number that fits, so 1 can be added or subtracted without a look at the overflow flag:
        less_fits and more_fits in machine/limits.chyp."""
        # A piece on the way to another one has the same names for its inputs as the piece before it, where the number may
        # have been made just now. So a number is only known here as an input of one piece
        pieces = []
        for b in self.blocks.values():
            low: Operand = 0
            high: Operand = 0
            if b.test and b.test.test in ('l', 'g'):
                low, high = b.test.args[::-1] if b.test.test == 'l' else b.test.args
            pieces.append((numbers(b.inputs), (self.exits(b) if b.piece.to else 0, tuple(o.number if isinstance(o, Var) else 0 for o in (low, high)))))
        found = holding.limits(as_list(pieces), [*self.blocks].index(self.f.first) + 1, WORD)
        return {name: {k: {v for v in b.inputs if v.number in ns} for (k, b), ns in zip(self.blocks.items(), map(set, map(items, items(side))))}
                for name, side in zip(('less', 'more'), found)}

    def exits(self, b: Block) -> Any:
        """The places that a piece goes to, as numbers, and what each one gets."""
        number = {k: n for n, k in enumerate(self.blocks, 1)}
        return as_list((0 if k is None else number[k], given(outs)) for outs, (k, _) in zip(b.outputs, b.piece.to or [(None, 0)]))

    def fits(self, b: Block, box: str, args: list[Operand]) -> bool:
        """Whether this instruction in this piece can't give a number that is too big. A number that was made in the piece itself
        is only tested at its end."""
        if box not in ('x86.addq.jo', 'x86.subq.jo'):
            return False
        if self.key not in self.made:
            self.made[self.key] = (self.steps_of(b.ops),
                                   *(numbers(self.apart[n][self.key]) for n in ('less', 'more')))
        return bool(holding.fits(SPANS[box[:-3]], *map(operand, args), *self.made[self.key], WORD))

    # --- pairs in memory: who still needs them
    def handed(self, p: Piece) -> list[list[Any]]:
        """For each place that a piece goes to, the forms of what it gives there."""
        if p.to:
            return [list(k) for k, _ in p.to]
        if p.end == 'leave':
            return [[ANY_SHAPE, ANY_SHAPE] if p.goto else ['number', ANY_SHAPE]]
        return [[self.f.result]] if p.end == 'ret' else [[]]

    def settle(self, key: Any, b: Block) -> None:
        """Put in the calls of heap.keep and heap.drop. Whoever gets a pair, a piece or a function, has to drop it, or hand
        it on. A pair that was found in another one belongs to that one, so it is kept before it is handed on."""
        held: dict[Var, Held] = {}
        for h in b.pairs:
            held.setdefault(h.word, h)
        value = {v.number: v for v in [*b.inputs, *(v for op in b.ops for v in [*op.outs, *op.args]), *(o for w in b.ways for k, o, *_ in w for o in (k, o)),
                                       *(o for h in b.pairs for o in (h.word, h.kind))] if isinstance(v, Var)}

        def handed(way: Any) -> Any:
            return as_list((operand(kind), operand(word)) for kind, word in way)

        def meant(o: Any) -> Operand:
            return value[o[1]] if o[0] == 'v' else o[1]

        def done(plan: Any) -> list[Op]:
            ops = []
            for what, x in items(plan):
                if what == 'step':
                    ops.append(b.ops[x])
                    continue
                if what == 'open':
                    name, args = ('open.first', 'open.second', 'open')[x[0] - 1], [value[x[1]]]
                else:
                    kind, word = map(meant, x)
                    name, args = (what + '.pair', [word]) if kind == PAIR else (what, [kind, word])
                ops.append(Op('call.' + self.c.functions[pair_count(name)].label, [], args))
            return ops
        before, ends = holding.settled(
            numbers(b.inputs), as_list((numbers(op.outs), (numbers(variables(op.args)), handed(self.taken(op)))) for op in b.ops),
            as_list(map(handed, b.ways)), numbers(variables(b.test.args) if b.test else []),
            as_list((h.word.number, (operand(h.kind), (numbers(variables(h.inside)), (int(h.owned), 0 if h.part is None else h.part + 1)))) for h in held.values()))
        after = [done(way) for way in items(ends)]
        b.ops = done(before)
        if b.piece.end in ('stop', 'exit'):
            return
        if len(after) == 1:
            b.ops += after[0]
            return
        piece = copy(b.piece)
        piece.to = list(piece.to)
        for j, new in enumerate(after):
            if not new:
                continue
            # it is different for the two sides, so there is a piece on the way
            k, n = piece.to[j]
            outs = b.outputs[j]
            between = list(dict.fromkeys([o for o in outs if isinstance(o, Var)] + [o for op in new for o in op.args if isinstance(o, Var)]))
            p = Piece(self.blocks[k].piece.name, ['number'] * len(between), end='jump', to=[(k, n)])
            way = (key, j, 'way')
            self.blocks[way] = Block(p, between, new, None, [outs], b.world)
            b.outputs[j] = between
            piece.to[j] = way, len(between)
        b.piece = piece

    def taken(self, op: Op) -> list[tuple[Operand, Operand]]:
        """The pairs that a step hands on to a function: that one has to drop them."""
        if not op.box.startswith(('call.', 'checked.')):
            return []
        f = next(f for f in self.c.functions.values() if f.label == op.box.split('.', 1)[1])
        if f.name == 'heap.pair':
            return [(op.args[0], op.args[1]), (op.args[2], op.args[3])]
        return [(k, w) for k, w, _ in pairs_at(op.args, f.first)]

    # --- rows of numbers: who still needs them
    def count(self, key: Any, b: Block) -> None:
        """Say where one more place gets a row, and where one does not need it any more. Whoever gets a row, a piece
        or a function, has to say when it is done with it. Where it is not clear, the row is never freed."""
        steps = []
        for op in b.ops:
            called = op.box.startswith(('call.', 'checked.'))
            new = called or op.box.endswith(('.load', '.load.at', '.load.by8'))
            gives: list[Any] = []
            makes: list[Any] = []
            if called:
                f = next(f for f in self.c.functions.values() if f.label == op.box.split('.', 1)[1])
                args = [a for a in op.args if a not in b.world]
                gives = [a for a, r in zip(args, numbered(f.first[0]) + numbered(f.first[1])) if r and isinstance(a, Var)]
                if f.name in ('heap.array.store.over', 'heap.array.scan.over') and not set(args[-2:]) <= set(gives):
                    raise Unsupported(f'{b.piece.name} writes over an array that it does not read; please report this')
                out = [v for v in op.outs if v not in b.world][op.box.startswith('checked.'):]
                makes = out[:1] if f.name in NEW_ROWS else [v for v, r in zip(out, numbered(f.result)) if r]
            steps.append((numbers(op.outs), (numbers(variables(op.args)), (int(new), (numbers(gives), numbers(makes))))))
        ways: list[list[Var]] = []
        for outs, (k, _) in zip(b.outputs, b.piece.to or [(None, 0)]):
            if k is not None:
                ways.append([o for o, i in zip(outs, self.blocks[k].inputs) if i in self.rows[k] and isinstance(o, Var)])
            elif b.piece.end == 'ret':
                ways.append([o for o, r in zip(outs, numbered(self.f.result)) if r and isinstance(o, Var)])
        ends = variables([*(o for outs in b.outputs for o in outs), *(b.test.args if b.test else [])])
        value = {v.number: v for v in [*b.inputs, *(v for op in b.ops for v in op.outs), *(v for w in ways for v in w)]}
        plan = holding.rows_settled(numbers(b.inputs), numbers(v for v in b.inputs if v in self.rows[key]), as_list(steps), as_list(map(numbers, ways)), numbers(ends))
        b.ops = [b.ops[x] if what == 'step' else Op('call.' + self.c.functions[row_count(what)].label, [], [value[x]]) for what, x in items(plan)]

    # --- text
    def put(self, text: str) -> None:
        self.lines.append('\t' + text.replace(' ', '\t', 1))

    def run(self) -> str:
        if len(self.given) > len(ARGS):
            raise Unsupported(f'{self.f.name} is given more than {len(ARGS)} numbers')
        where = {v: r for v, r in zip(self.given, ARGS)}
        k = self.f.first
        b = self.blocks[k]
        regs = [where[v] for v in b.inputs]
        number = {k: n for n, k in enumerate(self.blocks, 1)}
        keys = [*self.blocks]
        labels: dict[Any, str] = {}              # those of the moves on the second way out of a piece
        # as layout.py takes it: where the inputs of the pieces are, what waits, what is written, and which are only a test
        state: Any = as_list([(number[k], as_list(map(REGISTER.get, regs)))]), (0, (as_list([number[k]]), 0))
        self.head(k, self.f.label, regs)
        if self.f.recurs:
            self.put('cmpq $stack.floor, %rsp')
            self.put(f'jb {self.deep}')
            self.used.add(self.deep)
            if any(to == k for x in self.blocks.values() for to, _ in x.piece.to):
                again = self.new_label(self.c.spoken(self.f.name) + '.loop')
                self.placed[k] = again, regs
                self.lines.append(again + ':')
        def spot(to: Any) -> str:
            return self.placed[keys[to[1] - 1]][0] if to[0] == 'at' else labels[to[1]]
        while True:
            b = self.blocks[k]
            ends = self.block(b, dict(zip(b.inputs, regs)))
            found = layout.after(number[k], as_list((number[to], given) for (to, _), given in zip(b.piece.to, items(ends))) if b.piece.to else 0,
                                 int(k in self.compares), state)
            if found == layout.MANY:
                raise TooMany(self.too_many())
            lines, (state, following) = found
            inputs = dict(items(state[0]))
            for word, x in items(lines):
                if word == 'name' and isinstance(x, int):
                    to = keys[x - 1]
                    name = self.blocks[to].piece.name
                    again = '.loop' if name.endswith('_loop_loop') and name in self.c.origin else ''
                    self.placed[to] = self.new_label(self.c.spoken(name) + again), [NAMES[r] for r in items(inputs[x])]
                elif word == 'name':
                    labels[x[1]] = self.new_label(self.c.spoken(self.blocks[self.blocks[keys[x[1] - 1]].piece.to[1][0]].piece.name) + '.go')
                elif word == 'label':
                    self.lines.append(spot(x) + ':')
                elif word == 'all':
                    self.move(items(x))
                elif word == 'jump':
                    self.put(f'jmp {spot(x)}')
                elif word == 'unless':
                    assert b.test
                    self.put(f'j{OTHER[b.test.test]} {spot(x)}')
                else:                            # the end of a round: test here, in place of a jump to the test (test_at_end in category/traced/turned.chyp)
                    at = keys[x[0] - 1]
                    test = self.blocks[at].test
                    assert test
                    self.lines.append(self.compares[at])
                    self.put(f'j{test.test} {self.placed[self.blocks[at].piece.to[0][0]][0]}')
                    self.put(f'jmp {spot(x[1])}')
            if following == 0:
                break
            k = keys[following[0] - 1]
            name, regs = self.placed[k]
            self.head(k, name, regs)
        for label, to, size in self.back:
            self.lines += [f'{label}:', f'\taddq\t${size}, %rsp', f'\tjmp\t{to}']
        if self.jo in self.used:
            self.lines.append(f'{self.jo}:')
            self.move([(REGISTER[TROUBLE], ('n', TOO_BIG))])
            self.put('ret')
        if self.jne in self.used:
            self.lines.append(f'{self.jne}:')
            self.move([(REGISTER[TROUBLE], ('n', NOT_EQUAL))])
            self.put('ret')
        if self.deep in self.used:
            self.lines.append(f'{self.deep}:')
            self.move([(REGISTER[TROUBLE], ('n', TOO_DEEP))])
            self.put('ret')
        if self.out in self.used:
            self.lines.append(f'{self.out}:')          # the reason is in place already
            self.put('ret')
        return '\n'.join(self.straight()[1:]) + '\n'

    def straight(self) -> list[str]:
        """The lines without jumps to what comes next anyway."""
        kept: list[str] = []
        following = ''                           # the label that comes next
        for l in reversed(self.lines):
            if following and l == f'\tjmp\t{following}':
                continue
            kept.append(l)
            if l and not l.startswith('#'):
                following = l[:-1] if l.endswith(':') else ''
        return kept[::-1]

    def head(self, k: Any, label: str, regs: list[str]) -> None:
        self.placed[k] = (label, regs)
        self.key = k                             # the piece that is being written
        self.lines += self.note(self.blocks[k].piece.name)
        self.lines.append(label + ':')

    def note(self, name: str) -> list[str]:
        """Which definition this comes from, and its text if that is short."""
        old = self.c.spoken(name)
        spot = self.c.where.get(old)
        if name.startswith('quote.'):
            return ['', f'# {self.c.spoken(name[6:])}, when it is run as a program that was in memory']
        if not spot:
            return ['', f'# {" or ".join(self.c.spoken(n) for n in name.split(".or."))}']
        path, line = spot
        with open(path) as f:
            lines = f.read().splitlines()
        said = f', as part of a loop: {name}' if name != old else ''
        return ['', f'# {old} ({os.path.basename(path)}, line {line}){said}', f'#     {lines[line - 1]}']

    def too_many(self) -> str:
        return f'{self.f.name} needs more than {len(POOL)} numbers at the same time, which is not supported yet'

    # --- one piece
    def block(self, b: Block, where: dict[Var, str]) -> Any:
        """Write a piece without the ways to others. Gives where the operands of each of those are then."""
        start = len(self.lines)
        found = self.straight_code(b, where)
        if self.frame:
            self.unframe(start)
        elif not b.ops and b.test and len(self.lines) == start + 1:
            self.compares[self.key] = self.lines[start]
        ends = [items(way) for way in items(found)]
        p = b.piece
        if p.end == 'ret':
            self.returns(ends[0])
        elif p.end == 'stop':
            self.move([(REGISTER[TROUBLE], o) for o in ends[0]])       # none if a function that it called has put it there
            self.put('ret')
        elif p.end == 'exit':
            self.move([(REGISTER['rdi'], ends[0][0]), (REGISTER['rax'], ('n', call_number('exit')))])
            self.put('syscall')
        elif p.end == 'halt':
            label = self.new_label('halt')       # some interrupts can't be turned off: wait again after those
            self.lines.append(label + ':')
            self.put('hlt')
            self.put(f'jmp {label}')
        elif p.end == 'leave':
            regs = ARGS if p.goto else ['rax', *ARGS]
            self.move(zip(map(REGISTER.get, regs), ends[0]))
            self.put('jmp ' + (p.goto or '*%rax'))
        return found

    def straight_code(self, b: Block, where: dict[Var, str]) -> Any:
        """Write the instructions of a piece, with what it compares at the end. Gives where the operands of each way out are then, as placing.py says it."""
        end = variables(o for outs in b.outputs for o in outs) | (variables(b.test.args) if b.test else set())
        now = after_each([(op.outs, variables(op.args) - b.world) for op in b.ops], end - b.world)
        steps = [self.step(b, op, later) for op, later in zip(b.ops, now[1:])]
        needed = [numbers(sorted(vs, key=hash)) for vs in now]
        if b.test:
            last = 0, (0, tuple(map(operand, b.test.args[1::-1])))
        found = placing.straight(
            as_list((i, (kind, ((as_list(args), rest), (numbers(outs), (numbers(sorted(variables(op.args) - b.world, key=hash)), (needed[i], needed[i + 1]))))))
                    for i, (op, (kind, args, outs, rest)) in enumerate(zip(b.ops, steps)) if kind != 'none'),
            as_list((v.number, REGISTER[r]) for v, r in where.items()), needed[-1], last if b.test else 0, as_list(map(given, b.outputs)), ORDER, int(self.spill))
        if found == 0:
            raise TooMany(self.too_many())
        lines, (ends, self.frame) = found
        broad = [i for i, op in enumerate(b.ops) if op.box in BROAD or op.box == 'x86.vpmovmskb.y']
        for l in reversed(items(lines)):
            _, (r, (word, x)) = l
            if word in ('ins', 'cmov', 'store', 'box'):
                i, args = x
                self.instruction(b, b.ops[i], args, r)
                if broad and i == broad[-1]:     # instructions on the lower halves are slow as long as the upper ones are in use
                    self.put('vzeroupper')
            elif word == 'cmp':
                self.put(f'cmpq {shown(x[1][1])}, {name(x[1][0])}')
            elif word == 'then':
                self.returned(b, b.ops[x])
            elif word == 'wmov':
                self.put(f'movdqa {name(x)}, {name(r)}')
            else:
                self.put(text(l, SLOT * self.frame))
        return ends

    def unframe(self, start: int) -> None:
        """The numbers on the stack are not needed any more. This keeps the flags as they are."""
        size = SLOT * self.frame
        for to in (self.jo, self.jne, self.out):
            here = [k for k in range(start, len(self.lines)) if self.lines[k].endswith('\t' + to)]
            if here:
                label = self.new_label(to[2:] + '.frame')
                self.back.append((label, to, size))
                for k in here:
                    self.lines[k] = self.lines[k].replace(to, label)
        self.lines.insert(start, f'\tsubq\t${size}, %rsp')
        self.put(f'leaq {size}(%rsp), %rsp')

    def new_label(self, name: str) -> str:
        return '.L' + self.c.label(name)

    def returns(self, outs: list[Any]) -> None:
        if len(outs) > len(RESULTS):
            raise Unsupported(f'{self.f.name} gives more than {len(RESULTS)} numbers')
        self.move(zip(map(REGISTER.get, RESULTS), outs))
        if self.f.stops:
            self.put(f'movq $0, %{TROUBLE}')
        self.put('ret')

    # --- one instruction
    def step(self, b: Block, op: Op, later: set[Var]) -> tuple[str, list[Any], list[Var], Any]:
        """What placing.py has to know about it: which kind of operation, what it works on, what it makes, and the rest."""
        box = op.box
        short = box.removeprefix('x86.')
        args = [operand(o) for o in op.args if o not in b.world]
        real = [v for v in op.outs if v not in b.world]
        alone = SETS_ONE if short.removesuffix('.jo') in PLAIN else 3
        if box.startswith(('call.', 'checked.')):
            self.no_vectors(b, box, later - set(op.outs))
            label = box.split('.', 1)[1]
            if label in self.c.wipes:            # a small one, and it is known which registers it uses
                return 'small', args[:len(ARGS)], [], (GIVEN, as_list(REGISTER[r] for r in POOL if r in self.c.wipes[label]))
            return 'call', args[:len(ARGS)], real, (GIVEN, int(box.startswith('checked.')))
        args = list(map(operand, op.args))
        if box in ('syscall.write', 'syscall.read'):
            return 'sys', [('n', call_number(box.split('.')[1])), *args[:3]], op.outs[:1], TO_LINUX
        if box in LINUX_CALLS:
            return 'sys', [('n', LINUX_CALLS[box]), *args[:-1]], op.outs[:1], TO_LINUX
        if outside(box):
            if len(args) - 1 > len(ARGUMENTS):
                raise Unsupported(f'{box} has more than {len(ARGUMENTS)} inputs, which is not supported yet')
            self.no_vectors(b, box, later)
            return 'lib', args[:-1], op.outs[:1], GIVEN
        if box in DEVICES:
            return 'dev', args[:len(DEVICES[box])], op.outs[:1] if box == 'x86.inb' else [], as_list(map(REGISTER.get, DEVICES[box]))
        if box in ('x86.cqto', 'x86.idivq'):
            return 'signs' if box == 'x86.cqto' else 'divides', args, op.outs, 0
        if box == HIGH:                          # the upper half goes to rdx, and the lower one, which nobody needs, to rax
            return 'mul', args, op.outs[1:2], REGISTER['rdx']
        if box == 'heap':
            return 'none', [], [], 0             # it is always there
        if box in PLACES or box.startswith(ADDRESSES):
            return 'load', [], real, (2, 0)
        if box in BROAD or box == 'x86.vpmovmskb.y':
            one = '.load' in box and not short.startswith('vmovdqu')
            if any(self.width(b, v) != 32 for v in ([] if '.load' in box and not one else op.args[:1] if one else op.args)):
                raise Unsupported(f'{self.f.name} gives a number that has not 32 bytes to {box}')
            if box == 'x86.vpmovmskb.y':
                return 'load', args, real, (3, 0)
            return 'wnew', [*args[:one], place(args[one:-1])] if '.load' in box else args, real, 0
        if box in VECTORS or box == 'x86.pmovmskb.x':
            if any(self.width(b, v) == 32 for v in op.args):
                raise Unsupported(f'{self.f.name} gives a number of 32 bytes to {box}, which takes 16')
            if '.load' in box:
                return 'wnew', [place(args[:-1])], real, 0
            return ('load', args, real, (3, 0)) if box == 'x86.pmovmskb.x' else ('wtwo', args[::-1], real, 0)
        if box.endswith(('.load', '.load.at', '.load.by8')):
            return 'load', [place(args[:-1])], real, (2 if alone == SETS_ONE else 3, 0)
        if stores(box):
            return 'store', [args[0], place(args[1:-1])], [], 3
        if box in PARTS:                         # the lower part of a register to a whole one, with its sign
            return 'load', args, real, (3, 0)
        if box == 'x86.cmpq.jne':
            return 'same', args[::-1], real, 0
        if box in ('x86.set', 'x86.cmovq'):      # the first two are compared, the source first
            compared = 0, (0, (args[1], args[0]))
            return ('set', args[2:3], real, compared) if box == 'x86.set' else ('pick', [args[3], args[2]], real, compared)
        # source, and the one that is written over
        return 'two', args[::-1], real, (int(box in self.c.picker.either), (0, (0, (0, (alone, 0)))))

    def width(self, b: Block, v: Operand) -> int:
        """How many bytes the register has where this number is."""
        box = next((op.box for op in b.ops if v in op.outs), '')
        return 32 if box in BROAD else 16 if box in VECTORS else SLOT

    def no_vectors(self, b: Block, box: str, later: set[Var]) -> None:
        """A function may change every 16-byte register, so none can be needed after it."""
        if any(self.width(b, v) > SLOT for v in later):
            raise Unsupported(f'{self.f.name} needs a number of 16 bytes after {box}, which is not supported yet')

    def instruction(self, b: Block, op: Op, on: Any, r: int) -> None:
        """Its text. `on` says where the things are that it works on, as in the lines of placing.py, and what it makes goes to register r."""
        box = op.box
        first = box.removeprefix('x86.').split('.')[0]
        if r == NONE_WIDE:
            raise Unsupported(f'{self.f.name} needs more than {len(WIDE)} numbers of {32 if box in BROAD else 16} bytes at the same time')
        out = name(r) if r > 0 else ''
        if box.startswith(('call.', 'checked.')):
            self.put(f'call {box.split(".", 1)[1]}')
        elif box.startswith('syscall.') or box in LINUX_CALLS:
            self.put('syscall')
        elif outside(box):                       # it wants the stack at a multiple of 16. So rsp is put on the stack twice, and one of them is where it is found after the call
            for line in ('pushq %rsp', 'pushq (%rsp)', 'andq $-16, %rsp', 'xorl %eax, %eax', f'call {box.split(".")[2]}', 'movq 8(%rsp), %rsp'):
                self.put(line)                   # eax: no decimals, for functions such as printf
        elif box in DEVICES:
            self.put({'x86.outb': 'outb %al, %dx', 'x86.outw': 'outw %ax, %dx', 'x86.inb': 'inb %dx, %al', 'x86.cli': 'cli'}[box])
        elif box == 'x86.cqto':
            self.put('cqto')
        elif box in ('x86.idivq', HIGH):
            self.put(f'{first} {name(on)}')
        elif box in PLACES or box.startswith(ADDRESSES):
            self.put(f'leaq {PLACES.get(box) or self.c.address(box)}(%rip), {out}')
        elif box in ('x86.vpmovmskb.y', 'x86.pmovmskb.x'):
            self.put(f'{first} {shown(on) if box == "x86.pmovmskb.x" else whole(on)}, {name(r, 32)}')
        elif box in BROAD:
            self.put(f'{first} ' + ', '.join([*(['$4'] if '.four.' in box else []), *map(whole, items(on)[::-1] if '.load' in box else items(on)), whole(('r', r))]))
        elif '.load' in box:
            self.put(f'{first} {shown(items(on)[0] if box in VECTORS else on, times=8 if box.endswith(".by8") else 1)}, {out}')
        elif stores(box):
            self.put(f'{first} {shown(on[0], SHORT.get(first, WORD))}, {shown(on[1], times=8 if box.endswith(".by8") else 1)}')
        elif box == 'x86.cmpq.jne':
            self.put(f'jne {self.jne}')
            self.used.add(self.jne)
        elif box in PARTS:
            self.put(f'{first} {shown(on, PARTS[box])}, {out}')
        elif box == 'x86.set':
            self.put(f'set{op.test} {name(r, 8)}')
        elif box == 'x86.cmovq':
            self.put(f'cmov{op.test}q {name(on[1])}, {out}')
        else:
            full = box[len('x86.'):] if box not in VECTORS else first
            self.put(f'{full.removesuffix(".jo")} {shown(on)}, {out}')
            if full.endswith('.jo') and not self.fits(b, box, op.args):
                self.put(f'jo {self.jo}')
                self.used.add(self.jo)

    def returned(self, b: Block, op: Op) -> None:
        """After a call: whether it stopped."""
        f = next(f for f in self.c.functions.values() if f.label == op.box.split('.', 1)[1])
        if not f.stops or self.short and f.label in self.c.hopeless and op is b.ops[-1] and b.outputs == [[]]:
            return
        given = [v for v in op.outs if v not in b.world][1:]
        if not op.box.startswith('checked.'):
            self.put(f'cmpq $0, %{TROUBLE}')
            self.put(f'jne {self.out}')
            self.used.add(self.out)
        elif given and not self.asked_at_once(b, op, given):       # it stopped somewhere on its way: what it gives is 0 then, as in process.chyp
            label = self.new_label('went_well')
            self.put(f'cmpq $0, %{TROUBLE}')
            self.put(f'je {label}')
            for r in RESULTS[:len(given)]:
                self.put(f'movq $0, %{r}')
            self.lines.append(label + ':')

    def asked_at_once(self, b: Block, op: Op, given: list[Var]) -> bool:
        """Whether the piece ends with a test if it stopped, and what it gives is only used if not."""
        if op is not b.ops[-1] or not b.test or b.test.test not in ('e', 'ne') or not any(a is op.outs[0] for a in b.test.args) or 0 not in b.test.args:
            return False
        return not variables(b.outputs[b.test.test == 'e']) & set(given)

    def move(self, moves: Iterable[tuple[int, Any]]) -> None:
        """Set several registers at once."""
        for line in at_once(moves):
            self.put(line)


def place(args: list[Any]) -> Any:
    """A place in memory: an address, and perhaps a distance from there, or an index."""
    return 'm', (args[0], args[1] if len(args) > 1 else 0)


def whole(o: Any) -> str:
    """An operand of an instruction on 32 bytes."""
    return shown(o).replace('%xmm', '%ymm')


def call_number(name: str) -> int:
    return {'read': 0, **{n: k for k, n in SYSCALLS.items()}}[name]
