"""Choose registers and places on the stack for the instructions of a function, and write its text."""
from __future__ import annotations

import os
import re
from copy import copy
from typing import Any, Iterable, Optional

from ..backed import as_list, items
from ..diagram import Unsupported
from ..partly import pairs_at
from ..shapes import ANY_SHAPE, kinds, rows
from . import allot, holding, layout
from .execute import SYSCALLS
from .native import ARGS, NOT_EQUAL, NUMBER, PAIR, RESULTS, TOO_BIG, TOO_DEEP, Compiler, Function, TooMany, pair_count
from .moves import PARTS, SPANS, in_order, set_number
from .pieces import ADDRESSES, CLIB, DEVICES, LINUX_CALLS, PLACES, SHORT, Held, Hints, Piece, outside
from .plan import after_each
from .registers import REG
from .select import Block, Op, Operand, Var, block, stores, variables

TROUBLE = 'rdx'
NEW_ROWS = tuple('heap.array.' + n for n in ('store', 'store.over', 'store.parts', 'scan', 'scan.over', 'outer', 'matmul', 'of'))     # they give a row that nobody else has
POOL = ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rbx', 'rbp', 'r12', 'r13', 'r14', 'r15']
KEEPS = ['rbx', 'rbp', 'r12', 'r13', 'r14', 'r15']      # a C function gives these back as they were
GIVES = ['rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9']         # and has its inputs here
WIDE = [f'xmm{k}' for k in range(16)]             # for the boxes of x86/vector/whole.chyp
VECTORS = ('x86.movdqu.load', 'x86.movdqu.load.at', 'x86.pcmpeqb.x', 'x86.por.x', 'x86.pand.x')      # those that give 16 bytes
# 32 bytes, for the boxes of x86/vector/broad.chyp. `where` has the name of the lower half, and the text the name of the whole
BROAD = ('x86.vmovdqu.load', 'x86.vmovdqu.load.at', 'x86.vpcmpeqb.load.at', 'x86.vpor.load.at', 'x86.vpcmpeqb.y', 'x86.vpor.y', 'x86.vpand.y',
         'x86.vpshufb.y', 'x86.vpsrlw.four.y')
SMALL = {r: {bits: n for n, (whole, bits) in REG.items() if whole == r and not (bits == 8 and n in ('ah', 'bh', 'ch', 'dh'))}
         for r in POOL}

NAMES = ['', *POOL, '', *WIDE, '']                # the registers as allot.py numbers them
NONE_LEFT, NONE_WIDE, ON_STACK = 16, 33, 101
OTHER = {'e': 'ne', 'ne': 'e', 'l': 'ge', 'g': 'le'}             # the opposite of a condition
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
        self.asked = {k: list(b.inputs) for k, b in self.blocks.items()}
        self.rows = {k: {v for v, r in zip(b.inputs, rows(k[0]) + rows(k[1])) if r} for k, b in self.blocks.items()}
        for b in self.blocks.values():
            b.ways = [pairs_at(outs, s) for outs, s in zip(b.outputs, self.handed(b.piece))]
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

    def trim(self) -> None:
        """Drop what nobody needs, also what is only handed round a loop."""
        sure = {v for vs in self.rows.values() for v in vs}      # each piece says itself that it does not need a row
        first = self.blocks[self.f.first]
        # a function gets all of its inputs, and has to say what it does not need
        sure |= {h.word for h in first.pairs if h.owned and h.word in first.inputs}
        # a call that may never end is made even if nobody needs its result. What it gives may be known without it, such as one name:
        # then it has no outputs, and only what goes in is needed
        silent = {id(op) for b in self.blocks.values() for op in b.ops if op.box in self.c.running and not op.outs}
        value = {v.number: v for b in self.blocks.values() for v in [*b.inputs, *variables(o for outs in b.outputs for o in outs), *(b.test.args if b.test else []),
                                                                    *(v for op in b.ops for v in [*op.outs, *op.args]), *(x for h in b.pairs for x in (h.word, h.kind))]
                 if isinstance(v, Var)}
        pieces = [(numbers(b.inputs),
                   (as_list((numbers(op.outs), (given(op.args), int(op.box in self.c.running))) for op in b.ops),
                    (self.exits(b), (given(b.test.args if b.test else []), as_list((h.word.number, operand(h.kind)) for h in b.pairs)))))
                  for b in self.blocks.values()]
        live = {value[n] for n in items(holding.needed(as_list(pieces), numbers(sure)))}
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

    def needed(self) -> set[str]:
        """The boxes of this function that become instructions. A sum that always fits is without its .jo."""
        out = set()
        for self.key, b in self.blocks.items():
            out |= {op.box.removesuffix('.jo') if op.box.endswith('.jo') and self.fits(b, op.box, op.args) else op.box for op in b.ops}
            if b.test and b.test.box.endswith('.jne'):
                out.add(b.test.box)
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
        found = holding.limits(as_list(pieces), [*self.blocks].index(self.f.first) + 1)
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
            self.made[self.key] = (as_list((numbers(op.outs), (SPANS.get(op.box.removesuffix('.jo'), 0), given(op.args))) for op in b.ops),
                                   *(numbers(self.apart[n][self.key]) for n in ('less', 'more')))
        return bool(holding.fits(SPANS[box[:-3]], *map(operand, args), *self.made[self.key]))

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
        state: Any = as_list([(number[k], as_list(map(NAMES.index, regs)))]), (0, (as_list([number[k]]), 0))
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
                    self.placed[to] = self.new_label(self.c.spoken(name) + again), [self.name(r) for r in items(inputs[x])]
                elif word == 'name':
                    labels[x[1]] = self.new_label(self.c.spoken(self.blocks[self.blocks[keys[x[1] - 1]].piece.to[1][0]].piece.name) + '.go')
                elif word == 'label':
                    self.lines.append(spot(x) + ':')
                elif word == 'all':
                    self.move([(self.name(to), self.named(o)) for to, o in items(x)])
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
            self.put(set_number(TOO_BIG, TROUBLE))
            self.put('ret')
        if self.jne in self.used:
            self.lines.append(f'{self.jne}:')
            self.put(set_number(NOT_EQUAL, TROUBLE))
            self.put('ret')
        if self.deep in self.used:
            self.lines.append(f'{self.deep}:')
            self.put(set_number(TOO_DEEP, TROUBLE))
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
        ends = [[self.named(o) for o in items(way)] for way in items(found)]
        p = b.piece
        if p.end == 'ret':
            self.returns(ends[0])
        elif p.end == 'stop':
            self.move([(TROUBLE, ends[0][0])])
            self.put('ret')
        elif p.end == 'exit':
            self.move([('rdi', ends[0][0]), ('rax', call_number('exit'))])
            self.put('syscall')
        elif p.end == 'halt':
            label = self.new_label('halt')       # some interrupts can't be turned off: wait again after those
            self.lines.append(label + ':')
            self.put('hlt')
            self.put(f'jmp {label}')
        elif p.end == 'leave':
            regs = ARGS if p.goto else ['rax', *ARGS]
            self.move([*zip(regs, ends[0])])
            self.put('jmp ' + (p.goto or '*%rax'))
        return found

    def straight_code(self, b: Block, where: dict[Var, str]) -> Any:
        """Write the instructions of a piece, with what it compares at the end. Gives where the operands of each way out are then, as allot.py says it."""
        end = variables(o for outs in b.outputs for o in outs) | (variables(b.test.args) if b.test else set())
        now = after_each([(op.outs, variables(op.args) - b.world) for op in b.ops], end - b.world)
        steps = [self.step(b, op, later) for op, later in zip(b.ops, now[1:])]
        lines, (ends, self.frame) = allot.straight(
            as_list((numbers(sorted(variables(op.args) - b.world, key=hash)), (kind, (given(args), (numbers(outs), rest))))
                    for op, (kind, args, outs, rest) in zip(b.ops, steps)),
            as_list(numbers(sorted(vs, key=hash)) for vs in now), as_list((v.number, NAMES.index(r)) for v, r in where.items()),
            given(b.test.args) if b.test else 0, as_list(map(given, b.outputs)), int(self.spill))
        broad = [i for i, op in enumerate(b.ops) if op.box in BROAD or op.box == 'x86.vpmovmskb.y']
        for word, (r, rest) in items(lines):
            if word == 'box':
                i, (args, out) = rest
                self.instruction(b, b.ops[i], [self.name(a[1]) if a[0] == 'r' else a[1] for a in items(args)], self.name(out, b.ops[i].box) if out else '')
                if broad and i == broad[-1]:     # instructions on the lower halves are slow as long as the upper ones are in use
                    self.put('vzeroupper')
            elif word == 'mov':
                self.put(f'movq %{self.name(rest)}, %{self.name(r)}')
            elif word == 'put':
                self.put(set_number(rest, self.name(r)))
            elif word == 'cmp':
                self.put(f'cmpq {self.text(rest)}, %{self.name(r)}')
            elif word == 'all':
                self.move([(self.name(to), self.named(o)) for to, o in items(rest)])
            elif word in ('push', 'pop'):
                self.put(f'{word}q %{self.name(rest)}')
            elif word == 'then':
                self.returned(b, b.ops[rest])
            elif word == 'wide':
                self.put(f'movdqa %{self.name(rest[1])}, %{self.name(rest[0])}')
            elif word == 'store':
                self.put(f'movq %{self.name(rest[0])}, {8 * (rest[1] - ON_STACK)}(%rsp)')
            else:
                self.put(f'movq {8 * (rest - ON_STACK)}(%rsp), %{self.name(r)}')
        return ends

    def name(self, r: int, box: str = '') -> str:
        if r == NONE_LEFT:
            raise TooMany(self.too_many())
        if r == NONE_WIDE:
            raise Unsupported(f'{self.f.name} needs more than {len(WIDE)} numbers of {32 if box in BROAD else 16} bytes at the same time')
        return NAMES[r]

    def named(self, o: Any) -> Any:
        """An operand, where allot.py puts it: the name of a register, or a number."""
        return self.name(o[1]) if o[0] == 'r' else o[1]

    def text(self, o: Any) -> str:
        return f'%{self.name(o[1])}' if o[0] == 'r' else f'${o[1]}'

    def unframe(self, start: int) -> None:
        """The numbers on the stack are not needed any more. This keeps the flags as they are."""
        size = 8 * self.frame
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
        self.move([*zip(RESULTS, outs)])
        if self.f.stops:
            self.put(f'movq $0, %{TROUBLE}')
        self.put('ret')

    # --- one instruction
    def step(self, b: Block, op: Op, later: set[Var]) -> tuple[str, list[Operand], list[Var], Any]:
        """What allot.py has to know about it: which kind of instruction, what it works on, what it makes, and the rest."""
        box, args = op.box, op.args
        name = box.removeprefix('x86.')
        real = [v for v in op.outs if v not in b.world]
        if box.startswith(('call.', 'checked.')):
            self.no_vectors(b, box, later - set(op.outs))
            args = [a for a in args if a not in b.world][:len(ARGS)]
            label = box.split('.', 1)[1]
            if label in self.c.wipes:            # a small one, and it is known which registers it uses
                return 'small', args, [], as_list(NAMES.index(r) for r in POOL if r in self.c.wipes[label])
            return 'call', args, real, int(box.startswith('checked.'))
        if box in ('syscall.write', 'syscall.read'):
            return 'sys', [call_number(box.split('.')[1]), *args[:3]], op.outs[:1], 0
        if box in LINUX_CALLS:
            return 'sys', [LINUX_CALLS[box], *args[:-1]], op.outs[:1], 0
        if outside(box):
            if len(args) - 1 > len(GIVES):
                raise Unsupported(f'{box} has more than {len(GIVES)} inputs, which is not supported yet')
            self.no_vectors(b, box, later)
            return 'lib', args[:-1], op.outs[:1], 0
        if box in DEVICES:
            return 'dev', args[:len(DEVICES[box])], op.outs[:1] if box == 'x86.inb' else [], as_list(map(NAMES.index, DEVICES[box]))
        if box in ('x86.cqto', 'x86.idivq'):
            return 'signs' if box == 'x86.cqto' else 'div', args, op.outs, 0
        if box == 'heap':
            return 'none', [], [], 0             # it is always there
        if box in PLACES or box.startswith(ADDRESSES):
            return 'place', [], real, 0
        if box in BROAD or box == 'x86.vpmovmskb.y':
            one = '.load' in box and not name.startswith('vmovdqu')
            if any(self.width(b, v) != 32 for v in ([] if '.load' in box and not one else args[:1] if one else args)):
                raise Unsupported(f'{self.f.name} gives a number that has not 32 bytes to {box}')
            return ('wload', args[:-1], real, int(one)) if '.load' in box else ('part' if box == 'x86.vpmovmskb.y' else 'wnew', args, real, 0)
        if box in VECTORS or box == 'x86.pmovmskb.x':
            if any(self.width(b, v) == 32 for v in args):
                raise Unsupported(f'{self.f.name} gives a number of 32 bytes to {box}, which takes 16')
            return ('wload', args[:-1], real, 0) if '.load' in box else ('part' if box == 'x86.pmovmskb.x' else 'wtwo', args, real, 0)
        if box.endswith(('.load', '.load.at', '.load.by8')):
            return 'load', args[:-1], real, int(name.split('.')[0] in PLAIN)
        if stores(box):
            return 'save', args[:-1], [], 0
        if box in PARTS:                         # the lower part of a register to a whole one, with its sign
            return 'part', args, real, 0
        if box in ('x86.cmpq.jne', 'x86.set', 'x86.cmovq'):
            return {'x86.cmpq.jne': 'same', 'x86.set': 'set', 'x86.cmovq': 'choose'}[box], args, real, 0
        return 'two', args, real, (int(box in self.c.picker.either), int(name.removesuffix('.jo') in PLAIN))

    def width(self, b: Block, v: Operand) -> int:
        """How many bytes the register has where this number is."""
        box = next((op.box for op in b.ops if v in op.outs), '')
        return 32 if box in BROAD else 16 if box in VECTORS else 8

    def no_vectors(self, b: Block, box: str, later: set[Var]) -> None:
        """A function may change every 16-byte register, so none can be needed after it."""
        if any(self.width(b, v) > 8 for v in later):
            raise Unsupported(f'{self.f.name} needs a number of 16 bytes after {box}, which is not supported yet')

    def instruction(self, b: Block, op: Op, args: list[Any], out: str) -> None:
        """Its text. What it works on is in these registers, or a constant, and what it makes goes to `out`."""
        box = op.box
        name = box.removeprefix('x86.').split('.')[0]
        if box.startswith(('call.', 'checked.')):
            self.put(f'call {box.split(".", 1)[1]}')
        elif box.startswith('syscall.') or box in LINUX_CALLS:
            self.put('syscall')
        elif outside(box):                       # it wants the stack at a multiple of 16. So rsp is put on the stack twice, and one of them is where it is found after the call
            for text in ('pushq %rsp', 'pushq (%rsp)', 'andq $-16, %rsp', 'xorl %eax, %eax', f'call {box.split(".")[2]}', 'movq 8(%rsp), %rsp'):
                self.put(text)                   # eax: no decimals, for functions such as printf
        elif box in DEVICES:
            self.put({'x86.outb': 'outb %al, %dx', 'x86.outw': 'outw %ax, %dx', 'x86.inb': 'inb %dx, %al', 'x86.cli': 'cli'}[box])
        elif box == 'x86.cqto':
            self.put('cqto')
        elif box == 'x86.idivq':
            self.put(f'idivq %{args[0]}')
        elif box in PLACES or box.startswith(ADDRESSES):
            self.put(f'leaq {PLACES.get(box) or self.c.address(box)}(%rip), %{out}')
        elif box in ('x86.vpmovmskb.y', 'x86.pmovmskb.x'):
            self.put(f'{name} %{args[0] if box == "x86.pmovmskb.x" else "y" + args[0][1:]}, %{SMALL[out][32]}')
        elif box in BROAD:
            wide, rest = args, ['$4'] if '.four.' in box else []
            if '.load' in box:
                one = name != 'vmovdqu'          # the first one is a wide register, and the rest a place in memory
                wide, rest = args[:one], [address(args[one:], box)]
            self.put(f'{name} ' + ', '.join([*rest, *(f'%y{r[1:]}' for r in [*wide, out])]))
        elif '.load' in box:
            self.put(f'{name} {address(args, box)}, %{out}')
        elif box in VECTORS:
            self.put(f'{name} %{args[0]}, %{out}')
        elif stores(box):
            value = f'${args[0]}' if isinstance(args[0], int) else '%' + (SMALL[args[0]][SHORT[name]] if name in SHORT else args[0])
            self.put(f'{name} {value}, {address(args[1:], box)}')
        elif box == 'x86.cmpq.jne':
            self.put(f'jne {self.jne}')
            self.used.add(self.jne)
        elif box in PARTS:
            self.put(f'{name} %{SMALL[args[0]][PARTS[box]]}, %{out}')
        elif box == 'x86.set':
            self.put(f'set{op.test} %{SMALL[out][8]}')
        elif box == 'x86.cmovq':
            self.put(f'cmov{op.test}q %{args[0]}, %{out}')
        else:
            whole = box[len('x86.'):]
            self.put(f'{whole.removesuffix(".jo")} {"%" if isinstance(args[0], str) else "$"}{args[0]}, %{out}')
            if whole.endswith('.jo') and not self.fits(b, box, op.args):
                self.put(f'jo {self.jo}')
                self.used.add(self.jo)

    def returned(self, b: Block, op: Op) -> None:
        """After a call: whether it stopped."""
        f = next(f for f in self.c.functions.values() if f.label == op.box.split('.', 1)[1])
        if not f.stops:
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

    def move(self, moves: list[tuple[str, Any]]) -> None:
        """Set several registers at once."""
        for line in in_order(moves):
            self.put(line)


def address(args: list[Any], box: str) -> str:
    """A place in memory: an address, and perhaps a distance from there, or 8 times an index."""
    if len(args) == 1:
        return f'(%{args[0]})'
    return f'{args[1]}(%{args[0]})' if isinstance(args[1], int) else f'(%{args[0]},%{args[1]}{",8" * box.endswith(".by8")})'


def call_number(name: str) -> int:
    return {'read': 0, **{n: k for k, n in SYSCALLS.items()}}[name]
