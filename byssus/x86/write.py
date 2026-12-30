"""Choose registers and places on the stack for the instructions of a function, and write its text."""
from __future__ import annotations

import os
import re
from copy import copy
from typing import Any, Optional

from ..diagram import Unsupported
from ..partly import pairs_at
from ..shapes import ANY_SHAPE, kinds, rows
from .execute import SYSCALLS
from .native import ARGS, NOT_EQUAL, NUMBER, PAIR, RESULTS, TOO_BIG, TOO_DEEP, Compiler, Function, TooMany, pair_count
from .moves import PARTS, SPANS, in_order, set_number, span
from .pieces import ADDRESSES, CLIB, DEVICES, LINUX_CALLS, PLACES, SHORT, Held, Hints, Piece, outside
from .plan import after_each, free, homes, soonest
from .registers import REG
from .select import Block, Op, Operand, Var, block, stores, variables
from .users import hand, origins, outlast, reached, several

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


# ------------------------------------------------------------ registers and text

def row_count(name: str) -> Any:
    """The function heap.array.keep or heap.array.drop, as a key."""
    return ('quote', 'heap.array.' + name), ('pair', 'number', 'mem')


def numbered(s: Any) -> list[bool]:
    """As `rows`, without the world."""
    return [r for r, k in zip(rows(s), kinds(s)) if k == 'number']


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
        self.tests: dict[int, tuple[str, str, str, str]] = {}      # a block that is only a test -> its text: compare, jump, where to, and else
        self.lines: list[str] = []
        self.placed: dict[Any, tuple[str, list[str]]] = {}         # piece -> its label and input registers
        self.waiting: list[Any] = []
        self.done: set[Any] = set()                                # pieces that are written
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
        live: set[Var] = set().union(*self.rows.values())      # each piece says itself that it does not need a row
        first = self.blocks[self.f.first]
        # a function gets all of its inputs, and has to say what it does not need
        live |= {h.word for h in first.pairs if h.owned and h.word in first.inputs}
        # a call that may never end is made even if nobody needs its result
        live |= {op.outs[0] for b in self.blocks.values() for op in b.ops if op.box in self.c.running and op.outs}
        # what it gives may be known without it, such as one name. Then it has no outputs, and only what goes in is needed
        silent = {id(op) for b in self.blocks.values() for op in b.ops if op.box in self.c.running and not op.outs}
        live |= variables([a for b in self.blocks.values() for op in b.ops if id(op) in silent for a in op.args])
        leads: dict[Var, set[Var]] = {}          # a number -> what it is made from, here or in the pieces before
        for b in self.blocks.values():
            for outs, (k, _) in zip(b.outputs, b.piece.to or [(None, 0)]):
                if k is None:
                    live |= variables(outs)
                else:
                    for o, i in zip(outs, self.blocks[k].inputs):
                        leads.setdefault(i, set()).update(variables([o]))
            live |= variables(b.test.args) if b.test else set()
            for op in b.ops:
                for v in op.outs:
                    leads.setdefault(v, set()).update(variables(op.args))
            for h in b.pairs:
                leads.setdefault(h.word, set()).update(variables([h.kind]))
        value = {v.number: v for v in live.union(leads, *leads.values())}
        live = {value[n] for n in reached(sorted(v.number for v in live), [(v.number, sorted(w.number for w in ws)) for v, ws in leads.items()])}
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
        ways: dict[tuple[Any, Var], list[tuple[Any, Operand, set[Var], set[Var]]]] = {}
        for at, b in self.blocks.items():
            for j, (outs, (k, _)) in enumerate(zip(b.outputs, b.piece.to)):
                less: set[Var] = set()
                more: set[Var] = set()
                if b.test and j == 0 and b.test.test in ('l', 'g'):
                    low, high = b.test.args[::-1] if b.test.test == 'l' else b.test.args
                    less, more = variables([low]), variables([high])
                for i, o in zip(self.blocks[k].inputs, outs):
                    ways.setdefault((k, i), []).append((at, o, less, more))
        out: dict[str, dict[Any, set[Var]]] = {}
        for name, side, end in (('less', 2, 2**63 - 1), ('more', 3, -2**63)):
            good = {(k, v) for k, v in ways if k != self.f.first}
            while bad := {v for v in good if not all(way[1] != end if isinstance(way[1], int) else way[1] in way[side] or way[:2] in good
                                                     for way in ways[v])}:
                good -= bad
            out[name] = {k: {v for at, v in good if at == k} for k in self.blocks}
        return out

    def fits(self, b: Block, box: str, args: list[Operand]) -> bool:
        """Whether this instruction in this piece can't give a number that is too big. A number that was made in the piece itself
        is only tested at its end."""
        source, to = args
        if box in ('x86.addq.jo', 'x86.subq.jo') and span(box[:-3], *(self.span(b, o) for o in args)):
            return True
        less, more = (self.apart[n][self.key] for n in ('less', 'more'))
        if box == 'x86.addq.jo':
            return source == 1 and to in less or to == 1 and source in less
        return box == 'x86.subq.jo' and source == 1 and to in more

    def span(self, b: Block, o: Operand, deep: int = 4) -> Optional[tuple[int, int]]:
        """The least and the greatest number that this can be, if that is seen in the piece itself."""
        if isinstance(o, int):
            return o, o
        op = next((op for op in b.ops if o in op.outs), None)
        if op is None or deep == 0 or op.box.removesuffix('.jo') not in SPANS:
            return None
        return span(op.box.removesuffix('.jo'), *(self.span(b, a, deep - 1) for a in op.args[:2]))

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
            held.setdefault(h.word, copy(h))
        end = len(b.ops)
        given: list[list[tuple[Operand, Operand]]] = []          # for each step, the pairs that it hands on
        last: dict[Var, int] = {}                # the last step that needs it
        born = {v: -1 for v in b.inputs}
        for i, op in enumerate(b.ops):
            given.append(self.taken(op))
            last.update(dict.fromkeys(variables(op.args), i))
            born.update(dict.fromkeys(op.outs, i))
        last.update(dict.fromkeys(variables(w for way in b.ways for _, w in way) | (variables(b.test.args) if b.test else set()), end))
        # Where a pair ends and its parts are handed on, they can move out of it
        handed = [(i, w) for i, way in enumerate([*given, *b.ways]) for _, w in way]
        opened: dict[int, list[Op]] = {}
        for h in [h for h in held.values() if h.owned and h.kind == PAIR and h.word in born and all(w is not h.word for _, w in handed)]:
            found = [c for c in held.values() if h.word in c.inside and c.word in last]
            out = {c.part: c for c in found if c.part is not None and c.kind != NUMBER and any(w is c.word for _, w in handed)}
            apart = [c.word for c in out.values()]
            at = outlast([h.word.number], [(v.number, i) for v, i in last.items()],
                         [(c.word.number, sorted(v.number for v in variables(c.inside))) for c in held.values() if c.word not in apart])[0]
            if out and at < min(min(i, end) for i, w in handed if any(w is c.word for c in out.values())):
                name = 'open' if len(out) == 2 else 'open.first' if 0 in out else 'open.second'
                opened.setdefault(at, []).append(Op('call.' + self.c.functions[pair_count(name)].label, [], [h.word]))
                h.owned = False
                for c in out.values():
                    c.owned, c.inside = True, []
        # a pair is needed as long as what was found in it
        whole = [(h, sorted(variables(h.inside), key=hash)) for h in held.values()]
        names = list(dict.fromkeys([*last, *(v for _, vs in whole for v in vs)]))
        steps = outlast([v.number for v in names], [(v.number, i) for v, i in last.items()], [(h.word.number, [v.number for v in vs]) for h, vs in whole])
        last = {v: i for v, i in zip(names, steps) if i >= 0}

        def call(name: str, kind: Operand, word: Var) -> list[Op]:
            if isinstance(kind, int) and kind != PAIR:
                return []
            name, args = (name + '.pair', [word]) if kind == PAIR else (name, [kind, word])
            return [Op('call.' + self.c.functions[pair_count(name)].label, [], args)]

        words = {h.word.number: h for h in held.values()}
        counted = [(n, (int(h.owned and h.word in born), last.get(h.word, born.get(h.word, -1)))) for n, h in words.items()]

        def handed_on(way: list[tuple[Operand, Operand]], i: int) -> tuple[list[Op], list[Op]]:
            """What has to be kept before these are handed on, and what is dropped after that."""
            kept, (_, drops) = hand(i, counted, [word.number if isinstance(word, Var) else -1 for _, word in way], [])
            return ([o for k, (kind, word) in zip(kept, way) if k for o in call('keep', kind, word)],
                    [o for n in drops for o in call('drop', words[n].kind, words[n].word)])
        ops: list[Op] = handed_on([], -1)[1]
        for i, op in enumerate(b.ops):
            keeps, drops = handed_on(given[i], i)
            ops += [*keeps, op, *opened.get(i, []), *drops]
        b.ops = ops
        if b.piece.end in ('stop', 'exit'):
            return
        after = [[*keeps, *drops] for keeps, drops in (handed_on(way, end) for way in b.ways)]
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
        mine = set(self.rows[key]) & set(b.inputs)
        given: list[list[Var]] = []              # for each step, the rows that it hands on
        end = len(b.ops)
        base: dict[Var, set[Var]] = {}           # number -> the rows that it may be a place in
        last: dict[Var, int] = {}                # row -> the last step that needs it
        born: dict[int, list[Var]] = {}

        def seen(o: Operand, i: int) -> None:
            for v in base.get(o, ()) if isinstance(o, Var) else ():
                last[v] = i
        value = {v.number: v for v in b.inputs}
        steps = []
        for op in b.ops:
            value.update({v.number: v for v in [*op.outs, *variables(op.args)]})
            new = op.box.startswith(('call.', 'checked.')) or op.box.endswith(('.load', '.load.at', '.load.by8'))
            steps.append(([v.number for v in op.outs], (sorted(v.number for v in variables(op.args)), int(new))))
        base.update({value[n]: {value[m] for m in ns} for n, ns in origins(steps, [v.number for v in b.inputs])})
        for i, op in enumerate(b.ops):
            for o in op.args:
                seen(o, i)
            called = op.box.startswith(('call.', 'checked.'))
            given.append([])
            if called:
                f = next(f for f in self.c.functions.values() if f.label == op.box.split('.', 1)[1])
                args = [a for a in op.args if a not in b.world]
                handed = numbered(f.first[0]) + numbered(f.first[1])
                given[-1] = [a for a, r in zip(args, handed) if r and isinstance(a, Var)]
                if f.name in ('heap.array.store.over', 'heap.array.scan.over') and not set(args[-2:]) <= set(given[-1]):
                    raise Unsupported(f'{b.piece.name} writes over an array that it does not read; please report this')
                out = [v for v in op.outs if v not in b.world][op.box.startswith('checked.'):]
                born[i] = out[:1] if f.name in NEW_ROWS else [v for v, r in zip(out, numbered(f.result)) if r]
                mine |= set(born[i])
        ways: list[list[Var]] = []
        leaves = [o for outs in b.outputs for o in outs]
        for outs, (k, _) in zip(b.outputs, b.piece.to or [(None, 0)]):
            if k is not None:
                ways.append([o for o, i in zip(outs, self.blocks[k].inputs) if i in self.rows[k] and isinstance(o, Var)])
            elif b.piece.end == 'ret':
                ways.append([o for o, r in zip(outs, numbered(self.f.result)) if r and isinstance(o, Var)])
        for o in [*leaves, *(b.test.args if b.test else [])]:
            seen(o, end)

        def call(name: str, v: Var) -> Op:
            return Op('call.' + self.c.functions[row_count(name)].label, [], [v])
        value = {v.number: v for v in [*b.inputs, *sorted(mine, key=hash)]}
        starts = {v: i for i, vs in born.items() for v in vs}
        counted = [(n, (int(v in mine), last.get(v, starts.get(v, -1)))) for n, v in value.items()]
        ops: list[Op] = [call('drop', value[n]) for n in hand(-1, counted, [], [])[1][1]]
        counted.sort()
        for i, op in enumerate(b.ops):
            way = sorted(v.number for v in given[i])
            # not given away if another number that is handed on is a place in it
            stay = [n for n in dict.fromkeys(way) if any(value[n] in base.get(a, ()) for a in variables(op.args) if a is not value[n])] if way else []
            kept, (gone, drops) = hand(i, counted, way, stay)
            mine -= {value[n] for n in gone}
            ops += [*(call('keep', value[n]) for n, k in zip(way, kept) for _ in range(k)), op, *(call('drop', value[n]) for n in drops)]
        for v in sorted({v for w in ways for v in w}, key=hash):
            ops += [call('keep', v)] * (max(w.count(v) for w in ways) - (v in mine))
        b.ops = ops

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
        self.head(k, self.f.label, regs)
        if self.f.recurs:
            self.put('cmpq $stack.floor, %rsp')
            self.put(f'jb {self.deep}')
            self.used.add(self.deep)
            if any(to == k for x in self.blocks.values() for to, _ in x.piece.to):
                again = self.new_label(self.c.spoken(self.f.name) + '.loop')
                self.placed[k] = again, regs
                self.lines.append(again + ':')
        self.block(b, dict(zip(b.inputs, regs)))
        while self.waiting:
            k = self.waiting.pop(0)
            if len(k) == 4:                      # moves on the way to another piece
                _, label, to, moves = k
                self.lines.append(label + ':')
                self.move(moves)
                self.enter(to)
            elif k not in self.done:
                self.place(k)
        for label, to, size in self.back:
            self.lines += [f'{label}:', f'\taddq\t${size}, %rsp', f'\tjmp\t{to}']
        if self.jo in self.used:
            self.lines.append(f'{self.jo}:')
            self.load(TOO_BIG, TROUBLE)
            self.put('ret')
        if self.jne in self.used:
            self.lines.append(f'{self.jne}:')
            self.load(NOT_EQUAL, TROUBLE)
            self.put('ret')
        if self.deep in self.used:
            self.lines.append(f'{self.deep}:')
            self.load(TOO_DEEP, TROUBLE)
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
        self.done.add(k)
        self.lines += self.note(self.blocks[k].piece.name)
        self.lines.append(label + ':')

    def place(self, k: Any) -> None:
        label, regs = self.placed[k]
        self.head(k, label, regs)
        b = self.blocks[k]
        self.block(b, dict(zip(b.inputs, regs)))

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

    def fresh(self, busy: set[str]) -> str:
        r = free([r for r in POOL if r in busy], POOL)
        if r is None:
            raise TooMany(self.too_many())
        return r

    def too_many(self) -> str:
        return f'{self.f.name} needs more than {len(POOL)} numbers at the same time, which is not supported yet'

    # --- one piece
    def block(self, b: Block, where: dict[Var, str]) -> None:
        end = variables(o for outs in b.outputs for o in outs) | (variables(b.test.args) if b.test else set())
        after = after_each([(op.outs, variables(op.args) - b.world) for op in b.ops], end - b.world)
        start, self.frame = len(self.lines), 0
        self.wides: set[Var] = set()
        broad = [i for i, op in enumerate(b.ops) if op.box in BROAD or op.box == 'x86.vpmovmskb.y']
        for i, (op, now, later) in enumerate(zip(b.ops, after, after[1:])):
            if self.spill:
                few = op.box in ('x86.cqto', 'x86.idivq', *DEVICES) or op.box.startswith(('call.', 'checked.', 'syscall.', 'linux.'))
                self.room(b, i, where, now, len(KEEPS) if op.box.startswith(CLIB) else len(ARGS) if few else len(POOL) - 4)
            self.op(b, op, where, set(now), later)
            if broad and i == broad[-1]:         # instructions on the lower halves are slow as long as the upper ones are in use
                self.put('vzeroupper')
        if self.spill:
            self.room(b, len(b.ops), where, after[-1], len(POOL))
            if b.test:
                cond = self.compare(b.test.args, b.test.test, where, {where[v] for v in after[-1]})
            self.unframe(start)
        p = b.piece
        if p.end == 'ret':
            self.returns(b.outputs[0], where)
        elif p.end == 'stop':
            self.move([(TROUBLE, self.source(b.outputs[0][0], where))])
            self.put('ret')
        elif p.end == 'exit':
            self.move([('rdi', self.source(b.outputs[0][0], where)), ('rax', call_number('exit'))])
            self.put('syscall')
        elif p.end == 'halt':
            label = self.new_label('halt')       # some interrupts can't be turned off: wait again after those
            self.lines.append(label + ':')
            self.put('hlt')
            self.put(f'jmp {label}')
        elif p.end == 'leave':
            regs = ARGS if p.goto else ['rax', *ARGS]
            self.move([(r, self.source(o, where)) for r, o in zip(regs, b.outputs[0])])
            self.put('jmp ' + (p.goto or '*%rax'))
        elif p.end == 'jump':
            self.move(self.edge(p.to[0][0], b.outputs[0], where))
            self.enter(p.to[0][0])
        else:
            assert b.test
            if not self.spill:
                cond = self.compare(b.test.args, b.test.test, where, {where[v] for v in end - b.world})
            (yes, _), (no, _) = p.to
            other = {'e': 'ne', 'ne': 'e', 'l': 'ge', 'g': 'le'}[cond]
            moves = self.edge(no, b.outputs[1], where)
            if moves:
                label = self.new_label(self.c.spoken(self.blocks[no].piece.name) + '.go')
                self.waiting.append(('edge', label, no, moves))
            else:
                label = self.placed[no][0]
                if no not in self.done:
                    self.waiting.append(no)
            self.put(f'j{other} {label}')
            to_yes = self.edge(yes, b.outputs[0], where)
            if not b.ops and not to_yes and not self.frame and len(self.lines) == start + 2:
                self.tests[id(b)] = self.lines[start], f'j{cond}', self.placed[yes][0], label
            self.move(to_yes)
            self.enter(yes)

    def room(self, b: Block, i: int, where: dict[Var, Any], now: set[Var], limit: int) -> None:
        """Before step i of a piece: have what it uses in registers, and not more than `limit` of them in use.
        What is needed last goes to the stack. There `where` is a number instead of a register."""
        def uses(k: int) -> set[Var]:
            if k < len(b.ops):
                return variables(b.ops[k].args) - b.world
            return now if k == i else end
        end = variables(o for outs in b.outputs for o in outs) | (variables(b.test.args) if b.test else set())
        need = uses(i)
        rest = [v for v in sorted(now, key=hash) if v not in need and isinstance(where[v], str) and where[v] not in WIDE]
        order = soonest([v.number for v in rest], [[v.number for v in uses(k)] for k in range(i, len(b.ops) + 1)])
        rest.sort(key=lambda v: order.index(v.number))
        while rest and len(rest) + len(need) > limit:
            v = rest.pop()
            slot = next(k for k in range(len(now)) if k not in [where[w] for w in now])
            self.frame = max(self.frame, slot + 1)
            self.put(f'movq %{where[v]}, {8 * slot}(%rsp)')
            where[v] = slot
        for v in sorted(need, key=hash):
            if isinstance(where[v], int):
                r = self.fresh({where[w] for w in now})
                self.put(f'movq {8 * where[v]}(%rsp), %{r}')
                where[v] = r

    def unframe(self, start: int) -> None:
        """The numbers on the stack are not needed any more. This keeps the flags as they are."""
        if not self.frame:
            return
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

    def source(self, o: Operand, where: dict[Var, str]) -> Any:
        return where[o] if isinstance(o, Var) else o

    def edge(self, k: Any, outs: list[Operand], where: dict[Var, str]) -> list[tuple[str, Any]]:
        """What has to be moved on the way to a piece. The first way there decides where it wants its inputs."""
        have = [self.source(o, where) for o in outs]
        if k not in self.placed:
            regs = homes([r if isinstance(r, str) else 0 for r in have], POOL)
            if have and not regs:
                raise TooMany(self.too_many())
            name = self.blocks[k].piece.name
            again = '.loop' if name.endswith('_loop_loop') and name in self.c.origin else ''
            self.placed[k] = (self.new_label(self.c.spoken(name) + again), regs)
        return [(to, r) for to, r in zip(self.placed[k][1], have) if to != r]

    def enter(self, k: Any) -> None:
        if k in self.done and id(self.blocks[k]) in self.tests:
            # the end of a round: test here, in place of a jump to the test (test_at_end in category/traced/turned.chyp)
            compare, yes, body, no = self.tests[id(self.blocks[k])]
            self.lines.append(compare)
            self.put(f'{yes} {body}')
            self.put(f'jmp {no}')
        elif k in self.done:
            self.put(f'jmp {self.placed[k][0]}')
        else:
            self.place(k)

    def returns(self, outs: list[Operand], where: dict[Var, str]) -> None:
        if len(outs) > len(RESULTS):
            raise Unsupported(f'{self.f.name} gives more than {len(RESULTS)} numbers')
        self.move([(r, self.source(o, where)) for r, o in zip(RESULTS, outs)])
        if self.f.stops:
            self.put(f'movq $0, %{TROUBLE}')
        self.put('ret')

    # --- one instruction
    def held(self, o: Operand, where: dict[Var, str], busy: set[str]) -> str:
        """The register an operand is in, after putting it in one if it is a constant."""
        if isinstance(o, Var):
            return where[o]
        r = self.loaded(o, busy)
        if r is None:
            r = self.fresh(busy)
            self.load(o, r)
        busy.add(r)
        return r

    def loaded(self, n: int, busy: set[str]) -> Optional[str]:
        """A register where this large number still is, from an instruction or two ago."""
        if -2**31 <= n < 2**31:
            return None
        changed: set[str] = set()
        for line in reversed(self.lines):
            m = re.fullmatch(r'\t(\w+)\t(.*?)(?:, )?%?(\w+)', line)
            if line.startswith('\tjo\t'):
                continue
            if not m or m[1] not in ('movabsq', 'movq', 'leaq', 'addq', 'subq', 'imulq', 'andq', 'orq', 'xorq', 'cmpq') or m[3] not in POOL:
                return None
            if m[1] == 'movabsq' and m[2] == f'${n}' and m[3] not in changed | busy:
                return m[3]
            changed.add(m[3])
        return None

    def load(self, n: int, r: str) -> None:
        self.put(set_number(n, r))

    def read(self, o: Operand, where: dict[Var, str], busy: set[str]) -> str:
        """An operand that is only read."""
        if isinstance(o, int) and -2**31 <= o < 2**31:
            return f'${o}'
        return '%' + self.held(o, where, busy)

    def address(self, args: list[Operand], where: dict[Var, str], busy: set[str], by8: bool = False) -> str:
        """A place in memory: an address, and perhaps a distance from there, or 8 times an index."""
        at = self.held(args[0], where, busy)
        if len(args) == 1:
            return f'(%{at})'
        if isinstance(args[1], int) and -2**31 <= args[1] < 2**31:
            return f'{args[1]}(%{at})'
        return f'(%{at},%{self.held(args[1], where, busy)}{",8" * by8})'

    def compare(self, args: list[Operand], cond: str, where: dict[Var, str], busy: set[str]) -> str:
        source, to = args
        right = self.held(to, where, busy)
        self.put(f'cmpq {self.read(source, where, busy)}, %{right}')
        return cond

    def op(self, b: Block, op: Op, where: dict[Var, str], now: set[Var], later: set[Var]) -> None:
        box, args = op.box, op.args
        busy = {where[v] for v in now}
        out = next((v for v in op.outs if v not in b.world), None)
        if box.startswith(('call.', 'checked.')):
            self.call(b, op, where, now, later)
        elif box == 'syscall.write':
            self.syscall(call_number('write'), args[:3], where, now, later)
            where[op.outs[0]] = 'rax'
        elif box == 'syscall.read':
            self.syscall(call_number('read'), args[:3], where, now, later)
            where[op.outs[0]] = 'rax'
        elif box in LINUX_CALLS:
            self.syscall(LINUX_CALLS[box], args[:-1], where, now, later)
            where[op.outs[0]] = 'rax'
        elif outside(box):
            self.library(box, args[:-1], where, now, later)
            where[op.outs[0]] = 'rax'
        elif box in DEVICES:
            self.device(box, op, where, now, later)
        elif box in ('x86.cqto', 'x86.idivq'):
            self.wide(box, op, where, now, later)
        elif box == 'heap':
            pass                                 # it is always there
        elif box in PLACES or box.startswith(ADDRESSES):
            assert out
            where[out] = self.fresh({where[v] for v in later if v in where})
            self.put(f'leaq {PLACES.get(box) or self.c.address(box)}(%rip), %{where[out]}')
        elif box in BROAD or box == 'x86.vpmovmskb.y':
            assert out
            self.broad(box, args, out, where, later, busy)
        elif box in VECTORS or box == 'x86.pmovmskb.x':
            assert out
            if self.wides & set(args):
                raise Unsupported(f'{self.f.name} gives a number of 32 bytes to {box}, which takes 16')
            self.vector(box, args, out, where, later, busy)
        elif box.endswith(('.load', '.load.at', '.load.by8')):
            assert out
            at = self.address(args[:-1], where, busy, by8=box.endswith('.by8'))
            where[out] = self.fresh({where[v] for v in later if v in where})
            self.put(f'{box.split(".")[1]} {at}, %{where[out]}')
        elif stores(box):
            at = self.address(args[1:-1], where, busy, by8=box.endswith('.by8'))
            value = self.read(args[0], where, busy)
            name = box.split('.')[1]
            if value[0] == '%' and name in SHORT:
                value = '%' + SMALL[value[1:]][SHORT[name]]
            self.put(f'{name} {value}, {at}')
        elif box == 'x86.cmpq.jne':
            assert out
            self.compare(args, 'ne', where, busy)
            self.put(f'jne {self.jne}')
            self.used.add(self.jne)
            kept = args[1] if isinstance(args[1], Var) else args[0]
            where[out] = self.own(kept, where, now, later, busy)
        elif box in PARTS:                      # the lower part of a register to a whole one, with its sign
            assert out
            source = self.held(args[0], where, busy)
            where[out] = self.fresh({where[v] for v in later if v in where})
            self.put(f'{box[4:]} %{SMALL[source][PARTS[box]]}, %{where[out]}')
        elif box == 'x86.set':
            assert out
            self.compare(args[:2], op.test, where, busy)
            r = self.fresh({where[v] for v in later if v in where})
            self.load(args[2], r)
            self.put(f'set{op.test} %{SMALL[r][8]}')
            where[out] = r
        elif box == 'x86.cmovq':
            assert out
            # the flags stay as they are while registers are moved
            source = self.held(args[2], where, busy)
            r = self.own(args[3], where, now, later | variables(args[:3]), busy)
            self.compare(args[:2], op.test, where, busy | {source, r})     # a large number to compare with needs a register too
            self.put(f'cmov{op.test}q %{source}, %{r}')
            where[out] = r
        else:
            assert out
            name = box[len('x86.'):]
            if self.fits(b, box, args):
                name = name.removesuffix('.jo')
            source, to = args
            if box in self.c.picker.either and isinstance(source, Var) and source not in later and (
                    to in later or where[to] != RESULTS[0] == where[source]):
                source, to = to, source
            small = isinstance(source, int) and -2**31 <= source < 2**31
            text = f'${source}' if small else '%' + self.held(source, where, busy)
            r = self.own(to, where, now, later | (variables([source]) if source is not to else set()), busy)
            self.put(f'{name.removesuffix(".jo")} {text}, %{r}')
            if name.endswith('.jo'):
                self.put(f'jo {self.jo}')
                self.used.add(self.jo)
            where[out] = r

    def vector(self, box: str, args: list[Operand], out: Var, where: dict[Var, str], later: set[Var], busy: set[str]) -> None:
        """An instruction on 16-byte registers."""
        name = box.split('.')[1]
        used = {where[v] for v in later if v in where}
        if box == 'x86.pmovmskb.x':
            text = f'%{where[args[0]]}'
            where[out] = self.fresh(used)
            self.put(f'{name} {text}, %{SMALL[where[out]][32]}')
            return
        if '.load' in box:
            text = self.address(args[:-1], where, busy)
            to = free([r for r in WIDE if r in used], WIDE)
        else:                                    # all of these may take their operands in either order
            source, to_ = args if args[1] not in later else args[::-1]
            text, to = f'%{where[source]}', where[to_]
            if to_ in later:
                to = free([r for r in WIDE if r in busy], WIDE)
                self.put(f'movdqa %{where[to_]}, %{to}')
        if to is None:
            raise Unsupported(f'{self.f.name} needs more than {len(WIDE)} numbers of 16 bytes at the same time')
        self.put(f'{name} {text}, %{to}')
        where[out] = to

    def broad(self, box: str, args: list[Operand], out: Var, where: dict[Var, str], later: set[Var], busy: set[str]) -> None:
        """An instruction on 32-byte registers. Its operands stay as they were."""
        name = box.split('.')[1]
        used = {where[v] for v in later if v in where}
        memory = '.load' in box
        lone = box.startswith('x86.vmovdqu')
        values = [] if memory and lone else args[:1] if memory else args
        if not set(values) <= self.wides:
            raise Unsupported(f'{self.f.name} gives a number that has not 32 bytes to {box}')
        wide = ['%y' + where[v][1:] for v in values]
        if box == 'x86.vpmovmskb.y':
            where[out] = self.fresh(used)
            self.put(f'{name} {wide[0]}, %{SMALL[where[out]][32]}')
            return
        texts = [self.address(args[0 if lone else 1:-1], where, busy)] if memory else ['$4'] if '.four.' in box else []
        to = free([r for r in WIDE if r in used], WIDE)
        if to is None:
            raise Unsupported(f'{self.f.name} needs more than {len(WIDE)} numbers of 32 bytes at the same time')
        self.put(f"{name} {', '.join([*texts, *wide, '%y' + to[1:]])}")
        where[out] = to
        self.wides.add(out)

    def no_vectors(self, box: str, where: dict[Var, str], later: set[Var]) -> None:
        """A function may change every 16-byte register, so none can be needed after it."""
        if any(where.get(v) in WIDE for v in later):
            raise Unsupported(f'{self.f.name} needs a number of 16 bytes after {box}, which is not supported yet')

    def own(self, o: Operand, where: dict[Var, str], now: set[Var], later: set[Var], busy: set[str]) -> str:
        """A register with this value that may be overwritten."""
        if isinstance(o, Var) and o not in later:
            return where[o]
        r = self.fresh(busy)
        busy.add(r)
        if isinstance(o, Var):
            self.put(f'movq %{where[o]}, %{r}')
        else:
            self.load(o, r)
        return r

    def clear(self, regs: list[str], where: dict[Var, str], now: set[Var], keep: set[Var],
              avoid: tuple[str, ...] = ()) -> None:
        """Move what is still needed out of these registers."""
        moved = [v for v in sorted(now, key=hash) if where[v] in regs and v in keep]
        busy = {where[w] for w in now} | {*regs, *avoid}
        new = several(len(moved), [r for r in POOL if r in busy], POOL)
        if len(new) < len(moved):
            raise TooMany(self.too_many())
        for v, r in zip(moved, new):
            self.put(f'movq %{where[v]}, %{r}')
            where[v] = r

    def wide(self, box: str, op: Op, where: dict[Var, str], now: set[Var], later: set[Var]) -> None:
        """cqto and idivq use rax and rdx, whatever the text says."""
        if box == 'x86.cqto':
            # rax -> rdx
            a, high = op.args[0], op.outs[0]
            self.clear(['rdx'], where, now, now, ('rax',))
            if self.source(a, where) != 'rax':
                self.clear(['rax'], where, now, later, ('rdx',))
                if isinstance(a, Var) and a in later:
                    self.put(f'movq %{where[a]}, %rax')
                    where[a] = 'rax'
                else:
                    self.move([('rax', self.source(a, where))])
            self.put('cqto')
            where[high] = 'rdx'
            return
        by, a, high = op.args
        assert isinstance(high, Var)
        self.clear(['rax', 'rdx'], where, now, later | variables([by]))
        busy = {where[v] for v in now} | {'rax', 'rdx'}
        r = self.held(by, where, busy)
        self.move([('rax', self.source(a, where)), ('rdx', where[high])])
        self.put(f'idivq %{r}')
        where[op.outs[0]], where[op.outs[1]] = 'rax', 'rdx'

    def device(self, box: str, op: Op, where: dict[Var, str], now: set[Var], later: set[Var]) -> None:
        """in and out: the value is in rax and the port in rdx, whatever the text says."""
        regs = DEVICES[box]
        self.clear([*regs], where, now, later)
        self.move([(r, self.source(o, where)) for r, o in zip(regs, op.args)])
        self.put({'x86.outb': 'outb %al, %dx', 'x86.outw': 'outw %ax, %dx', 'x86.inb': 'inb %dx, %al', 'x86.cli': 'cli'}[box])
        if box == 'x86.inb':
            where[op.outs[0]] = 'rax'

    def syscall(self, number: int, args: list[Operand], where: dict[Var, str], now: set[Var], later: set[Var]) -> None:
        """The number goes in rax, and the inputs where x86/system/linux.chyp says. rcx and r11 are lost."""
        regs = ['rax', 'rdi', 'rsi', 'rdx', 'r10', 'r8', 'r9'][:max(4, 1 + len(args))]
        self.clear([*regs, 'rcx', 'r11'], where, now, later)
        self.move([(r, self.source(o, where)) for r, o in zip(regs, [number, *args])])
        self.put('syscall')

    def library(self, box: str, args: list[Operand], where: dict[Var, str], now: set[Var], later: set[Var]) -> None:
        """A function of a C library, as x86/control/sysv.chyp says: it may change every register but KEEPS, and wants the
        stack at a multiple of 16. So rsp is put on the stack twice, and one of them is where it is found after the call."""
        if len(args) > len(GIVES):
            raise Unsupported(f'{box} has more than {len(GIVES)} inputs, which is not supported yet')
        self.no_vectors(box, where, later)
        self.clear([r for r in POOL if r not in KEEPS], where, now, later)
        self.move([(r, self.source(o, where)) for r, o in zip(GIVES, args)])
        self.put('pushq %rsp')
        self.put('pushq (%rsp)')
        self.put('andq $-16, %rsp')
        self.put('xorl %eax, %eax')              # no decimals, for functions such as printf
        self.put(f'call {box.split(".")[2]}')
        self.put('movq 8(%rsp), %rsp')

    def call(self, b: Block, op: Op, where: dict[Var, str], now: set[Var], later: set[Var]) -> None:
        self.no_vectors(op.box, where, later - set(op.outs))
        f = next(f for f in self.c.functions.values() if f.label == op.box.split('.', 1)[1])
        checked = op.box.startswith('checked.')
        if f.label in self.c.wipes:              # a small one, and it is known which registers it uses
            regs = [r for r in POOL if r in self.c.wipes[f.label]]
            self.clear(regs, where, now, later)
            self.move([(r, self.source(o, where)) for r, o in zip(ARGS, [a for a in op.args if a not in b.world])])
            self.put(f'call {f.label}')
            return
        keep = [v for v in later if isinstance(where.get(v), str) and v not in op.outs]
        keep.sort(key=lambda v: POOL.index(where[v]))
        for v in keep:
            self.put(f'pushq %{where[v]}')
        self.move([(r, self.source(o, where)) for r, o in zip(ARGS, [a for a in op.args if a not in b.world])])
        self.put(f'call {f.label}')
        numbers = [v for v in op.outs if v not in b.world]
        given = numbers[checked:]
        busy = {TROUBLE, *RESULTS[:len(given)]}
        for v in reversed(keep):
            if where[v] in busy:
                where[v] = self.fresh(busy | {where[w] for w in keep})
            busy.add(where[v])
            self.put(f'popq %{where[v]}')
        where.update(zip(given, RESULTS))
        if checked:
            where[numbers[0]] = TROUBLE
            if f.stops and given and not self.asked_at_once(b, op, given):       # it stopped somewhere on its way: what it gives is 0 then, as in process.chyp
                label = self.new_label('went_well')
                self.put(f'cmpq $0, %{TROUBLE}')
                self.put(f'je {label}')
                for r in RESULTS[:len(given)]:
                    self.put(f'movq $0, %{r}')
                self.lines.append(label + ':')
        elif f.stops:
            self.put(f'cmpq $0, %{TROUBLE}')
            self.put(f'jne {self.out}')
            self.used.add(self.out)

    def asked_at_once(self, b: Block, op: Op, given: list[Var]) -> bool:
        """Whether the piece ends with a test if it stopped, and what it gives is only used if not."""
        if op is not b.ops[-1] or not b.test or b.test.test not in ('e', 'ne') or not any(a is op.outs[0] for a in b.test.args) or 0 not in b.test.args:
            return False
        return not variables(b.outputs[b.test.test == 'e']) & set(given)

    def move(self, moves: list[tuple[str, Any]]) -> None:
        """Set several registers at once."""
        for line in in_order(moves):
            self.put(line)


def call_number(name: str) -> int:
    return {'read': 0, **{n: k for k, n in SYSCALLS.items()}}[name]
