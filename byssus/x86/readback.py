"""Read the assembly of `byssus compile` back, and compare it with the diagrams of instructions that it was written from.

write.py puts the boxes of a diagram in an order, chooses registers, and moves numbers between them and the stack.
Nothing of that is believed here. Each instruction of the text is read by decode.py, as for `byssus optimize`: it is a box
of lib/x86/. The code from one label to the next is followed once for every way through it, with a name for each number that
is not known. At the end of each way, what is in the registers, the memory and the output has to be what the diagram says.

write.py also tells in which register each input of a piece is, and which inputs are never the greatest or the least number.
Those are hints: they are looked at on every way to that piece, so a wrong one is found.

What this takes for granted, besides lib/x86/ and decode.py:
  - `jo` after addq, subq or imulq jumps if the exact answer does not fit in 64 bits, as x86/pick_checked.chyp says of .jo;
  - the stack is a memory of its own, that no other address leads to;
  - Linux changes rax, rcx, r11 and what the system call is for;
  - a pair or a row in memory stays as it is while something uses it. That each is dropped or handed on once is looked at,
    but a row that is never dropped is not reported;
  - a number that nobody uses does not have to be worked out, so its overflow may go unseen (the law of `del`);
  - `mod.rest` of a and b gives a number from 0 to b - 1 if b is above 0, as native.chyp says;
  - which of two things that do not depend on each other comes first, a stop or a write, may differ: the report says where.
Not looked at: if the pieces do what the source says, which meaning.py compares, and the data of the file, such as texts and quoted programs.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from functools import partial
from typing import Any, Callable, Iterable, Optional

from ..loader import constant, topological
from ..numbers import signed
from ..partly import places
from ..shapes import ANY_SHAPE, kinds, rows
from .decode import Instruction, Source, table
from .execute import SYSCALLS
from .moves import HIGH, NEVER, REST, SPANS, gives_rest, left_over, never, rest, span
from .convention import ARGUMENTS, SYSTEM
from .native import ARGS, COUNTING, NOT_EQUAL, NUMBER, PAIR, RESULTS, TOO_BIG, TOO_DEEP, Compiler, Function, pair_count
from .pieces import ADDRESSES, CLIB, LINUX_CALLS, PLACES, Hints, Piece, outside
from .program import reads
from .registers import CONDITIONS, FLAGS, MEM, REG, WIDE
from .syntax import AsmError
from .lines import KEEPS, REGISTERS as POOL
from .write import NEW_ROWS, TROUBLE, row_count

FAR = 0x5A5A << 48                               # the addresses that are not known are numbers from here on, 1 << 32 apart
MOST = 200_000                                   # instructions followed from one label
LEAST, GREATEST = -2**63, 2**63 - 1
NUMBERS_OF = {'syscall.write': 1, 'syscall.read': 0, **LINUX_CALLS}
EXIT = next(k for k, n in SYSCALLS.items() if n == 'exit')
EITHER = {'x86.addq', 'x86.imulq', 'x86.andq', 'x86.orq', 'x86.xorq'}      # operands may change places: turn_add_jo, turn_mul_jo, turn_and, turn_or64, turn_xor64
ZEROS = {'x86.xorq', 'x86.subq'}                 # a way to write 0, if both operands are the same
STACK_BOXES = {'x86.push', 'x86.pop'}
GIVE_NUMBERS = {'heap.' + n for n in ('equal', 'number', 'truth', 'pairp', 'symsize', 'symbyte')}      # other boxes of heap.chyp give addresses
VECTORS = [f'xmm{k}' for k in range(16)]
# Instructions on 16 and 32 bytes, where one wire is a whole register: x86/vector/whole.chyp and broad.chyp. decode.py has two or
# four wires for it. So the box is found here, by the name of the instruction: what follows it depends on the operands
SIXTEEN = ('pcmpeqb', 'por', 'pand')
THIRTY_TWO = ('vpcmpeqb', 'vpor', 'vpand', 'vpshufb')
EITHER |= {f'x86.{n}.x' for n in SIXTEEN}
FULL = 'x86.mulq.1'                              # its first two may too, by turn_high. What was in rdx stays third


def turned(name: str, args: list[int]) -> list[int]:
    return sorted(args) if name in EITHER else [*sorted(args[:2]), *args[2:]] if name == FULL else args


class Differs(Exception):
    """The assembly does not do what the diagram says."""


class NotRead(Exception):
    """There is something here that this can't read, so nothing is known about it."""


@dataclass
class Report:
    read: list[str] = field(default_factory=list)           # names of functions
    counting: list[str] = field(default_factory=list)       # those of them that say when they are done with a pair or a row
    unread: list[tuple[str, str]] = field(default_factory=list)       # name, reason
    short: list[str] = field(default_factory=list)          # those that always stop at some place, so that the code after it is left out
    either: list[str] = field(default_factory=list)         # those whose diagrams do not say if a write or a stop is first

    def lines(self) -> list[str]:
        out = [f'read the assembly back: {len(self.read)} of {len(self.read) + len(self.unread)} functions do what their diagrams say']
        if self.counting:
            out.append(f'  {len(self.counting)} of them keep and drop pairs or rows: none is used after it was dropped')
        if self.short:
            out.append(f'  a number there never fits in 64 bits, so the program always stops and the code after it is left out, in: {", ".join(self.short)}')
        if self.either:
            out.append(f'  if a write or a stop comes first is not said by the diagrams, so not checked, in: {", ".join(self.either)}')
        why: dict[str, list[str]] = {}
        for name, reason in self.unread:
            why.setdefault(reason, []).append(name)
        return out + [f'  NOT read back, {reason}: {", ".join(ns)}' for reason, ns in why.items()]


# ------------------------------------------------------------ numbers that are not known

class Terms:
    """Each value is a number here, the same one for the same value: a box, which of its outputs, and what goes in."""

    def __init__(self) -> None:
        self.nodes: list[tuple[str, Any, tuple[int, ...]]] = []
        self.known: dict[tuple[str, Any, tuple[int, ...]], int] = {}
        self.fresh = 0

    def make(self, head: str, what: Any, args: Iterable[int] = ()) -> int:
        node = head, what, tuple(args)
        if node not in self.known:
            self.known[node] = len(self.nodes)
            self.nodes.append(node)
        return self.known[node]

    def number(self, n: int) -> int:
        return self.make('n', n)

    def value(self, t: int) -> Optional[int]:
        head, what, _ = self.nodes[t]
        return what if head == 'n' else None

    def unknown(self) -> int:
        self.fresh += 1
        return self.make('?', self.fresh)

    def shown(self, t: int, deep: int = 3) -> str:
        head, what, args = self.nodes[t]
        name = str(what) if head in ('n', 'symbol') else f'input {what}' if head == 'in' else head if what is None else ' '.join(map(str, what)) \
            if isinstance(what, tuple) else f'{head} {what}'
        return name + ('(' + ', '.join(self.shown(a, deep - 1) if deep else '...' for a in args) + ')' if args else '')

    # --- boxes that are the same thing in different words
    def total(self, parts: Iterable[tuple[int, int]], more: int = 0) -> int:
        """An address: a sum of values, each some times, and a number."""
        times: dict[int, int] = {}
        for t, n in parts:
            head, what, args = self.nodes[t]
            if head == 'n':
                more += what * n
            elif head == 'sum':
                more += what[0] * n
                for a, m in zip(args, what[1]):
                    times[a] = times.get(a, 0) + m * n
            else:
                times[t] = times.get(t, 0) + n
        used = sorted((t, n) for t, n in times.items() if n)
        if not used:
            return self.number(more)
        if len(used) == 1 and used[0][1] == 1:
            t = used[0][0]
            head, what, _ = self.nodes[t]
            return self.make('sp', what + more) if head == 'sp' else t if not more else self.make('sum', (more, (1,)), (t,))
        return self.make('sum', (more, tuple(n for _, n in used)), [t for t, _ in used])

    def test(self, cond: str, flags: int) -> int:
        """What a condition says about the two numbers that were compared."""
        _, box, compared = self.nodes[flags]
        if box != ('x86.cmpq', 0):
            return self.make('box', ('x86.if_' + cond, 0), [flags])
        source, to = compared
        if cond in ('e', 'ne'):
            t = self.make('eq', None, sorted((source, to)))
        elif cond in ('l', 'ge'):
            t = self.make('lt', None, (to, source))
        elif cond in ('g', 'le'):
            t = self.make('lt', None, (source, to))
        else:
            return self.make('box', ('x86.if_' + cond, 0), [flags])
        return self.opposite(t) if cond in ('ne', 'ge', 'le') else t

    def opposite(self, t: int) -> int:
        head, _, args = self.nodes[t]
        return args[0] if head == 'not' else self.make('not', None, (t,))

    def box(self, name: str, args: list[int], outs: int) -> list[int]:
        """What a box gives, for the instructions and the diagrams alike."""
        if name in ('x86.movq', 'x86.leaq'):
            return [args[0]]
        if name == 'x86.xchg':
            return args[::-1]
        if name in ('x86.near', 'add'):
            return [self.total([(a, 1) for a in args])]
        if name in ('x86.scaled', 'x86.far', 'mul'):
            *base, index, scale = args if name == 'mul' else args[:-1]
            n = self.value(scale)
            if n is None:
                raise NotRead('an address is a product of two unknown numbers')
            return [self.total([*((b, 1) for b in base), (index, n)], 0 if name == 'mul' else self.value(args[-1]) or 0)]
        if name.startswith('x86.if_'):
            return [self.test(name[len('x86.if_'):], args[0])]
        if '.load' in name:                      # with .at, a distance is added to the address
            *more, memory = args
            before = more[:1] if name.startswith(('x86.vpor', 'x86.vpcmpeqb')) else []
            args = [*before, self.total([(a, 1) for a in more[len(before):]]), memory]
            name = name.removesuffix('.at')
        if name in ('x86_store8', 'x86_store32'):            # only that part of the register is looked at
            head, what, inner = self.nodes[args[0]]
            if head == 'box' and what == ('x86.movb' if name == 'x86_store8' else 'x86.movl', 0):
                args = [inner[0], *args[1:]]
            if (n := self.value(args[0])) is not None:
                args = [self.number(signed(n, 8 if name == 'x86_store8' else 32)), *args[1:]]
        if known := table().get(name.removeprefix('x86.')):  # it does not matter what goes in where nothing is read
            args = [self.number(0) if i in known.unread else a for i, a in enumerate(args)]
        if name in ZEROS and args[0] == args[1]:
            args = [self.number(0)] * 2          # decode.py reads this as a way to write 0
        args = turned(name, args)
        return [self.make('box', (name, i), args) for i in range(outs)]


# ------------------------------------------------------------ one way through the code, and through the diagrams

@dataclass
class Way:
    at: int                                      # the next instruction
    regs: dict[str, int]                         # and the wire with the flags
    slots: dict[int, int]                        # the stack, from where rsp was
    memory: set[int]                             # names for what is in memory now
    out: int                                     # the output so far
    waits: Optional[tuple[Any, list[int]]] = None          # the piece that the diagrams go on with, and its inputs
    piece: Optional[Piece] = None                # or the piece that they are in
    ends: list[int] = field(default_factory=list)          # and its outputs
    seen: set[int] = field(default_factory=set)            # all values in the diagrams so far
    checks: dict[int, tuple[Any, ...]] = field(default_factory=dict)       # value -> what has to hold, or the program stops
    must: list[int] = field(default_factory=list)          # calls that have to be made in any case
    did: set[tuple[Any, ...]] = field(default_factory=set)       # the checks that the code has made
    same: dict[int, int] = field(default_factory=dict)     # values that are known to be another one
    holds: dict[int, bool] = field(default_factory=dict)   # tests -> the answer on this way
    owns: dict[int, tuple[int, int, bool]] = field(default_factory=dict)       # word -> how many of its users are here, its kind, and whether it is a row
    inputs: dict[int, int] = field(default_factory=dict)   # value -> which input of the first piece it is
    key: Any = None                              # that piece

    def split(self, at: int) -> Way:
        return Way(at, dict(self.regs), dict(self.slots), set(self.memory), self.out, self.waits, self.piece, self.ends, set(self.seen),
                   dict(self.checks), list(self.must), set(self.did), self.same, dict(self.holds), dict(self.owns), self.inputs, self.key)


class Code(Source):
    """The text of one function. Names that are not in it are addresses that nobody knows."""

    def __init__(self, text: str) -> None:
        self.away: list[str] = []
        super().__init__(text)

    def attempt(self, k: int, line: int, name: str, args: list[str]) -> list[Any]:
        return []                                # they are read on the way

    def number(self, s: str, line: int, at: int) -> int:
        s = s.strip()
        if re.fullmatch(r'[A-Za-z_.][\w.$]*', s) and s not in self.labels:
            if s not in self.away:
                self.away.append(s)
            return FAR + (self.away.index(s) << 32)
        n = super().number(s, line, at)
        if FAR <= n % 2**64 < FAR + (1 << 48) or any(l in s for l in self.labels):
            raise AsmError(f'line {line}: cannot read {s}')
        return n


class Reader:
    """Compares one function with its pieces."""

    def __init__(self, c: Compiler, f: Function, text: str, hints: Hints, changes: dict[str, set[str]]) -> None:
        self.c, self.f, self.changes = c, f, changes
        # nothing is said about an input that is not needed
        self.hints = Hints(hints.labels, *({k: {i for i in given if k in hints.labels and hints.labels[k][1][i] is not None} for k, given in side.items()}
                                           for side in (hints.less, hints.more)))
        self.t = Terms()
        self.src = Code('\t.text\n' + text)
        self.passed: set[int] = set()            # the instructions that were read
        self.deep = False                        # whether it looks first at how much of the stack is left
        self.back = False                        # whether it may give an answer
        self.short = False                       # whether the code stops where the diagram goes on, because it always stops there
        self.trusts: set[str] = set()            # functions that never give an answer, if this is right
        self.count = False                       # whether pairs or rows are kept or dropped here
        self.spots = {l: (at - self.src.labels[f.label]) // 4 for l, at in self.src.labels.items()}
        self.pieces_at: dict[int, list[Any]] = {}
        for k, (label, _) in hints.labels.items():
            if label not in self.spots:
                raise Differs(f'the label {label} is not in the text')
            self.pieces_at.setdefault(self.spots[label], []).append(k)
        self.heap = self.t.make('heap', None)
        self.calls = {g.label: g for g in [*c.behind.values(), *c.functions.values()]}
        self.counting = {c.functions[k].label for k in [*map(pair_count, COUNTING), *map(row_count, ('keep', 'drop'))] if k in c.functions}
        self.gives = kinds(f.result) if f.result else []
        self.steps = 0
        self.reached: dict[Any, None] = {}       # the pieces that the code goes to, to be followed from their label on
        self.start, self.at = f.name, 0          # where the way that is followed starts, and the instruction
        self.canon: dict[int, dict[int, int]] = {}
        self.keep: list[dict[int, int]] = []     # what is in `canon`, so that no other dict gets the same id
        self.known = c.picker.defs

    # --- values
    def plain(self, w: Way, t: int) -> int:
        """The value, with what is known to be the same on this way."""
        if not w.same:
            return t
        done = self.canon.setdefault(id(w.same), {})
        if t in done:
            return done[t]
        head, what, args = self.t.nodes[t]
        if t in w.same:
            new = self.plain(w, w.same[t])
        else:
            inner = [self.plain(w, a) for a in args]
            if head == 'box' and what[0] in ZEROS and inner[0] == inner[1]:
                inner = [self.t.number(0)] * 2   # as in Terms.box
            if head == 'same' and inner[0] == inner[1]:
                new = inner[0]
            elif head == 'sum':
                new = self.t.total(zip(inner, what[1]), what[0])
            else:
                new = self.t.make(head, what, sorted(inner) if head == 'eq' else turned(what[0], inner) if head == 'box' else inner)
            if new != t and new in w.same:
                new = self.plain(w, new)
        done[t] = new
        return new

    def equal(self, w: Way, a: int, b: int) -> bool:
        return a == b or self.plain(w, a) == self.plain(w, b)

    def learn(self, w: Way, t: int, other: int) -> None:
        a, b = self.plain(w, t), self.plain(w, other)
        if a != b:
            if self.t.value(a) is not None or self.t.value(b) is None and a < b:
                a, b = b, a
            if self.t.value(a) is not None:
                return                           # two different numbers: the code never gets here
            if self.within(a, b):
                a, b = b, a
            w.same = {**w.same, a: b}            # a new dict, as ways share them
            self.keep = [*self.keep, w.same]

    def within(self, a: int, b: int) -> bool:
        """Whether a is a part of b."""
        todo, seen = [b], set()
        while todo:
            if (t := todo.pop()) == a:
                return True
            if t not in seen:
                seen.add(t)
                todo += self.t.nodes[t][2]
        return False

    # --- the side of the diagrams
    def enter(self, w: Way) -> None:
        """Go on into the piece that waits: work out all of its boxes."""
        assert w.waits
        k, given = w.waits
        p = self.f.pieces[k]
        w.waits, w.piece = None, p
        value = dict(zip(p.picked.inputs(), given))
        g = p.picked
        for e in topological(g):
            name, args = str(g.edge_data(e).value), [value[v] for v in g.source(e)]
            outs = self.drawn(w, name, args, len(g.target(e)))
            value.update(zip(g.target(e), outs))
            w.seen.update(outs)
        w.ends = [value[v] for v in g.outputs()][:p.outputs]

    def drawn(self, w: Way, name: str, args: list[int], n: int) -> list[int]:
        """What a box of a diagram gives."""
        t, c = self.t, constant(name)
        if isinstance(c, int):
            return [t.number(c)]
        if name == 'copy':
            return [args[0]] * n
        if name == 'del':
            return []
        if name == 'heap':
            return [self.heap]
        if name in PLACES or name.startswith(ADDRESSES):
            return [t.make('symbol', PLACES.get(name) or self.c.address(name))]
        if name.startswith('call.'):
            outs = [t.make('call', (name[5:], i), args) for i in range(n)]
            if not outs:                         # what it gives is not used, or it never comes back
                w.seen.add(t.make('call', (name[5:], 0), args))
            if self.calls[name[5:]].stops:
                w.checks.update({o: ('went well', name[5:], tuple(args)) for o in outs})
            if name in self.c.running:
                w.must.append(t.make('call', (name[5:], 0), args))
            return outs
        if name.startswith('checked.'):
            label = name[8:]
            return [t.make('trouble', label, args), *(t.make('checked' if k == 'number' and self.calls[label].stops else 'call', (label, i), args)
                                                      for i, k in enumerate(kinds(self.calls[label].result)))]
        if name in NUMBERS_OF:
            return [t.make('system', (name, i), args) for i in range(n)]
        if outside(name):                        # a C library
            return [t.make('system', (name, i), args) for i in range(n)]
        if name == 'x86.cmpq.jne':
            if args[0] == args[1]:
                return [args[0]]                 # nothing to look at
            value = t.make('same', None, args)
            w.checks[value] = 'equal', value
            return [value]
        if name.endswith('.jo') and name[:-3] in table_names():
            value = t.box(name[:-3], args, 1)[0]
            w.checks[value] = 'fits', value
            return [value]
        if name.startswith('x86.movzbq.load'):   # both definitions say: the last 8 bits, without a sign
            byte = t.box('x86_load8', [t.total([(a, 1) for a in args[:-1]]), args[-1]], 1)
            w.seen.update(byte)
            return t.box('x86.movzbq', [byte[0], t.number(0)], 1)
        if name in vector_boxes():
            return t.box(name, args, 1)
        if name in table_names() or name.startswith(('x86_load', 'x86_store')) or name in ('add', 'mul'):
            return t.box(name, args, n)
        if name in self.known and name.startswith('x86.') and ('.load' in name or '.store' in name):
            return self.opened(w, name, args)    # what it does is in x86/memory/pick_checked.chyp
        raise NotRead(f'it uses {name}')

    def opened(self, w: Way, name: str, args: list[int]) -> list[int]:
        g = self.known[name]
        value = dict(zip(g.inputs(), args))
        for e in topological(g):
            outs = self.drawn(w, str(g.edge_data(e).value), [value[v] for v in g.source(e)], len(g.target(e)))
            value.update(zip(g.target(e), outs))
            w.seen.update(outs)
        return [value[v] for v in g.outputs()]

    def passes(self, w: Way) -> bool:
        """Whether it is clear which piece comes next: this one jumps there, or it asks again if a function stopped."""
        if w.waits is None and w.piece and w.piece.end == 'jump':
            w.waits = w.piece.to[0][0], w.ends
        if w.waits is None and w.piece and w.piece.end == 'branch':
            test = self.plain(w, w.ends[0])
            head, _, inner = self.t.nodes[test]
            head, _, inner = self.t.nodes[inner[0]] if head == 'not' else (head, None, inner)
            if head == 'eq' and any(self.t.nodes[v][0] == 'trouble' for v in inner) and (known := self.answer(w, test)) is not None:
                self.checked(w, w.ends[:1])
                self.side(w, known)
        return w.waits is not None

    def onward(self, w: Way) -> bool:
        """Go into the next piece, if it is clear which one that is."""
        if not self.passes(w):
            return False
        self.steps += 1
        if self.steps > MOST:
            raise Differs('the diagrams go on without end where the code does not')
        self.enter(w)
        return True

    def look(self, w: Way, options: Iterable[int]) -> Optional[int]:
        """The first of these values that the diagrams have, as it is there."""
        options = list(options)

        def found(x: Way) -> Optional[int]:
            have = x.seen if not x.same else {self.plain(x, t) for t in x.seen}
            return next((t for t in options if self.plain(x, t) in have), None)
        return self.ahead(w, found)

    def ahead(self, w: Way, found: Callable[[Way], Optional[int]]) -> Optional[int]:
        """Look for something in this piece, and in those that surely come after it. The diagrams only go on if it is there."""
        x = w
        while (t := found(x)) is None:
            x = x.split(x.at)
            if not self.onward(x):
                return None
        w.waits, w.piece, w.ends, w.seen, w.checks, w.must = x.waits, x.piece, x.ends, x.seen, x.checks, x.must
        return t

    def until(self, w: Way, ends: tuple[str, ...], what: str) -> Piece:
        while not w.piece or w.waits or w.piece.end == 'jump' or w.piece.end not in ends and self.passes(w):
            self.onward(w)
        if w.piece.end not in ends:
            raise Differs(f'the code {what} where the diagram ends with {w.piece.end}')
        return w.piece

    # --- comparing
    def compare(self, w: Way, got: int, wanted: int, what: str) -> None:
        if not self.equal(w, got, wanted):
            raise Differs(f'{what} is {self.t.shown(self.plain(w, got))}, and has to be {self.t.shown(self.plain(w, wanted))}')

    def compare_world(self, w: Way, kind: str, wanted: int) -> None:
        good = {self.plain(w, m) for m in ({w.out} if kind == 'out' else w.memory | {self.heap})}
        if self.plain(w, wanted) not in good:
            raise Differs(f'{"the output" if kind == "out" else "the memory"} has to be {self.t.shown(wanted)}')

    def quiet(self, w: Way) -> None:
        """A function that does not give the memory or the output back may not change them."""
        if self.f.result is None:                # it never comes back
            return
        if 'mem' not in self.gives and self.memory not in w.memory:
            raise Differs('the code changes the memory, and the diagram does not')
        if 'out' not in self.gives and w.out != self.output:
            raise Differs('the code writes something, and the diagram does not')

    def checked(self, w: Way, used: Iterable[int]) -> None:
        """Whether the code has made every check that these values need."""
        todo, seen = [*used, *w.must], set()
        did = {self.plain_check(w, d) for d in w.did}
        for t in w.must:
            _, (label, _), args = self.t.nodes[t]
            if self.plain_check(w, ('made', label, args)) not in did:
                raise Differs(f'the code does not call {label}, which may never end')
        while todo:
            t = todo.pop()
            if t in seen:
                continue
            seen.add(t)
            todo += self.t.nodes[t][2]
            check = w.checks.get(t)
            if check and check[0] == 'equal' and self.equal(w, *self.t.nodes[t][2]):
                continue                         # seen on this way that they are the same
            if check and self.plain_check(w, check) not in did and not (check[0] == 'fits' and self.inside(w, t)):
                raise Differs(f'the code does not check that {self.t.shown(t)} ' + {'fits': 'fits in 64 bits', 'equal': 'are the same'}.get(check[0], check[0]))

    def plain_check(self, w: Way, check: tuple[Any, ...]) -> tuple[Any, ...]:
        if check[0] in ('went well', 'made'):
            return check[0], check[1], tuple(self.plain(w, a) for a in check[2])
        return check[0], self.plain(w, check[1])

    def inside(self, w: Way, t: int) -> bool:
        """Whether this sum or difference fits because of its operands, or of less_fits or more_fits in machine/limits.chyp."""
        _, what, args = self.t.nodes[self.plain(w, t)]
        one = self.t.number(1)
        if self.span(w, t):
            return True
        if what == ('x86.addq', 0):
            return any(a == one and self.between(w, b, 'less') for a, b in (args, args[::-1]))
        return what == ('x86.subq', 0) and args[0] == one and self.between(w, args[1], 'more')

    def span(self, w: Way, t: int, deep: int = 6) -> Optional[tuple[int, int]]:
        """The least and the greatest number that this value can be. A constant that a bit pattern was cut with says a lot."""
        head, what, args = self.t.nodes[self.plain(w, t)]
        if head == 'n':
            return what, what
        if deep and head == 'call' and gives_rest(self.calls[what[0]].first) and self.c.library(REST):
            return rest(*(self.span(w, a, deep - 1) for a in args))
        if deep == 0 or head != 'box' or what[1] != 0 or what[0] not in SPANS:
            return None
        if what[0] == 'x86.subq' and (d := left_over(partial(self.made_by, w), t)):
            return rest(None, (d, d))
        return span(what[0], *(self.span(w, a, deep - 1) for a in args[:2]))

    def made_by(self, w: Way, t: int) -> Any:
        """A value as `left_over` takes it: a number, or the instruction that makes it and what that works on."""
        head, what, args = self.t.nodes[self.plain(w, t)]
        if head == 'n':
            return what
        return (what[0], [self.plain(w, a) for a in args]) if head == 'box' and what[1] == (what[0] == HIGH) else None

    def between(self, w: Way, t: int, side: str) -> bool:
        """Whether this value is less, or more, than some number."""
        n = self.t.value(t)
        if n is not None:
            return n < GREATEST if side == 'less' else n > LEAST
        i = w.inputs.get(t)
        if i is not None and i in getattr(self.hints, side).get(w.key, ()):
            return True
        for test, holds in w.holds.items():
            head, _, args = self.t.nodes[test]
            if head == 'lt' and holds and self.equal(w, args[side == 'more'], t):
                return True
        return False

    # --- who uses a pair or a row. Whoever gets one, a piece or a function, has to drop it or hand it on
    def owned(self, shapes: Any, values: list[int], needed: Optional[list[bool]] = None) -> list[tuple[int, int, bool]]:
        """The words among these that lead to pairs or rows, their kinds, and which of the two it is."""
        pairs = [(word, kind, False, i) for kind, word, i in self.pairs_in(shapes, values)]
        there = [(v, self.t.number(PAIR), True, i) for i, (v, r) in enumerate(zip(values, [r for s in shapes for r in rows(s)])) if r]
        return [(word, kind, row) for word, kind, row, i in [*pairs, *there] if needed is None or needed[i]]

    def pairs_in(self, shapes: Any, values: list[int]) -> list[tuple[int, int, int]]:
        one = self.t.number(PAIR)
        return [(one if k is None else values[k], values[i], i) for k, i in places(('all', *shapes))]

    def gets(self, w: Way, shapes: Any, values: list[int], needed: Optional[list[bool]] = None) -> None:
        for word, kind, row in self.owned(shapes, values, needed):
            self.own(w, word, kind, row, new=True)

    def number_here(self, w: Way, kind: int) -> bool:
        """Whether this is not the kind of a pair, on this way."""
        kind = self.plain(w, kind)
        n = self.t.value(kind)
        return n != PAIR if n is not None else self.answer(w, self.t.make('eq', None, sorted((self.t.number(PAIR), kind)))) is False

    def still(self, word: int) -> bool:
        """Whether this is written in the file: nobody counts who uses that. So is the program of a definition, whose address is
        24 bytes before its name, see heap.body in heap.chyp."""
        head, what, args = self.t.nodes[word]
        if head == 'box' and what[0] == 'x86.cmovq':
            return self.still(args[1]) and self.still(args[2])
        if head == 'box' and what[0] == 'x86_load64':
            head, what, _ = self.t.nodes[args[0]]
            return head == 'sum' and what == (-24, (1,))
        return head in ('symbol', 'n')

    def kind_of(self, w: Way, word: int) -> Optional[int]:
        """The kind that goes with this word, where the diagram got it from."""
        t = self.t
        word = self.plain(w, word)
        if word in w.owns:
            return w.owns[word][1]
        head, what, args = t.nodes[word]
        if head == 'box' and what[0] == 'x86_load64':
            return t.box('x86.movslq', [t.box('x86_load32', [t.total([(args[0], 1)], -8), args[1]], 1)[0], t.number(0)], 1)[0]
        if head in ('in', 'checked', 'call', 'system', 'trouble', 'n') and not (
                head == 'call' and (name := self.calls[what[0]].name).startswith('heap.') and name not in GIVE_NUMBERS) or (
                head == 'box' and '.load' not in what[0]):
            return t.number(NUMBER)              # one number, where a pair would be two, its kind and its word
        return None

    def one_side(self, w: Way, test: int, yes: bool) -> Optional[Way]:
        """The same way, where this test of a `cmov` has this answer. None if what is known says that it has not."""
        t = self.t
        done: dict[int, int] = {}

        def taken(x: int) -> int:
            if x not in done:
                head, what, args = t.nodes[x]
                if head == 'box' and what[0] == 'x86.cmovq' and self.equal(w, args[0], test):
                    done[x] = taken(args[1 if yes else 2])
                else:
                    inner = [taken(a) for a in args]
                    done[x] = x if inner == list(args) else t.make(head, what, sorted(inner) if head == 'eq' else inner)
            return done[x]
        side = w.split(w.at)
        side.holds = {taken(x): v for x, v in w.holds.items()}
        for x, v in side.holds.items():
            head, _, args = t.nodes[x]
            if head == 'eq' and None not in (ns := [t.value(a) for a in args]) and (ns[0] == ns[1]) != v:
                return None
        return side

    def right_kind(self, w: Way, word: int, kind: int) -> None:
        """A number that is taken for a pair would be used as an address."""
        t = self.t
        kind, word = self.plain(w, kind), self.plain(w, word)
        head, what, args = t.nodes[word]
        if self.still(word) and t.value(word) is None:       # an address in the file: what is there is no part of this check
            return
        if t.value(word) is not None:
            right: Optional[int] = t.number(NUMBER)
        elif head == 'box' and what[0] == 'x86.cmovq' and word not in w.owns:
            same, one, none = t.nodes[kind], t.number(1), t.number(0)
            chosen = same[2][1:] if same[0] == 'box' and same[1] == what and same[2][0] == args[0] else (kind, kind)
            if same[0] == 'box' and same[1] == ('x86.set', 0) and t.value(same[2][1]) == 0:         # 1 or 0, for the same test or for its opposite
                chosen = (one, none) if same[2][0] == args[0] else (none, one) if same[2][0] == t.opposite(args[0]) else chosen
            for a, k, yes in zip(args[1:], chosen, (True, False)):
                if side := self.one_side(w, args[0], yes):
                    self.right_kind(side, a, k)
            return
        else:
            right = self.kind_of(w, word)
        if right is None:
            raise NotRead(f'the kind of {t.shown(word)} is not known')
        right = self.plain(w, right)
        one = t.number(PAIR)
        if kind == right or kind == one and self.answer(w, t.make('eq', None, sorted((one, right)))) or self.number_here(w, kind) and self.number_here(w, right):
            return
        raise Differs(f'{t.shown(word)} is taken for a value of kind {t.shown(kind)}, and is of kind {t.shown(right)}')

    def own(self, w: Way, word: int, kind: int, row: bool, more: int = 1, new: bool = False) -> None:
        word = self.plain(w, word)
        if self.still(word) or not row and self.number_here(w, kind):
            return
        if not row and (word in w.owns or not new):
            self.right_kind(w, word, kind)
        n, kind, _ = w.owns.get(word, (0, kind, row))
        if n + more < 0:
            raise Differs(f'{self.t.shown(word)} is dropped or handed on more often than it is there')
        w.owns[word] = n + more, kind, row

    def hands(self, w: Way, shapes: Any, values: list[int], needed: Optional[list[bool]] = None) -> None:
        for word, kind, row in self.owned(shapes, values, needed):
            self.own(w, word, kind, row, -1)

    def empty(self, w: Way) -> None:
        """At the end of a way nothing may be left, or its memory is never used again. A row may."""
        for word, (n, kind, row) in w.owns.items():
            if n and not row and not self.number_here(w, kind):
                raise Differs(f'{self.t.shown(word)} is not dropped')

    def alive(self, w: Way, at: int, what: str, sides: tuple[tuple[int, bool], ...] = ()) -> None:
        """Whether nothing has dropped the pair or row that is at this address. `sides` are the tests that choose this address,
        and their answers."""
        at = self.plain(w, at)
        head, name, args = self.t.nodes[at]
        if at in w.owns and w.owns[at][0]:
            return
        if head == 'box' and name[0] == 'x86.cmovq':
            self.alive(w, args[1], what, (*sides, (args[0], True)))
            self.alive(w, args[2], what, (*sides, (args[0], False)))
        elif head == 'sum' or head == 'box' and name[0] in ('x86.addq', 'x86.subq'):
            for a in args:
                self.alive(w, a, what, sides)
        elif head == 'box' and name[0].startswith('x86_load'):
            # a pair that was found in another one is there as long as that one. What is found there and is no pair does not end
            kind = self.t.box('x86.movslq', [self.t.box('x86_load32', [self.t.total([(args[0], 1)], -8), args[1]], 1)[0], self.t.number(0)], 1)[0]
            if not self.number_here(w, kind) and all(self.if_pair(w, test, kind) in (None, answer) for test, answer in sides):
                self.alive(w, args[0], what, sides)
        elif at in w.owns and not self.number_here(w, kind := w.owns[at][1]):
            # not an address that is only used if it is no pair: a symbol, whose text is written in the file
            if all(self.if_pair(w, test, kind) in (None, answer) for test, answer in sides):
                raise Differs(f'{what} {self.t.shown(at)} after it was dropped')

    def if_pair(self, w: Way, test: int, kind: int) -> Optional[bool]:
        """The answer of a test if this is the kind of a pair, where that says enough."""
        n = self.worth(w, test, kind)
        return None if n is None else bool(n)

    def worth(self, w: Way, t: int, kind: int) -> Optional[int]:
        if self.equal(w, t, kind):
            return PAIR
        head, what, args = self.t.nodes[self.plain(w, t)]
        if head == 'n':
            return int(what)
        if head in ('eq', 'lt', 'not') or head == 'box' and what[0] == 'x86.set':
            found = [self.worth(w, a, kind) for a in args]
            ns = [n for n in found if n is not None]
            if len(ns) < len(found) or head == 'box' and ns[1]:
                return None
            return int(ns[0] == ns[1] if head == 'eq' else ns[0] < ns[1] if head == 'lt' else not ns[0] if head == 'not' else bool(ns[0]))
        return None

    def counts(self, w: Way, f: Function, given: list[int]) -> None:
        """A call that write.py put in: heap.keep, heap.drop and the like."""
        self.count = True
        t, name = self.t, f.name
        one = t.number(PAIR)
        if name.startswith('heap.array.'):
            kind, word, row = one, given[0], True
        elif name in ('heap.keep', 'heap.drop'):
            kind, word, row = given[0], given[1], False
        else:
            kind, word, row = one, given[0], False
        if '.keep' in name:
            self.alive(w, word, 'the code keeps')
            self.own(w, word, kind, row)
            return
        self.own(w, word, kind, row, -1)
        if '.open' in name:                      # the parts go on as pairs of their own
            for part, at in (('first', 0), ('second', 16)):
                if name in ('heap.open', 'heap.open.' + part):
                    short = t.box('x86_load32', [t.total([(word, 1)], at), self.heap], 1)[0]
                    self.own(w, t.box('x86_load64', [t.total([(word, 1)], at + 8), self.heap], 1)[0], t.box('x86.movslq', [short, t.number(0)], 1)[0], False)

    # --- the ends of a way
    def arrive(self, w: Way, keys: list[Any]) -> Any:
        """The code gets to the label of a piece. The diagrams have to go there too, with the same values."""
        while True:
            if not self.passes(w):
                raise Differs(f'the code goes on at {self.f.pieces[keys[0]].name} where the diagram ends with {w.piece.end if w.piece else ""}')
            assert w.waits
            if w.waits[0] in keys:
                break
            self.onward(w)
        k, given = w.waits
        self.level(w)
        p = self.f.pieces[k]
        label, regs = self.hints.labels[k]
        used = []
        for i, (kind, t) in enumerate(zip(p.inputs, given)):
            if kind != 'number':
                self.compare_world(w, kind, t)
                used.append(t)
                continue
            r = regs[i]
            if r is not None:
                self.compare(w, w.regs[r], t, f'%{r}, input {i + 1} of {p.name},')
                used.append(t)
            for side in ('less', 'more'):
                if i in getattr(self.hints, side).get(k, ()) and not self.between(w, self.plain(w, t), side):
                    raise Differs(f'input {i + 1} of {p.name} may be the {"greatest" if side == "less" else "least"} number that fits, as {self.t.shown(self.plain(w, t), 5)}')
        if 'mem' not in p.inputs or 'mem' not in self.gives:
            self.quiet(w)
        self.checked(w, used)
        self.hands(w, k, given, [r is not None for r in regs])
        self.empty(w)
        return k

    def level(self, w: Way) -> None:
        if self.t.nodes[w.regs['rsp']] != ('sp', 0, ()):
            raise Differs('the stack is not as it was')

    def never(self, w: Way, t: int) -> bool:
        """Whether this sum, difference or product never fits in 64 bits."""
        head, what, args = self.t.nodes[self.plain(w, t)]
        return head == 'box' and what[1] == 0 and what[0] in NEVER and never(what[0], *(self.span(w, a) for a in args[:2]))

    def cut_short(self, w: Way) -> bool:
        """The code stops before its diagram ends. That is right if the diagram works out a number that never fits in 64 bits, or an answer
        of a function that never gives one, and if everything that can be seen from outside and does not need it was done before."""
        t = self.t
        head, what, given = t.nodes[w.regs[TROUBLE]]
        if head == 'trouble' and self.calls[what].stops:
            self.trusts.add(what)

            def needs(x: int) -> bool:
                return t.nodes[x][0] in ('call', 'trouble') and (t.nodes[x][1] if t.nodes[x][0] == 'trouble' else t.nodes[x][1][0]) == what and t.nodes[x][2] == given
        elif w.regs[TROUBLE] == t.number(TOO_BIG):
            def find(x: Way) -> Optional[int]:
                return next((v for v, check in x.checks.items() if check[0] == 'fits' and self.never(x, v)), None)
            if (found := self.ahead(w, find)) is None:
                return False

            def needs(x: int) -> bool:
                return x == found
        else:
            return False
        if not self.f.stops:
            raise Differs('the function stops, and those that call it do not know')
        done: dict[int, bool] = {}

        def later(x: int) -> bool:
            if x not in done:
                done[x] = needs(x) or any(later(a) for a in t.nodes[x][2])
            return done[x]
        before = [v for v in w.seen if self.shows(v) and not later(v)]
        made: set[int] = set()
        todo = [self.plain(w, v) for v in (w.out, *w.memory)]
        while todo:
            if (v := todo.pop()) not in made:
                made.add(v)
                todo += t.nodes[v][2]
        for v in before:
            if self.plain(w, v) not in made:
                raise Differs(f'the code stops before {t.shown(v)}, which does not need the number that never fits')
        w.must = [v for v in w.must if not later(v)]
        self.checked(w, [v for v in (w.out, *w.memory) if not later(v)])
        self.short = True
        return True

    def shows(self, v: int) -> bool:
        """Whether this is the memory or the output after something that can be seen from outside."""
        head, what, _ = self.t.nodes[v]
        if head == 'system':
            return what[1] > 0
        if head not in ('call', 'checked'):
            return False
        f = self.calls[what[0]]
        ks = kinds(f.result) if f.result else []
        return what[1] < len(ks) and ks[what[1]] != 'number' and (not f.name.startswith('heap.') or f.name.startswith('heap.run'))

    def returned(self, w: Way) -> None:
        self.level(w)
        if self.cut_short(w):
            return
        p = self.until(w, ('ret', 'stop'), 'returns')
        if p.end == 'stop':
            if not self.f.stops:
                raise Differs('the function stops, and those that call it do not know')
            self.compare(w, w.regs[TROUBLE], w.ends[0], 'the reason to stop')
            self.checked(w, w.ends[:1])
            return
        self.back = True
        free = iter(RESULTS)
        for i, (kind, t) in enumerate(zip(self.gives, w.ends)):
            if kind == 'number':
                r = next(free)
                self.compare(w, w.regs[r], t, f'%{r}, answer {i + 1},')
            else:
                self.compare_world(w, kind, t)
        if self.f.stops:
            self.compare(w, w.regs[TROUBLE], self.t.number(0), f'%{TROUBLE}, which says that all went well,')
        self.quiet(w)
        self.checked(w, w.ends)
        self.hands(w, [self.f.result], w.ends)
        self.empty(w)

    def left(self, w: Way, label: str) -> None:
        self.level(w)
        p = self.until(w, ('leave',), 'goes to another function')
        self.back = True
        if p.goto != label:
            raise Differs(f'the code goes to {label or "an address"} and the diagram to {p.goto or "an address"}')
        for r, t in zip(ARGS if p.goto else ['rax', *ARGS], w.ends):
            self.compare(w, w.regs[r], t, f'%{r}')
        self.quiet(w)
        self.checked(w, w.ends)
        self.hands(w, [ANY_SHAPE, ANY_SHAPE] if p.goto else ['number', ANY_SHAPE], w.ends)
        self.empty(w)

    def ended(self, w: Way) -> None:
        self.until(w, ('exit',), 'ends the program')
        self.compare(w, w.regs['rdi'], w.ends[0], 'the exit code')
        for t in w.ends[1:]:
            if self.plain(w, t) not in {self.plain(w, m) for m in w.memory | {w.out, self.heap}}:
                raise Differs('not everything is written before the program ends')
        self.checked(w, w.ends)

    # --- the side of the code
    def run(self) -> None:
        first = self.f.first
        label, regs = self.hints.labels[first]
        numbers = [i for i, k in enumerate(self.f.pieces[first].inputs) if k == 'number']
        if label == self.f.label and any(r not in (None, a) for r, a in zip((regs[i] for i in numbers), ARGS)):
            raise Differs('the inputs are not where the functions that call this one put them')
        self.follow(first, 0, dict(zip(numbers, ARGS)))
        done: set[Any] = {first} if label == self.f.label else set()
        while new := [k for k in self.reached if k not in done]:
            for k in new:
                done.add(k)
                label, regs = self.hints.labels[k]
                self.follow(k, self.spots[label], {i: r for i, r in enumerate(regs) if r is not None})
        if left := set(range(len(self.src.code))) - self.passed:
            self.start, self.at = self.f.name, min(left)
            raise Differs('nothing leads to this instruction')

    def follow(self, k: Any, at: int, places: dict[int, str]) -> None:
        """Every way from here, with the inputs of the piece in these registers."""
        p = self.f.pieces[k]
        self.start, self.at = p.name, at
        given = [self.t.make('in', i) for i in range(len(p.inputs))]
        by = {kind: t for kind, t in zip(p.inputs, given) if kind != 'number'}
        given = [t if kind == 'number' else by[kind] for kind, t in zip(p.inputs, given)]      # there is one memory, however often it goes in
        self.memory, self.output = by.get('mem', self.heap), by.get('out', self.t.make('nothing written', None))
        regs = {r: self.t.unknown() for r in [*POOL, FLAGS, *VECTORS]}
        regs['rsp'] = self.t.make('sp', 0)
        regs.update({r: given[i] for i, r in places.items()})
        self.steps = 0
        start = Way(at, regs, {}, {self.memory}, self.output, (k, given), inputs={t: i for i, t in enumerate(given)}, key=k)
        self.gets(start, k, given, [i in places for i in range(len(given))])
        todo, moved = [start], False
        while todo:
            w = todo.pop()
            while True:
                if moved and w.at in self.pieces_at:
                    self.reached[self.arrive(w, self.pieces_at[w.at])] = None
                    break
                moved = True
                more = self.step(w)
                if more is None:
                    break
                todo += more

    def spot(self) -> str:
        line, name, args = self.src.code[min(self.at, len(self.src.code) - 1)]
        return f', from {self.start} on, at `{name} {", ".join(args)}` in line {line - 1} of the function'

    def step(self, w: Way) -> Optional[list[Way]]:
        """One instruction. Gives other ways from here on, or None if this one ends."""
        self.steps += 1
        if self.steps > MOST:
            raise NotRead('it is too long')
        if w.at >= len(self.src.code):
            raise Differs('the code runs past the end of the function')
        line, name, args = self.src.code[w.at]
        self.at = w.at
        self.passed.add(w.at)
        w.at += 1
        if name == 'pushq' and args == ['%rsp']:
            self.library(w)
            return []
        if name == 'jmp':
            if args[0] == '*%rax':
                self.left(w, '')
                return None
            if args[0] not in self.spots:
                self.left(w, args[0])
                return None
            w.at = self.spots[args[0]]
        elif name == 'ret':
            self.returned(w)
            return None
        elif name == 'call':
            if args[0] not in self.changes:
                raise Differs(f'the code calls {args[0]} and does not prepare the stack for a C library')
            self.call(w, self.calls[args[0]])
        elif name == 'syscall':
            return self.system(w)
        elif name == 'jo':
            return self.overflow(w, args[0])
        elif name[0] == 'j' and name[1:] in CONDITIONS:
            return self.jump(w, CONDITIONS[name[1:]], args[0])
        else:
            self.compute(w, line, name, args)
        return []

    def compute(self, w: Way, line: int, name: str, args: list[str]) -> None:
        """An instruction that goes on with the next one, as decode.py reads it."""
        if name == 'vzeroupper' or any(re.match('%[xy]mm', a) for a in args):
            self.vector(w, line, name, args)
            return
        try:
            steps = Instruction(self.src, w.at - 1, line).read(name, args)
        except AsmError as e:
            raise NotRead(f'it has the instruction {name}') from e
        t = self.t
        temps: dict[str, int] = {}

        def value(a: Any) -> int:
            if isinstance(a, int):
                if FAR <= a < FAR + (1 << 48):
                    return t.total([(t.make('symbol', self.src.away[(a - FAR) >> 32]), 1)], (a - FAR) % 2**32)
                return t.number(a)
            return temps[a] if a in temps else w.regs[a]
        for i in steps:
            if i.kind != 'op':
                raise NotRead(f'it has the instruction {name}')
            given = [value(a) for a in i.args if a != MEM]
            outs = self.touch(w, i.box, given, len(i.outs)) if MEM in i.args else self.stacked(i.box, given, len(i.outs)) or t.box(i.box, given, len(i.outs))
            for o, v in zip([o for o in i.outs if o != MEM], outs):
                if o in i.unset:
                    v = t.unknown()
                (temps if o.startswith('temp') else w.regs)[o] = v
        low = t.nodes[w.regs['rsp']]
        if low[0] != 'sp' or low[1] > 0:
            raise Differs('the stack is not where it was')
        w.slots = {k: v for k, v in w.slots.items() if k >= low[1]}

    def stacked(self, box: str, args: list[int], outs: int) -> Optional[list[int]]:
        """Moving the end of the stack."""
        if box in ('x86.addq', 'x86.subq') and self.t.nodes[args[1]][0] == 'sp':
            n = self.t.value(args[0])
            if n is None:
                raise NotRead('it moves the stack by an unknown distance')
            return [self.t.make('sp', self.t.nodes[args[1]][1] + (n if box == 'x86.addq' else -n)), *(self.t.unknown() for _ in range(outs - 1))]
        return None

    def touch(self, w: Way, box: str, args: list[int], outs: int) -> list[int]:
        """A box that reads or writes memory."""
        t = self.t
        if box == 'x86.push':
            at = t.nodes[args[0]][1] - 8
            w.slots[at] = args[1]
            return [t.make('sp', at)]
        if box == 'x86.pop':
            at = t.nodes[args[0]][1]
            if at >= 0:
                raise Differs('the code takes more from the stack than it put there')
            return [t.make('sp', at + 8), w.slots.get(at, t.unknown())]
        store = box.startswith('x86_store')
        head, at, _ = t.nodes[args[-1]]
        if head == 'sp':
            if box not in ('x86_load64', 'x86_store64') or at % 8 or not t.nodes[w.regs['rsp']][1] <= at < 0:
                raise Differs('the code uses the stack outside its own part')
            if store:
                w.slots[at] = args[0]
                return []
            return [w.slots.get(at, t.unknown())]
        found = self.look(w, [t.box(box, [*args, m], 1)[0] for m in [*sorted(w.memory), self.heap]])
        if found is None and not store and '(' in self.src.code[w.at - 1][2][-1]:
            return [t.unknown()]                 # decode.py reads the whole register before `movb` writes a part. That is looked at in `box`
        if found is None:
            raise Differs(f'the code {"writes" if store else "reads"} at {t.shown(args[-1])}, and the diagram does not')
        self.alive(w, args[-1], 'the code uses')
        if store:
            self.changed(w, t.nodes[found][2][-1], found)
            return []
        return [found]

    def changed(self, w: Way, before: int, after: int) -> None:
        """Another name for the memory. Pairs and rows that are used stay as they were."""
        w.memory = w.memory | {after} if before == self.heap else {after}

    def jump(self, w: Way, cond: str, to: str) -> Optional[list[Way]]:
        t = self.t
        flags = w.regs[FLAGS]
        there = self.spots.get(to)
        if there is None:
            raise NotRead(f'it jumps to {to}')
        compared = t.nodes[flags]
        if cond == 'b' and compared[1] == ('x86.cmpq', 0) and compared[2] == (t.make('symbol', 'stack.floor'), w.regs['rsp']):
            self.trap(w, there, t.number(TOO_DEEP))
            self.deep |= w.key is self.f.first and not w.did
            return []
        test = t.test(cond, flags)
        head, _, inner = t.nodes[test]
        apart = head == 'not'
        if apart:
            head, _, inner = t.nodes[inner[0]]
        if head == 'eq' and self.answer(w, test) is None:
            # taken if the two are not the same: does the function stop there?
            if apart and (found := self.look_for_check(w, inner)) is not None and self.trap(w, there, t.number(NOT_EQUAL), sure=False):
                w.did.add(('equal', found))
                a, b = t.nodes[found][2]
                self.learn(w, a, b)
                self.learn(w, found, a)
                return []
            if apart and self.equal(w, *inner) and self.trap(w, there, t.number(NOT_EQUAL), sure=False):
                return []                        # checked before on this way, so it doesn't jump
            for zero, v in (inner, inner[::-1]):
                if t.value(zero) == 0 and t.nodes[v][0] == 'trouble':
                    label, args = t.nodes[v][1:]
                    if apart and self.trap(w, there, v, sure=False):
                        w.did.add(('went well', label, args))
                        return []
                    if any(t.nodes[s][0] == 'checked' and t.nodes[s][1][0] == label for s in w.seen):
                        return self.well_or_not(w, there, apart, v)
        self.until(w, ('branch',), 'tests something')
        test = self.plain(w, test)
        while (wanted := self.plain(w, w.ends[0])) not in (test, t.opposite(test)) and self.passes(w):
            self.until(w, ('branch',), 'tests something')
        if test not in (wanted, t.opposite(wanted)):
            raise Differs(f'the code tests {t.shown(test)} and the diagram {t.shown(wanted)}')
        self.checked(w, w.ends[:1])
        known = self.answer(w, test)
        if known is not None:                    # it was tested before on this way
            if known:
                if w.at < len(self.src.code) and self.src.code[w.at][1] == 'jmp':
                    self.passed.add(w.at)        # the way to the other side, which can't run
                w.at = there
            self.side(w, known == (test == wanted))
            return []
        other = w.split(there)
        self.side(other, test == wanted)
        self.side(w, test != wanted)
        return [other]

    def side(self, w: Way, yes: bool) -> None:
        """Go on with one of the two sides of a branch."""
        assert w.piece
        test, no = w.ends[0], not yes
        (first, n), (second, _) = w.piece.to
        w.waits = (first, w.ends[1:1 + n]) if yes else (second, w.ends[1 + n:])
        head, _, inner = self.t.nodes[test]
        w.holds[inner[0] if head == 'not' else test] = yes != (head == 'not')

    def answer(self, w: Way, test: int) -> Optional[bool]:
        """Whether it holds, if that is known on this way."""
        head, _, inner = self.t.nodes[test]
        test = inner[0] if head == 'not' else test
        kind, _, args = self.t.nodes[self.plain(w, test)]
        a, b = [self.t.value(x) for x in args] if kind in ('eq', 'lt') else (None, None)
        if a is not None and b is not None:      # two numbers: the other side can't run
            return (signed(a, 64) == signed(b, 64) if kind == 'eq' else signed(a, 64) < signed(b, 64)) != (head == 'not')
        found = next((yes for t, yes in w.holds.items() if self.equal(w, t, test)), None)
        return found if found is None else found != (head == 'not')

    def look_for_check(self, w: Way, pair: tuple[int, ...]) -> Optional[int]:
        """The check in the diagram that these two are the same."""
        want = {self.plain(w, x) for x in pair}

        def found(x: Way) -> Optional[int]:
            return next((v for v, check in x.checks.items() if check[0] == 'equal' and ('equal', v) not in x.did
                         and {self.plain(x, a) for a in self.t.nodes[v][2]} == want), None)
        return self.ahead(w, found)

    def well_or_not(self, w: Way, there: int, apart: bool, trouble: int) -> list[Way]:
        """`checked` gives 0 for what a function does not give because it stopped."""
        t = self.t
        other = w.split(there)
        _, label, args = t.nodes[trouble]
        for way, well in ((other, not apart), (w, apart)):
            for i, k in enumerate(kinds(self.calls[label].result)):
                if k == 'number':
                    given = t.make('checked', (label, i), args)
                    way.same = {**way.same, self.plain(way, given): t.make('call', (label, i), args) if well else t.number(0)}
                    self.keep = [*self.keep, way.same]
            way.holds[t.make('eq', None, sorted((t.number(0), trouble)))] = well
            if not well:                         # it gave nothing
                way.owns = {v: x for v, x in way.owns.items() if t.nodes[v][0] != 'call' or t.nodes[v][1][0] != label or t.nodes[v][2] != args}
            if well:
                way.did.add(('went well', label, args))
        return [other]

    def overflow(self, w: Way, to: str) -> list[Way]:
        """`jo`, just after a sum, a difference or a product."""
        t = self.t
        box = self.last(w)
        if box not in ('x86.addq', 'x86.subq', 'x86.imulq') or to not in self.spots:
            raise NotRead('it has a jo that does not come after a sum, a difference or a product')
        value = w.regs[self.src.code[w.at - 2][2][-1][1:]]
        if (found := self.look(w, [value])) is None:
            raise Differs(f'the code works out {t.shown(value)}, and the diagram does not')
        have = {self.plain(w, v) for v, check in w.checks.items() if check[0] == 'fits'}
        if self.plain(w, found) not in have:
            raise Differs(f'the code checks that {t.shown(value)} fits in 64 bits, and the diagram does not')
        self.trap(w, self.spots[to], t.number(TOO_BIG))
        w.did.add(('fits', found))
        return []

    def last(self, w: Way) -> str:
        """The box of the instruction before this one, if every way here comes from it."""
        at = w.at - 2
        if at < 0 or at + 1 in self.spots.values():
            return ''
        name, args = self.src.code[at][1:]
        return 'x86.' + name if len(args) == 2 and args[1][:1] == '%' and args[1][1:] in WIDE else ''

    def trap(self, w: Way, at: int, reason: int, sure: bool = True) -> bool:
        """Whether the function gives up from here on, and says why."""
        x = w.split(at)
        for _ in range(8):
            if x.at >= len(self.src.code):
                break
            line, name, args = self.src.code[x.at]
            self.passed.add(x.at)
            x.at += 1
            if name == 'jmp' and args[0] in self.spots:
                x.at = self.spots[args[0]]
            elif name == 'ret':
                if self.f.stops and self.t.nodes[x.regs['rsp']] == ('sp', 0, ()) and x.regs[TROUBLE] == reason:
                    return True
                break
            elif name in ('movq', 'addq') and '(' not in ''.join(args):
                self.compute(x, line, name, args)
            else:
                break
        if sure:
            raise Differs(f'the code does not stop with the reason {self.t.shown(reason)} where it has to')
        return False

    def forgets(self, w: Way, regs: Iterable[str]) -> None:
        w.regs.update({r: self.t.unknown() for r in [*regs, FLAGS]})

    def vector(self, w: Way, line: int, name: str, args: list[str]) -> None:
        """An instruction on 16 or 32 bytes."""
        t = self.t
        if name == 'vzeroupper':
            w.regs.update({r: t.unknown() for r in VECTORS if self.wide(w.regs[r])})
            return
        width = 'y' if name[0] == 'v' else 'x'
        name_of = {f'%{width}mm{k}': r for k, r in enumerate(VECTORS)}
        *sources, to = args
        given = [w.regs[name_of[a]] for a in sources if a in name_of]
        memory = [a for a in sources if '(' in a]
        if any(self.wide(v) != (width == 'y') and t.nodes[v][0] != '?' for v in given):
            raise Differs(f'{name} gets a register of another size')
        box = ''
        if name in ('movdqu', 'vmovdqu') and memory and not given:
            box = f'x86.{name}.load'
        elif name == 'movdqa' and len(given) == 1:
            w.regs[name_of[to]] = given[0]
            return
        elif name in SIXTEEN and len(given) == 1 and to in name_of:
            box, given = f'x86.{name}.x', [*given, w.regs[name_of[to]]]
        elif name in THIRTY_TWO and len(given) == 2:
            box = f'x86.{name}.y'
        elif name in THIRTY_TWO and len(given) == 1 and args[0] == memory[0]:
            box = f'x86.{name}.load'
        elif name == 'vpsrlw' and args[0] == '$4' and len(given) == 1:
            box = 'x86.vpsrlw.four.y'
        elif name in ('pmovmskb', 'vpmovmskb') and len(given) == 1 and REG.get(to[1:], ('', 0))[1] == 32:
            w.regs[REG[to[1:]][0]] = t.box(f'x86.{name}.{width}', given, 1)[0]
            return
        if not box or to not in name_of or len(given) + len(memory) != len(args) - (args[0] == '$4') - (name not in SIXTEEN):
            raise NotRead(f'it has the instruction {name}')
        if memory:
            m = re.fullmatch(r'(-?\d+)?\(%(\w+)(?:,%(\w+))?\)', memory[0])
            if not m or any(r and r not in POOL for r in m.groups()[1:]):
                raise NotRead(f'it has the instruction {name}')
            at = t.total([(w.regs[r], 1) for r in m.groups()[1:] if r], int(m.group(1) or 0))
            found = self.look(w, [t.box(box, [*given, at, x], 1)[0] for x in [*sorted(w.memory), self.heap]])
            if found is None:
                raise Differs(f'the code reads at {t.shown(at)}, and the diagram does not')
        else:
            found = t.box(box, given, 1)[0]
        w.regs[name_of[to]] = found

    def wide(self, v: int) -> bool:
        head, what, _ = self.t.nodes[v]
        return head == 'box' and what[0].startswith('x86.v')

    def call(self, w: Way, f: Function) -> None:
        t = self.t
        ks = f.inputs
        free = iter(ARGS)
        given = [w.regs[next(free)] if k == 'number' else -1 for k in ks]
        worlds = [[{'mem': m, 'out': w.out}.get(k, a) for k, a in zip(ks, given)] for m in [*sorted(w.memory), self.heap]]
        made = kinds(f.result) if f.result else []
        options = [t.make(head, what, args) for args in worlds for head, what in
                   ([('call', (f.label, i)) for i in range(max(1, len(made)))] + [('trouble', f.label)])]
        found = self.look(w, options)
        w.slots = {k: v for k, v in w.slots.items() if k >= t.nodes[w.regs['rsp']][1]}
        if found is None:
            if f.label in self.counting:         # put in by write.py: who uses a pair or a row
                self.counts(w, f, given)
                self.forgets(w, [*self.changes[f.label], *VECTORS])
                return
            raise Differs(f'the code calls {f.label} with {", ".join(t.shown(self.plain(w, a)) for a in worlds[0])}, and the diagram does not')
        args = t.nodes[found][2]
        for a in args:
            if t.nodes[a][0] in ('in', 'call'):
                self.alive(w, a, f'the code gives {f.label}')
        self.hands(w, [ANY_SHAPE, ANY_SHAPE] if f.name == 'heap.pair' else f.first, list(args))
        self.forgets(w, [*self.changes[f.label], *VECTORS])
        free = iter(RESULTS)
        for i, k in enumerate(made):
            value = t.make('call', (f.label, i), args)
            if k == 'number':
                w.regs[next(free)] = value
            elif k == 'mem':
                self.changed(w, next(a for a, b in zip(args, ks) if b == 'mem'), value)
            else:
                w.out = value
        if f.stops:
            w.regs[TROUBLE] = t.make('trouble', f.label, args)
        w.did.add(('made', f.label, args))
        given = [t.make('call', (f.label, i), args) for i in range(len(made))]
        if f.name == 'heap.pair' or f.name in NEW_ROWS:
            self.own(w, given[0], t.number(PAIR), f.name in NEW_ROWS, new=True)
        elif made:
            self.gets(w, [f.result], given)

    def library(self, w: Way) -> None:
        """A call of a C library, as in x86/control/sysv.chyp. rsp goes on the stack twice, so that it is found again after `andq`
        makes it a multiple of 16: these lines together leave it as it was."""
        t = self.t
        lines = [(n, a) for _, n, a in self.src.code[w.at - 1:w.at + 5]]
        name = lines[4][1][0] if len(lines) == 6 and lines[4][0] == 'call' else ''
        if lines != [('pushq', ['%rsp']), ('pushq', ['(%rsp)']), ('andq', ['$-16', '%rsp']), ('xorl', ['%eax', '%eax']), ('call', [name]),
                     ('movq', ['8(%rsp)', '%rsp'])]:
            raise NotRead('it uses the stack in another way')
        self.passed.update(range(w.at - 1, w.at + 5))
        w.at += 5
        before: dict[int, int] = {}

        def match(x: Way) -> Optional[int]:
            for s in x.seen:
                head, what, inner = t.nodes[s]
                if head == 'system' and what[1] == 0 and what[0].startswith(CLIB) and what[0].split('.')[2] == name:
                    for m in [*sorted(x.memory), self.heap]:
                        given = [*(x.regs[r] for r, _ in zip(ARGUMENTS, inner[1:])), m]
                        if len(given) == len(inner) and all(self.equal(x, a, b) for a, b in zip(given, inner)):
                            before[s] = m
                            return s
            return None
        found = self.ahead(w, match)
        if found is None:
            raise Differs(f'the code calls {name} of a C library, and the diagram does not with these inputs')
        _, (box, _), args = t.nodes[found]
        self.forgets(w, [r for r in [*POOL, *VECTORS] if r not in KEEPS])
        w.regs['rax'] = found
        self.changed(w, before[found], t.make('system', (box, 1), args))

    def system(self, w: Way) -> Optional[list[Way]]:
        t = self.t
        n = t.value(w.regs['rax'])
        if n == EXIT:
            self.ended(w)
            return None
        options: dict[int, int] = {}

        def match(x: Way) -> Optional[int]:
            for s in x.seen:
                head, what, inner = t.nodes[s]
                if head == 'system' and what[1] == 0 and NUMBERS_OF.get(what[0]) == n:
                    both = what[0].startswith('syscall.')
                    for m in [*sorted(x.memory), self.heap]:
                        given = [*(x.regs[r] for r, _ in zip(SYSTEM[1:], inner[both + 1:])), m, *[x.out] * both]
                        if [self.plain(x, a) for a in given] == [self.plain(x, a) for a in inner]:
                            options[s] = m
                            return s
            return None
        found = self.ahead(w, match)
        if found is None:
            raise Differs(f'the code makes system call {n}, and the diagram does not')
        _, (box, _), args = t.nodes[found]
        self.forgets(w, ['rax', 'rcx', 'r11'])

        def result(i: int) -> int:
            return t.make('system', (box, i), args)
        if box == 'syscall.write':
            w.regs['rax'], w.out = result(0), result(1)
            return []
        w.regs['rax'] = result(0)
        self.changed(w, options[found], result(1))
        if box == 'syscall.read':
            w.out = result(2)
        return []


def table_names() -> set[str]:
    if not NAMES:
        NAMES.update('x86.' + n for n in table() if 'x86.' + n not in STACK_BOXES)
    return NAMES


NAMES: set[str] = set()


def vector_boxes() -> set[str]:
    return {'x86.pmovmskb.x', 'x86.vpmovmskb.y', 'x86.vpsrlw.four.y', *(f'x86.{n}.x' for n in SIXTEEN), *(f'x86.{n}.y' for n in THIRTY_TWO),
            *(f'x86.{n}.load{at}' for n in ('movdqu', 'vmovdqu', *THIRTY_TWO) for at in ('', '.at'))}


# ------------------------------------------------------------ the whole program

START = re.compile(r'\t\.text\n\t\.globl\t_start\n_start: *(?:#.*)?\n(\tmovq\t%(?:rsp|rdx), %rdi\n)?(\tmovq\t\$stack\.top, %rsp\n)?\s*')


ALONE = re.compile(r'\t\.text\n\t\.globl\t(\S+)\n\t\.type\t\1, @function\n(?:\1:\n((?:\tpushq\t%\w+\n)*)'
                   r'(\tmovq\t%rsp, %rax\n\tmovq\t\$stack\.top, %rsp\n\tpushq\t%rax\n)?\tcall\t(\S+)\n(\tpopq\t%rsp\n)?((?:\tpopq\t%\w+\n)*)\tret\n)?\s*')


def starts_alone(before: str, texts: dict[str, str], first: str, symbol: str) -> None:
    """What comes before a function that C calls: it gets there as C left everything, and C gets its registers and its stack back."""
    m = ALONE.fullmatch(before)
    if not m or m.group(1) != symbol or (m.group(4) or symbol) != first:
        raise Differs('the text does not start with the function that C calls')
    pushed, popped = (re.findall(r'%(\w+)', m.group(k) or '') for k in (2, 6))
    if pushed != popped[::-1] or len(set(pushed)) != len(pushed) or not set(pushed) <= set(KEEPS) or bool(m.group(3)) != bool(m.group(5)):
        raise Differs('what is put on the stack for C is not what is taken from it')
    if lost := changed_registers(texts)[first] & set(KEEPS) - set(pushed):
        raise Differs(f'%{sorted(lost)[0]} is not given back to C as it was')
    if any('stack.floor' in t for t in texts.values()) and not m.group(3):
        raise Differs('the stack is not where the function looks for its end')


def parts_of(text: str, labels: set[str], first: str, symbol: str = '') -> dict[str, str]:
    """The text of each function. Every line of the file has to be in one, or in the start, or in the data. `symbol` is the name of a function
    that C calls, if this is no program."""
    text = re.sub(r'\A(?:#.*\n)+', '', text)
    code, *data = re.split(r'(?m)^(?=\t\.(?:section|data|bss)\b)', text)
    parts: list[tuple[str, list[str]]] = [('', [])]
    for line in code.splitlines():
        if line.endswith(':') and line[:-1] in labels:
            parts.append((line[:-1], []))
        parts[-1][1].append(line)
    before = '\n'.join(l for l in parts.pop(0)[1] if not l.startswith('#')) + '\n'
    if len({n for n, _ in parts}) != len(parts):
        raise Differs('a label is in the text twice')
    if not parts or parts[0][0] != first:
        raise Differs('the program does not start with its first function')
    for line in ''.join(data).splitlines():
        if not re.fullmatch(r'\s*(#.*)?|\t\..*|[\w.$]+:', line) or line.startswith('\t.text') or re.match(r'\t\.section\t\.text', line):
            raise Differs(f'`{line.strip()}` is in the data')
    texts = {n: '\n'.join(ls) + '\n' for n, ls in parts}
    if symbol:
        starts_alone(before, texts, first, symbol)
        return texts
    if not (m := START.fullmatch(before)):
        raise Differs('the program does not start with its first function')
    if 'stack.floor' in code and not m.group(2):
        raise Differs('the stack is not where the program looks for its end')
    if not m.group(1) and reads(texts, first, 'rdi'):
        raise Differs('the first function looks for what the system gives, and does not get it')
    return texts


def changed_registers(texts: dict[str, str]) -> dict[str, set[str]]:
    """The registers that each function may change, with those that it calls: all that are in its text."""
    calls: dict[str, set[str]] = {}
    out: dict[str, set[str]] = {}
    for n, text in texts.items():
        out[n] = {REG[r][0] for r in re.findall(r'%(\w+)', text) if r in REG}
        for name, more in (('syscall', ('rax', 'rcx', 'r11')), ('cqto', ('rdx',)), ('idivq', ('rax', 'rdx'))):
            if f'\t{name}' in text:
                out[n].update(more)
        away = set(re.findall(r'\t(?:call|jmp)\t(\S+)', text)) - set(re.findall(r'(?m)^(\S+):$', text))
        if not away <= texts.keys():             # a C library, or an address
            out[n] = set(POOL)
        calls[n] = away & texts.keys()
    while True:
        new = {n: rs.union(*(out[m] for m in calls[n])) for n, rs in out.items()}
        if new == out:
            return {n: rs - {'rsp'} for n, rs in out.items()}
        out = new


def read_back(c: Compiler, text: str) -> Report:
    """Compare the text of a program with the pieces of its functions. Raises Differs if they are not the same."""
    report = Report()
    functions = {f.label: f for f in c.functions.values()}
    texts = parts_of(text, set(functions), c.starts, c.alone.symbol if c.alone else '')
    if missing := functions.keys() - texts.keys():
        raise Differs(f'{", ".join(sorted(missing))} is not in the text')
    changes = changed_registers(texts)
    round_: dict[str, set[str]] = {n: (set(re.findall(r'\t(?:call|jmp)\t(\S+)', t)) & texts.keys()) - {n} | set(re.findall(rf'\tcall\t({re.escape(n)})$', t, re.M)) for n, t in texts.items()}
    trusts: dict[str, str] = {}                  # functions that have to be without an answer -> one that takes that for granted
    back: set[str] = set()                       # functions that may give one
    looks: set[str] = set()                      # functions that stop before the stack is full
    for label, f in functions.items():
        try:
            r = None
            r = Reader(c, f, texts[label], c.hints[label], changes)
            r.run()
        except NotRead as e:
            report.unread.append((f.name, str(e)))
            back.add(label)
            if r is None or r.deep or not r.passed:      # it is named as not read, so nothing is said about it
                looks.add(label)
            continue
        except Differs as e:
            raise Differs(f'{f.name}{r.spot() if r else ""}: {e}') from None
        if r.deep:
            looks.add(label)
        report.read.append(f.name)
        trusts.update(dict.fromkeys(r.trusts, f.name))
        if r.back:
            back.add(label)
        if r.short:
            report.short.append(f.name)
        if r.count:
            report.counting.append(f.name)
    for label in trusts.keys() & back:
        raise Differs(f'{trusts[label]} stops after it calls {functions[label].name}, which may give an answer')
    report.either = [f.name for f in c.functions.values() if either_first(c, f)]
    rest = {n: ms - looks for n, ms in round_.items() if n not in looks}
    for label in rest:
        if again(label, rest):
            raise Differs(f'{functions[label].name} calls itself, and does not look at how much of the stack is left')
    return report


def either_first(c: Compiler, f: Function) -> bool:
    """Whether a piece writes something, and may stop, and neither needs the other. Then the diagram does not say which is first."""
    calls = {g.label: g for g in c.functions.values()}
    for k, p in f.pieces.items():
        if f.left is not None and (k not in f.left or k in f.short):
            continue                             # looked at in `cut_short`
        g = p.picked
        writes, stops = [], []
        for e in g.edges():
            box = str(g.edge_data(e).value)
            called = calls.get(box.split('.', 1)[1]) if box.startswith(('call.', 'checked.')) else None
            if box in NUMBERS_OF or outside(box) or called and called.result and 'out' in kinds(called.result):
                writes.append(e)
            if box.endswith(('.jo', '.jne')) or called and called.stops and box.startswith('call.'):
                stops.append(e)

        def needs(e: int) -> set[int]:
            todo = [e]
            seen: set[int] = set()
            while todo:
                new = {d for v in g.source(todo.pop()) for d in g.in_edges(v)} - seen
                seen |= new
                todo += new
            return seen
        before = {e: needs(e) for e in {*writes, *stops}}
        if any(x != y and x not in before[y] and y not in before[x] for x in writes for y in stops):
            return True
    return False


def look_again(c: Compiler, path: str) -> Report:
    """Read the file that the assembler gets."""
    with open(path) as f:
        return read_back(c, f.read())


def again(label: str, calls: dict[str, set[str]]) -> bool:
    """Whether a function leads to itself."""
    todo, seen = list(calls[label]), set()
    while todo:
        n = todo.pop()
        if n == label:
            return True
        if n not in seen:
            seen.add(n)
            todo += calls[n]
    return False
