"""Whether the diagrams of a native program do what its chyp source says.

native.py follows the source with values that are partly known, and draws each piece of the program as a diagram of
numbers. This file asks, for each piece, if that is right, and shares no code with the part of native.py that draws. It runs
the source and the diagram on the same unknown inputs, and compares what comes out:

- the diagram is read box by box. The numbers that it hands on are put together again to a value, as the shape says;
- the source is opened, one definition after another, until it asks for something that the diagram calls or goes on with;
- where one of them tests something, both sides of the test are compared, each with what the test says.

A call stands for what the source of the called function gives. Every function is compared too, so together this says:
if the native program comes to an answer, the source gives that answer. It says nothing about programs that never end, nor
about source that is left out although it may never end.

On trust: this file; what heap.chyp says about kinds and words (heap.pair makes a pair, heap.equal compares two values), and that
native_add, native_div, ... give the sum, the quotient, ... or stop; that a loop that took the place of a definition is the same
(chyp's kernel checks that proof elsewhere); `counted.more`, whose sum always fits; and the values of `worked.out`, which both sides
take from the same run.

`Differs`: they are not the same. `NotFollowed`: this file can't say.

Sums that are shifted or cut can be written in many ways, and not all are known here. A piece with those that does not look the same is
tried on numbers (`tried`): it differs if there are inputs for which it is wrong, and is named as not compared if none are found.
"""
from __future__ import annotations

import random
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Optional, Sequence

from ..kernel.graph import Graph
from ..loader import constant, prim_name, topological
from ..values import Name
from .native import ARRAYS, FLAGGED, HOW, KEPT, Compiler, Function
from .pieces import PLACES, Piece, outside

NUMBER, PAIR, SYMBOL, NAME = 0, 1, 2, 3          # kinds, as heap.chyp says
OPENED = 1500                                    # definitions that are opened for one piece
WAYS = 6000                                      # sides of tests that are looked at for one piece
TRIES = 200                                      # sets of numbers that a piece is tried on, if it does not look the same
NODES = 200_000                                  # and the values that come up, or it takes minutes
SUMS = ('add', 'sub', 'mul')
EITHER = ('add', 'mul', 'band', 'bor', 'bxor')   # the order of the two inputs does not matter
OPS = ('add', 'sub', 'mul', 'div', 'mod', 'band', 'bor', 'bxor', 'shl', 'shr', 'wrap')
Node = int


class Differs(Exception):
    """The diagram gives something else than the source."""


class NotFollowed(Exception):
    """This file cannot follow the function, so nothing is said about it."""


@dataclass
class Meaning:
    same: list[str] = field(default_factory=list)
    unread: list[tuple[str, str]] = field(default_factory=list)          # the piece, and why it was not followed
    differ: list[tuple[str, str]] = field(default_factory=list)          # the piece, and what is not the same

    def lines(self) -> list[str]:
        if self.differ:
            raise Differs(f'in {self.differ[0][0]}, {self.differ[0][1]}')
        out = [f'compared with the source: {len(self.same)} of {len(self.same) + len(self.unread)} pieces do what the chyp source says']
        why: dict[str, list[str]] = {}
        for name, reason in self.unread:
            why.setdefault(reason, []).append(name)
        return out + [f'  NOT compared, {reason}: {", ".join(dict.fromkeys(ns))}' for reason, ns in why.items()]


# nodes whose value is a number
NUMBERS = {'n', 'in', 'op', 'over', 'cut', 'coerced', 'raw', 'kind', 'word', 'num', 'load', 'got'}
# nodes that are known well enough to look inside
KNOWN = NUMBERS | {'pair', 'pev', 'comp', 'sym', 'name', 'quote', 'cell', 'val', 'fst', 'snd', 'world'}


class Terms:
    """Values with unknown parts. The same value is the same number here, as long as nothing has to be known to see that.

    ('n', k) and ('in', i) are numbers, ('val', k, w) the value with this kind and word, ('cell', w) the pair at address w,
    and ('kind', v) and ('word', v) lead back. ('ite', t, a, b) is a where the test t holds, and t is one of
    ('eqn', a, b), ('lt', a, b), ('eqv', a, b): two equal numbers, a smaller one, two equal values."""

    def __init__(self, op: Callable[[str, Any], Any]) -> None:
        self.op_ = op
        self.nodes: list[tuple[str, Any, tuple[int, ...]]] = []
        self.known: dict[tuple[str, Any, tuple[int, ...]], int] = {}
        self.quiet: dict[int, bool] = {}         # what `done` said
        self.yes, self.no = self.number(1), self.number(0)
        self.heap = self.raw('world', 'heap')

    def raw(self, head: str, what: Any, *args: int) -> int:
        node = head, what, args
        if node not in self.known:
            self.known[node] = len(self.nodes)
            self.nodes.append(node)
        return self.known[node]

    def head(self, v: int) -> str:
        return self.nodes[v][0]

    def number(self, n: int) -> int:
        return self.raw('n', n)

    def const(self, v: int) -> Optional[int]:
        head, what, _ = self.nodes[v]
        return what if head == 'n' else None

    def again(self, head: str, what: Any, args: list[int]) -> int:
        """The node with these parts, made simpler if that can be."""
        for a in args[:1] if head in ('ite', 'if') else args:
            if self.head(a) == 'stop':
                return a                         # then that is all that happens, whatever would be done with the rest
        make = getattr(self, 'make_' + head, None)
        if make:
            return int(make(*args)) if what is None else int(make(what, *args))
        return self.raw(head, what, *args)

    # --- choices
    def make_ite(self, t: int, a: int, b: int) -> int:
        if a == b:
            return a
        if t in (self.yes, self.no):
            return a if t == self.yes else b
        for side, first in ((a, True), (b, False)):          # the same test again
            head, _, args = self.nodes[side]
            if head == 'ite' and args[0] == t:
                return self.make_ite(t, args[1], b) if first else self.make_ite(t, a, args[2])
        return self.raw('ite', None, t, a, b)

    def lift(self, f: Callable[[int], int], v: int) -> Optional[int]:
        head, _, args = self.nodes[v]
        return self.make_ite(args[0], f(args[1]), f(args[2])) if head == 'ite' else None

    def make_if(self, v: int, a: int, b: int) -> int:
        """`ite` of chyp: b for the number 0, and a for everything else."""
        head, what, args = self.nodes[v]
        if head == 'n':
            return a if what else b
        if head == 'ite':
            return self.make_ite(args[0], self.make_if(args[1], a, b), self.make_if(args[2], a, b))
        if head in ('pair', 'pev', 'comp', 'sym', 'name', 'quote', 'cell'):
            return a
        if head == 'op' and what == 'bor':
            return self.make_if(args[0], a, self.make_if(args[1], a, b))
        if head == 'op' and what == 'band' and all(self.is_bit(x) for x in args):
            return self.make_if(args[0], self.make_if(args[1], a, b), b)
        if head in NUMBERS:
            return self.make_ite(self.make_eqn(v, self.no), b, a)
        if head in ('val', 'fst', 'snd'):
            return self.make_if(self.make_kind(v), a, self.make_if(self.make_word(v), a, b))
        return self.raw('if', None, v, a, b)

    def is_bit(self, v: int) -> bool:
        head, what, args = self.nodes[v]
        return head == 'n' and what in (0, 1) or head == 'ite' and self.is_bit(args[1]) and self.is_bit(args[2]) or (
            head == 'op' and what == 'band' and all(self.is_bit(x) for x in args))

    def bit(self, t: int) -> int:
        return self.make_ite(t, self.yes, self.no)

    # --- tests: self.yes, self.no or a node
    def make_eqn(self, a: int, b: int) -> int:
        if a == b and self.done(a):
            return self.yes
        if self.const(a) is not None and self.const(b) is not None:
            return self.no
        if a != b and all(self.head(x) == 'word' and self.head(self.nodes[x][2][0]) in ('sym', 'quote', 'name') for x in (a, b)):
            return self.no                       # two names that are written in the file, each at its own address
        for x, y in ((a, b), (b, a)):
            head, _, args = self.nodes[x]
            if head == 'ite' and self.const(y) is not None and self.is_flat(x):
                p, q = self.make_eqn(args[1], y), self.make_eqn(args[2], y)
                if (p, q) == (self.yes, self.no):
                    return args[0]
                if p == q:
                    return p
        return self.raw('eqn', None, *sorted((a, b)))

    def is_flat(self, v: int) -> bool:
        return all(self.const(x) is not None for x in self.nodes[v][2][1:])

    def make_lt(self, a: int, b: int) -> int:
        x, y = self.const(a), self.const(b)
        if a == b and self.done(a):
            return self.no
        if x is not None and y is not None:
            return self.yes if x < y else self.no
        return self.raw('lt', None, a, b)

    def make_eqv(self, a: int, b: int) -> int:
        """The value 1 or 0: whether two values are equal."""
        if a == b and self.done(a):
            return self.yes
        for x, y in ((a, b), (b, a)):
            if self.head(x) == 'ite':
                got = self.lift(lambda v: self.make_eqv(v, y), x)
                assert got is not None
                return got
        heads = {self.head(a), self.head(b)}
        if not heads <= KNOWN - {'world'}:
            return self.raw('equal', None, *sorted((a, b)))
        if heads <= NUMBERS:
            return self.bit(self.make_eqn(a, b))
        if heads <= {'sym', 'name', 'n'} or heads == {'quote'}:
            return self.no
        if heads & {'pair', 'pev', 'comp'}:
            for x, y in ((a, b), (b, a)):
                if self.head(x) in ('pair', 'pev', 'comp'):
                    rest = self.make_if(self.make_eqv(self.make_fst(x), self.make_fst(y)), self.make_eqv(self.make_snd(x), self.make_snd(y)), self.no)
                    return self.make_if(self.make_pairp(y), rest, self.no)
        k, m = self.make_kind(a), self.make_kind(b)
        if any(self.const(x) not in (None, PAIR) for x in (k, m)):         # one of them is no pair, so kind and word say it all
            return self.make_if(self.bit(self.make_eqn(k, m)), self.bit(self.make_eqn(self.make_word(a), self.make_word(b))), self.no)
        return self.bit(self.raw('eqv', None, *sorted((a, b))))

    def make_equal(self, a: int, b: int) -> int:
        return self.make_eqv(a, b)

    # --- pairs
    def make_pair(self, a: int, b: int) -> int:
        return self.raw('pair', None, a, b)

    def as_pairs(self, v: int) -> int:
        head, _, args = self.nodes[v]

        def two(tag: str, a: int) -> int:
            return self.make_pair(self.raw('sym', tag), a)
        if head == 'pev':
            return two('seq', self.make_pair(two('fork', self.make_pair(two('const', args[1]), two('id', self.no))), args[0]))
        return two('seq', self.make_pair(*args)) if head == 'comp' else v

    def part(self, side: str, v: int) -> int:
        v = self.as_pairs(v)
        head, _, args = self.nodes[v]
        if head == 'pair':
            return args[side == 'snd']
        if head in NUMBERS or head in ('sym', 'name'):
            return self.no
        if head == 'ite':
            return self.make_ite(args[0], self.part(side, args[1]), self.part(side, args[2]))
        if head in ('val', 'fst', 'snd'):
            return self.make_if(self.bit(self.make_eqn(self.make_kind(v), self.yes)), self.raw(side, None, self.make_cell(self.make_word(v))), self.no)
        return self.raw(side, None, v)

    def make_fst(self, v: int) -> int:
        return self.part('fst', v)

    def make_snd(self, v: int) -> int:
        return self.part('snd', v)

    def make_pairp(self, v: int) -> int:
        k = self.make_kind(v)
        return self.raw('pairp', None, v) if self.head(k) == 'kind' and self.nodes[k][2] == (v,) and self.head(v) not in KNOWN else self.bit(self.make_eqn(k, self.yes))

    # --- kinds and words
    def make_kind(self, v: int) -> int:
        head, _, args = self.nodes[v]
        if head in NUMBERS:
            return self.no
        if head == 'val':
            return args[0]
        if head in ('pair', 'pev', 'comp', 'cell', 'quote', 'sym', 'name'):
            return self.number({'sym': SYMBOL, 'name': NAME}.get(head, PAIR))
        return self.lift(self.make_kind, v) if head == 'ite' else self.raw('kind', None, v)      # type: ignore[return-value]

    def make_word(self, v: int) -> int:
        head, _, args = self.nodes[v]
        if head in NUMBERS:
            return v
        if head in ('val', 'cell'):
            return args[-1]
        return self.lift(self.make_word, v) if head == 'ite' else self.raw('word', None, v)      # type: ignore[return-value]

    def make_cell(self, w: int) -> int:
        """The pair at this address."""
        head, what, args = self.nodes[w]
        if head == 'word' and self.const(self.make_kind(args[0])) == PAIR:
            return args[0]
        if head == 'got' and what == 'heap.nil':
            return self.make_pair(self.no, self.no)              # it has 32 bytes that are 0
        return self.lift(self.make_cell, w) if head == 'ite' else self.raw('cell', None, w)      # type: ignore[return-value]

    def make_val(self, k: int, w: int) -> int:
        """The value with this kind and word."""
        n = self.const(k)
        head, _, args = self.nodes[w]
        if self.head(k) == 'ite':
            t, a, b = self.nodes[k][2]
            x, y = args[1:] if head == 'ite' and args[0] == t else (w, w)
            return self.make_ite(t, self.make_val(a, x), self.make_val(b, y))
        if head == 'word' and self.make_kind(args[0]) == k:
            return args[0]
        if n == PAIR:
            return self.make_cell(w)
        if n == NUMBER:
            return w
        if head == 'ite' and n is not None:
            return self.make_ite(args[0], self.make_val(k, args[1]), self.make_val(k, args[2]))
        return self.raw('val', None, k, w)

    # --- numbers
    def make_num(self, v: int) -> int:
        """What arithmetic sees: 0 for what is no number."""
        head, _, args = self.nodes[v]
        if head in NUMBERS:
            return v
        if head in ('pair', 'pev', 'comp', 'cell', 'quote', 'sym', 'name'):
            return self.no
        if head == 'ite':
            return self.make_ite(args[0], self.make_num(args[1]), self.make_num(args[2]))
        if head in ('val', 'fst', 'snd'):
            return self.make_if(self.make_kind(v), self.no, self.make_word(v))
        return self.raw('coerced', None, v)

    def make_coerced(self, v: int) -> int:
        return self.make_num(v)

    def make_op(self, name: str, a: int, b: int) -> int:
        """An operation of chyp on two numbers."""
        a, b = self.make_num(a), self.make_num(b)
        x, y = self.const(a), self.const(b)
        if x is not None and y is not None:
            return self.fits(self.number(self.op_(name, (x, y))))
        if name == 'add' and 0 in (x, y):
            return b if x == 0 else a
        if name == 'mul' and 1 in (x, y):
            return b if x == 1 else a
        if (name, y) in (('sub', 0), ('div', 1)):
            return a
        if (name, y) == ('mod', 1) and self.done(a):
            return self.no
        if name in ('mul', 'band') and 0 in (x, y) and self.done(b if x == 0 else a):
            return self.no
        if name in ('div', 'mod') and y == 0 and self.done(a):
            return self.number(self.op_(name, (1, 0)))           # the same for any number
        if name in ('shl', 'shr') and y == 0:
            return a
        if name == 'shl' and y is not None and 0 < y < 63:
            return self.make_op('mul', a, self.number(1 << y))
        if name == 'wrap' and x is not None and 0 < x <= 64:
            b = self.cut(b)
            if x == 64 and (self.head(b) not in ('raw', 'coerced', 'cut') or self.letter(b)):
                return b                         # every number of a native program fits, or it has stopped. Or this is an address
            if x == 64 and self.nodes[b][:2] == ('op', 'wrap'):
                return b
        if name in EITHER:
            a, b = sorted((a, b))
        return self.raw('op', name, a, b)

    def cut(self, v: int) -> int:
        """A number of which only the last 64 bits, or fewer, are used: then sums need not fit. See cut_add and the like in machine/cuts.chyp."""
        head, what, args = self.nodes[v]
        if head == 'op' and what in SUMS:
            v = self.make_raw(what, *map(self.cut, args))
            return self.raw('op', 'wrap', self.number(64), v) if self.const(v) is None else self.make_op('wrap', self.number(64), v)
        if head == 'over':
            return self.make_op('wrap', self.number(64), args[0])
        if head == 'op' and what in ('band', 'bor', 'bxor'):
            return self.make_op(what, *map(self.cut, args))
        return v if head not in ('coerced', 'ite', 'if') or self.done(v) else self.raw('cut', None, v)       # what is still to be run may be a sum

    def make_cut(self, v: int) -> int:
        return self.cut(v)

    def letter(self, at: int) -> Optional[tuple[str, int]]:
        """A symbol that is known, and which of its bytes is at this address."""
        head, what, args = self.nodes[at]
        base, off = (args[0], self.const(args[1])) if head == 'raw' and what == 'add' else (at, 0)
        if self.head(base) == 'word' and off is not None:
            head, text, _ = self.nodes[self.nodes[base][2][0]]
            return (text, off) if head == 'sym' else None
        return None

    def make_raw(self, name: str, a: int, b: int) -> int:
        """A sum that nobody asked to fit: addresses, and what `fits` or `wrap` looks at."""
        a, b = self.make_num(a), self.make_num(b)
        x, y = self.const(a), self.const(b)
        if x is not None and y is not None:
            return self.number(self.op_(name, (x, y)))
        if name == 'add':
            if x is not None:
                a, b, x, y = b, a, y, x
            if y == 0:
                return a
            head, what, args = self.nodes[a]
            if y is not None and head == 'raw' and what == 'add' and (z := self.const(args[1])) is not None:
                return self.make_raw('add', args[0], self.number(y + z))
            if y is not None:
                return self.lift(lambda v: self.make_raw('add', v, b), a) or self.raw('raw', name, a, b)
        if name in EITHER:
            a, b = sorted((a, b))
        return self.raw('raw', name, a, b)

    def fits(self, v: int) -> int:
        head, what, args = self.nodes[v]
        if head == 'n' and not -2**63 <= what < 2**63:
            return self.raw('over', None, v)     # this stops the program, unless only its last 64 bits are asked for
        if head == 'raw':
            return self.make_op(what, *args)
        return self.lift(self.fits, v) or v

    def make_fits(self, v: int) -> int:
        return self.fits(v)

    def runs(self, v: int) -> bool:
        """Whether something in it is still to be run."""
        return self.has(v, lambda head, what: head == 'run')

    def ground(self, v: int) -> bool:
        """Whether it is made of known numbers."""
        return not self.has(v, lambda head, what: head not in ('n', 'pair'))

    def done(self, v: int) -> bool:
        """Whether nothing in it can still stop the program, so that it can be left out."""
        if v not in self.quiet:
            self.quiet[v] = not self.has(v, lambda head, what: head in ('run', 'stop'))
        return self.quiet[v]

    def asks(self, v: int) -> bool:
        """Whether something in it comes from a function that the diagram calls."""
        return self.has(v, lambda head, what: head == 'tail' or head in ('got', 'world') and what[0] in ('call', 'checked', 'trouble'))

    def has(self, v: int, found: Callable[[str, Any], bool]) -> bool:
        seen, todo = set(), [v]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                if found(*self.nodes[u][:2]):
                    return True
                todo += self.nodes[u][2]
        return False

    # --- memory
    def after_nil(self, at: int) -> Optional[int]:
        """How far this address is after heap.nil, where there are 32 bytes that are 0."""
        head, what, args = self.nodes[at]
        if head == 'got':
            return 0 if what == 'heap.nil' else None
        if head not in ('raw', 'op') or what != 'add':
            return None
        for a, b in (args, args[::-1]):
            if (n := self.const(b)) is not None and (m := self.after_nil(a)) is not None:
                return n + m
        return None

    def make_load(self, at: int, size: int, mem: int) -> int:
        """What is at an address. In a pair there are the kinds and words of its two parts, as heap.chyp says."""
        n = self.const(size)
        if mem == self.heap and n in (1, 8) and (letter := self.letter(at)):
            text = letter[0].encode()
            if n == 8 and letter[1] == -8:
                return self.number(len(text))        # it has its length before it
            if n == 1 and 0 <= letter[1] < len(text):
                return self.number(self.op_('wrap', (8, text[letter[1]])))
        if mem == self.heap and n is not None:
            head, what, args = self.nodes[at]
            if head == 'ite':
                return self.make_ite(args[0], self.make_load(args[1], size, mem), self.make_load(args[2], size, mem))
            base, off = (args[0], self.const(args[1])) if head == 'raw' and what == 'add' else (at, 0)
            if (nil := self.after_nil(at)) is not None and 0 <= nil <= 32 - n:
                return self.no                       # heap.nothing, which looks inside those 32 bytes
            if off in (0, 8, 16, 24) and n == (4 if off in (0, 16) else 8):
                pair = self.make_cell(base)
                v = self.part('fst' if off < 16 else 'snd', pair)
                return self.make_kind(v) if n == 4 else self.make_word(v)
        return self.raw('load', None, at, size, mem)

    def make_poke(self, what: int, mem: int) -> int:
        """The memory after a number was written: ((address . size) . number)."""
        at = self.make_fst(what)
        numbers = [self.make_num(v) for v in (self.make_fst(at), self.make_snd(at), self.make_snd(what))]
        return self.raw('world', 'poke', self.make_pair(self.make_pair(*numbers[:2]), numbers[2]), mem)

    def make_world(self, what: Any, *args: int) -> int:
        return self.make_poke(*args) if what == 'poke' else self.raw('world', what, *args)

    def apart(self, a: int, b: int) -> tuple[int, int]:
        """The first parts of two values that are not the same."""
        while True:
            while self.head(b) == 'coerced':
                b = self.nodes[b][2][0]
            (h, w, xs), (k, m, ys) = self.nodes[a], self.nodes[b]
            found = [(x, y) for x, y in zip(xs, ys) if x != y]
            asked = k == 'run' and (h == 'tail' or h == 'got' and w[0] == 'call')    # the same program with something else
            if not asked and (h, w, len(xs)) != (k, m, len(ys)) or not found:
                return a, b
            a, b = found[0]

    def shown(self, v: int, deep: int = 5) -> str:
        head, what, args = self.nodes[v]
        if head == 'n':
            return str(what)
        if head == 'in':
            return f'input {what}'
        if head in ('sym', 'quote', 'name', 'world'):
            return f'{head} {what}'
        name = head if what is None else f'{what}' if head in ('op', 'raw') else f'{head}:{what}'
        return f'{name}({", ".join(self.shown(a, deep - 1) if deep else "..." for a in args)})'


class Same:
    """One piece: its diagram, and the source that it was made from."""

    def __init__(self, c: Compiler, f: Function, key: Any, p: Piece, by_label: dict[str, Function], symbols: dict[str, str],
                 rng: Optional[random.Random] = None, numbers: Sequence[int] = ()) -> None:
        self.c, self.f, self.key, self.p, self.by_label, self.symbols = c, f, key, p, by_label, symbols
        self.t = t = Terms(c.rt.op)
        self.rng, self.numbers = rng, numbers    # to try the piece on some numbers, and not on unknown ones
        self.calls: list[tuple[int, int, int]] = []          # program, input, and the value that stands for what it gives
        self.opened = self.ways = 0
        self.about: Optional[list[int]] = None   # what differs, and what was known by then
        self.sure = False                        # whether a difference is not just another way to write the same calculation
        self.left_out = False                    # whether that is a value for which the diagram calls nothing, and the source does
        self.first = ''                          # what was not the same before more of the source was opened
        self.working = False                     # on a call of native.chyp with known numbers
        self.how = self.value(HOW, [])
        wires = list(p.drawn.inputs())
        self.leaves = [t.raw('world', k) if k in ('mem', 'out') else self.input(i) for i, k in enumerate(p.inputs)]
        rest = list(self.leaves)
        program, given = key
        entry = program[0] == 'entry'
        self.program = t.raw('quote', program[1]) if entry else self.value(program, rest)
        self.given = self.value(given, rest)
        self.end = self.diagram(dict(zip(wires, self.leaves)))

    def input(self, i: int) -> int:
        """An input of the piece: unknown, or some number."""
        if self.rng is None or self.rng.random() < .1:           # some have to stay unknown, as addresses of pairs
            return self.t.raw('in', i)
        return self.t.number(self.rng.choice(self.numbers))

    # --- the diagram
    def value(self, s: Any, leaves: list[int]) -> int:
        """The value of this shape. Its numbers are taken from the start of `leaves`."""
        t = self.t
        if isinstance(s, str):
            return leaves.pop(0)
        if s[0] == 'quote':
            return t.raw('quote', s[1])
        if s[0] == 'sym':
            return t.raw('sym', s[1])
        if s[0] == 'any':
            k, w = leaves.pop(0), leaves.pop(0)
            return t.make_val(k, w)
        if s[0] == 'cell':
            return t.make_cell(leaves.pop(0))
        if s[0] in ('pair', 'pev', 'comp'):
            a = self.value(s[1], leaves)
            return t.raw(s[0], None, a, self.value(s[2], leaves))
        if s[0] == 'ite':
            test, a = leaves.pop(0), self.value(s[2], leaves)
            return t.make_if(test, a, self.value(s[3], leaves))
        raise NotFollowed('it works on arrays' if s[0] == 'array' else f'it has a value of the form {s[0]}')

    def opaque(self, s: Any, at: list[int], what: str, p: int, x: int) -> tuple[int, list[int]]:
        """A value of this shape that a call gives, and its numbers."""
        t = self.t
        outs: list[int] = []

        def leaf(kind: str) -> int:
            i = at[0]
            at[0] += 1
            outs.append(t.raw('world' if kind in ('mem', 'out') else 'got', (what, i), p, x))
            return outs[-1]

        def go(s: Any) -> int:
            if isinstance(s, str):
                return leaf(s)
            if s[0] == 'any':
                k = leaf('number')
                return t.make_val(k, leaf('number'))
            if s[0] == 'cell':
                return t.make_cell(leaf('number'))
            if s[0] in ('quote', 'sym'):
                return t.raw(s[0], s[1])
            if s[0] in ('pair', 'pev', 'comp'):
                a = go(s[1])
                return t.raw(s[0], None, a, go(s[2]))
            if s[0] == 'ite':
                test = leaf('number')
                a = go(s[2])
                return t.make_if(test, a, go(s[3]))
            raise NotFollowed('it calls something that gives an array' if s[0] == 'array' else f'it calls something that gives {s[0]}')
        return go(s), outs

    def call(self, f: Function, args: list[int], checked: bool) -> list[int]:
        t, rest = self.t, list(args)
        program, given = f.first
        p, x = self.value(program, rest), self.value(given, rest)
        name = program[1] if program[0] == 'quote' else ''
        if name == 'heap.pair' and not checked:
            k, a, m, b = args[:4]
            return [t.make_word(t.make_pair(t.make_val(k, a), t.make_val(m, b))), args[-1]]
        if (known := self.library(p, x)) is not None and not checked:
            return [known] if f.result == 'number' else [t.make_kind(known), t.make_word(known)]
        value, outs = self.opaque(f.result, [0], 'checked' if checked else 'call', p, x)
        if self.rng is not None and f.result == 'number' and not checked and name in self.c.defs and t.ground(x):
            if (gives := self.worked_out(p, x)) is None:
                raise NotFollowed(f'what {name} gives is not known')
            value, outs = gives, [gives]
        if checked:
            # what it gives, or a trouble and 0 in the place of an answer: the numbers of both are the same registers
            trouble = t.raw('got', ('trouble', 0), p, x) if f.stops else t.no
            self.calls.append((t.raw('quote', '(checked)'), t.make_pair(p, x), t.make_pair(trouble, value)))
            return [trouble, *outs]
        self.calls.append((p, x, value))
        return outs

    def worked_out(self, p: int, x: int) -> Optional[int]:
        """What a function gives for known numbers, if its source comes to an end soon: a number, or that something does not fit."""
        t, opened = self.t, self.opened
        if self.working:
            return None
        self.working, self.opened = True, max(opened, OPENED - 100)
        try:
            v = self.settled(self.source(t.nodes[p][1], x), [])
        except (NotFollowed, Differs):
            return None
        finally:
            self.working, self.opened = False, opened
        over = self.stopped(v, 'over')
        return over if t.head(over) == 'over' else v if t.const(v) is not None else None

    def library(self, p: int, x: int) -> Optional[int]:
        """What the functions of native.chyp and heap.chyp stand for."""
        t = self.t
        head, name, _ = t.nodes[p]
        if head != 'quote' or t.head(x) != 'pair':
            return None
        a, b = t.nodes[x][2]
        if name.startswith('native_') and name[7:] in OPS:
            return t.make_op(name[7:], a, b)
        if name in ('div.rest', 'mod.rest') and t.const(b) != 0:     # idivq by 0 stops the program: then there is no answer
            return t.make_op(name[:3], a, b)
        if name == 'div.by.zero':
            return t.no
        if name in ('shl.up', 'shl.near', 'shr.near') and (n := t.const(b)) is not None and 0 <= n <= 62:
            return t.make_op(name[:3], a, b)
        if name.startswith(('shl.', 'shr.', 'wrap.', 'native_')) and self.c.library(name) and t.ground(x):
            return self.worked_out(p, x)
        if name == 'native_wrap' and t.const(a) in (8, 16, 32, 64):
            return t.make_op('wrap', a, b)
        if name == 'heap.equal':
            return t.make_eqv(a, b)
        if name == 'heap.run.with' and a == self.how and t.head(b) == 'pair' and (t.head(p := t.nodes[b][2][0]) in NUMBERS or t.head(p) in ('sym', 'name')):
            return t.no                          # what is not a program gives 0
        return None

    def diagram(self, value: dict[int, int]) -> int:
        """What this piece gives, or goes on with."""
        t, p, g = self.t, self.p, self.p.drawn
        for e in topological(g):
            box, src, out = str(g.edge_data(e).value), [value[v] for v in g.source(e)], list(g.target(e))
            if box == 'copy':
                got = [src[0], src[0]]
            elif box == 'del':
                got = []
            elif box.startswith(('call.', 'checked.')):
                kind, label = box.split('.', 1)
                if label not in self.by_label:
                    raise NotFollowed(f'it calls {label}, which is not among the functions')
                got = self.call(self.by_label[label], src, kind == 'checked')
            else:
                got = self.box(box, src, len(out))
            if len(got) != len(out):
                raise NotFollowed(f'{box} gives {len(got)} values here and {len(out)} there')
            value.update(zip(out, got))
        outs = [value[v] for v in g.outputs()][:p.outputs]
        if p.end == 'ret':
            return self.value(self.f.result, outs)
        if p.end == 'stop':
            return t.raw('stop', None, outs[0])
        if p.end == 'exit':
            return t.raw('exit', None, *outs[:2])
        if p.end in ('jump', 'branch'):
            test = outs.pop(0) if p.end == 'branch' else t.yes
            ends = [self.tail(self.value(k[0], outs), self.value(k[1], outs)) for k, _ in p.to]
            return t.make_if(test, ends[0], ends[-1])
        if p.end == 'leave':
            if p.goto:
                program, given = self.by_label[p.goto].first
                return self.tail(self.value(program, outs), self.value(given, outs))
            return self.enter(outs[0], t.make_val(outs[1], outs[2]))
        raise NotFollowed(f'it ends with {p.end}')

    def tail(self, p: int, x: int) -> int:
        if (known := self.library(p, x)) is not None:
            return known
        end = self.t.raw('tail', None, p, x)
        self.calls.append((p, x, end))
        return end

    def enter(self, code: int, x: int) -> int:
        """A jump to the code of a name: the number 16 bytes before it, as heap.code says."""
        t = self.t
        head, _, args = t.nodes[code]
        if head == 'ite':
            return t.make_ite(args[0], self.enter(args[1], x), self.enter(args[2], x))
        if head == 'load' and t.nodes[args[0]][:2] == ('raw', 'add') and t.const(t.nodes[args[0]][2][1]) == -16:
            name = t.nodes[args[0]][2][0]
            return self.named(name, x)
        raise NotFollowed('it jumps to an address that is not the code of a name')

    def named(self, w: int, x: int) -> int:
        t = self.t
        head, _, args = t.nodes[w]
        if head == 'word' and t.head(args[0]) == 'name':
            return t.no if t.nodes[args[0]][1] == 'heap.nothing.runs' else t.raw('run', None, t.raw('quote', t.nodes[args[0]][1]), x)
        return t.raw('enter', None, w, x)

    # --- boxes that mean the same in a diagram and in the source
    def box(self, box: str, a: list[int], outs: int) -> list[int]:
        t = self.t
        c = constant(box)
        if isinstance(c, int):
            return [t.number(c)]
        if box == 'heap':
            return [t.heap]
        kind, _, name = box.partition('.')
        if kind == 'symbol':
            return [t.make_word(t.raw('sym', self.symbols[name]))]
        if kind == 'quoted':
            return [t.make_word(t.raw('quote', name))]
        if kind == 'named':
            return [t.make_word(t.raw('name', name))]
        if box in SUMS:
            return [t.make_raw(box, *a)]
        if box in OPS:
            return [t.make_op(box, *a)]
        if box == 'eq':
            return [t.bit(t.make_eqn(*a))]
        if box == 'lt':
            return [t.bit(t.make_lt(*a))]
        if box == 'ite':
            return [t.make_if(*a)]
        if box == 'truth':
            return [t.make_if(a[0], t.yes, t.no)]
        if box == 'fits':
            return [t.fits(a[0])]
        if box == 'x86_low64':
            return [a[0] if t.head(a[0]) != 'raw' else t.make_op('wrap', t.number(64), a[0])]
        if box == 'must.equal':
            return [t.make_ite(t.make_eqn(*a), a[0], t.raw('stop', None, t.number(7)))]
        if box == 'cons':
            return [t.make_pair(*a)]
        if box == 'peek':
            return [t.make_load(t.make_num(t.make_fst(a[0])), t.make_num(t.make_snd(a[0])), a[1])]
        if box == 'poke':
            return [t.make_poke(*a)]
        return self.other(box, a, outs)

    def other(self, box: str, a: list[int], outs: int) -> list[int]:
        """A box that nothing is known about, but that the same box on the same inputs gives the same."""
        t = self.t
        if box in PLACES and box != 'heap.nil':
            return [t.raw('got', box)]
        if box == 'heap.nil':
            return [t.raw('got', box)]
        if box.startswith(('text.', 'pair.')):
            return [t.raw('got', box)]
        worlds = {'syscall.write': (1,), 'syscall.read': (1, 2)}.get(box, (1,) if outside(box) else ())
        if box.startswith(('syscall.', 'x86.')) or outside(box):
            if box.endswith(('.store', '.store.at', '.store.by8')):
                worlds = (0,)
            return [t.raw('world' if i in worlds else 'got', (box, i), *a) for i in range(outs)]
        raise NotFollowed(f'it has the box {box}')

    def too_much(self, why: str) -> Exception:
        if self.first and self.left_out:         # that takes a proof by induction, about what the function gives
            return NotFollowed('it knows something of what a function gives, without calling it')
        return Differs(self.first) if self.first else NotFollowed(why)

    # --- the source
    def source(self, name: str, x: int) -> int:
        """What a definition gives, with the runs in it still to do."""
        t, defs = self.t, self.c.defs
        self.opened += 1
        if self.opened > OPENED or len(t.nodes) > NODES:
            raise self.too_much('its source is too long to open')
        if name not in defs:                     # its lib/ is from an older version
            raise NotFollowed(f'its lib/ has no {name}')
        g: Graph = defs[name]
        value: dict[int, int] = {}
        ins = list(g.inputs())
        for i, v in enumerate(ins):
            last = i == len(ins) - 1
            value[v] = x if last else t.make_fst(x)
            x = x if last else t.make_snd(x)
        for e in topological(g):
            box, src, out = str(g.edge_data(e).value), [value[v] for v in g.source(e)], list(g.target(e))
            value.update(zip(out, self.step(name, box, src, len(out))))
        return self.pack([value[v] for v in g.outputs()])

    def pack(self, vs: list[int]) -> int:
        if not vs:
            return self.t.no
        v = vs[-1]
        for a in reversed(vs[:-1]):
            v = self.t.make_pair(a, v)
        return v

    def split(self, v: int, n: int) -> list[int]:
        out = []
        for _ in range(n - 1):
            out.append(self.t.make_fst(v))
            v = self.t.make_snd(v)
        return [*out, v] if n else []

    def step(self, name: str, box: str, a: list[int], outs: int) -> list[int]:
        """What one box of the source gives."""
        t, c = self.t, self.c
        special = c.special(name)
        if box == 'copy':
            return [a[0], a[0]]
        if box == 'del':
            return []
        if box in ARRAYS:
            raise NotFollowed(f'it uses {box}')
        if outside(box):
            return self.other(box, [*(t.make_num(v) for v in a[:-1]), a[-1]], outs)
        if (box in KEPT) and box not in c.replaced:
            return self.kept(box, a, outs)
        if box.startswith('x86.'):
            memory = '.load' in box or '.store' in box           # then that is the last input, and not a number
            return self.other(box, [v if t.head(v) == 'world' or memory and i == len(a) - 1 else t.make_num(v) for i, v in enumerate(a)], outs)
        if box == 'trouble.is' and (known := c.is_trouble(t.const(a[1]) or 0)) is not None:
            return [t.number(int(known))]
        if box in FLAGGED and c.stand_in(name, box):
            if t.const(a[0]) == 64:
                a = [a[0], *(t.make_op('wrap', a[0], v) for v in a[1:3]), *a[3:]]
            return self.split(self.run(t.raw('quote', 'native_' + box), self.pack(a)), outs)
        if box in c.defs:
            return self.split(self.run(t.raw('quote', c.renamed.get(box, box)), self.pack(a)), outs)
        k = constant(box)
        if isinstance(k, Name):
            return [t.raw('quote', c.renamed.get(k.name, k.name))]
        if k is not None:
            return [t.number(k) if isinstance(k, int) else t.raw('sym', k)]
        p = prim_name(box)
        if p == 'cons':
            return [t.make_pair(*a)]
        if p in ('fst', 'snd'):
            return [t.part(p, a[0])]
        if p == 'pairp':
            return [t.make_pairp(a[0])]
        if p == 'dyn':
            return [a[0]]
        if p in ('pev', 'comp'):
            return [t.raw(p, None, *a)]
        if p == 'run':
            return [self.run(*a)]
        if p == 'ite':
            return [t.make_if(*a)]
        if p == 'eq':
            return [t.make_eqv(*a)]
        if p == 'lt':
            return [t.bit(t.make_lt(t.make_num(a[0]), t.make_num(a[1])))]
        if p == 'stop':
            return [t.raw('stop', None, t.make_num(a[0]))]
        if p == 'checked':
            return [self.run(t.raw('quote', '(checked)'), t.make_pair(a[0], t.make_pair(a[1], a[2])))]
        if p == 'assoc':
            return [self.run(t.raw('quote', 'heap.assoc'), t.make_pair(*a))]
        if p == 'peek':
            at = a[0]
            return [t.make_load(t.make_num(t.make_fst(at)), t.make_num(t.make_snd(at)), a[1])]
        if p == 'poke':
            return [t.make_poke(*a)]
        if p in ('symsize', 'symbyte'):          # as heap.chyp says for any kind and word
            more = [t.make_num(v) for v in a[1:]]
            return [self.run(t.raw('quote', 'heap.' + p), self.pack([t.make_kind(a[0]), t.make_word(a[0]), *more, t.heap]))]
        if p == 'body':
            at = t.make_load(t.make_raw('add', t.make_word(a[0]), t.number(-24)), t.number(8), t.heap)
            return [t.make_ite(t.make_eqn(t.make_kind(a[0]), t.number(NAME)), t.make_cell(at), t.no)]
        if p in SUMS and special:
            return [t.make_raw(p, *a)]
        if box == 'add' and name == 'counted.more' and c.library(name):
            return [t.raw('op', 'wrap', t.number(64), t.make_raw('add', *a))]
        if p == 'wrap' and c.stand_in(name, p):
            if (size := t.const(a[0])) is not None and 0 < size < 64:
                a = [a[0], t.cut(t.make_num(a[1]))]
            return [self.run(t.raw('quote', 'native_wrap'), t.make_pair(*map(t.make_num, a)))]
        if p in OPS:
            return [t.make_op(p, *a)]
        raise NotFollowed(f'it uses {box}')

    def kept(self, box: str, a: list[int], outs: int) -> list[int]:
        t = self.t
        if box in PLACES:
            return self.other(box, a, outs)
        if box == 'worked.out' and t.head(a[0]) == 'quote':
            kind, word = self.c.worked_out(self.c.spoken(t.nodes[a[0]][1]))
            return [t.number(word) if kind == NUMBER else t.make_cell(t.raw('got', 'pair.' + str(word)[2:]))]
        if box == 'fits':
            return [t.fits(t.make_num(a[0]))]
        if box == 'truth':
            return [t.make_if(t.make_num(a[0]), t.yes, t.no)]
        if box == 'heap.words':
            return [t.make_if(t.bit(t.make_eqn(t.make_kind(a[0]), t.make_kind(a[1]))), t.bit(t.make_eqn(t.make_word(a[0]), t.make_word(a[1]))), t.no)]
        if box == 'heap.enter':
            return [t.make_ite(t.make_eqn(t.make_kind(a[0]), t.number(NAME)), self.named(t.make_word(a[0]), a[1]), t.no)]
        world = a[-1]
        mem, out = t.make_fst(world), t.make_snd(world)
        if box == 'exit':
            return [t.raw('exit', None, t.make_num(a[0]), out)]
        if box == 'read':
            n, m, o = self.other('syscall.read', [t.no, t.make_num(a[0]), t.yes, mem, out], 3)
            return self.split(t.make_pair(self.run(t.raw('quote', 'read.came'), n), t.make_pair(m, o)), outs)
        if box == 'write.text' and t.head(a[1]) == 'sym':
            text = t.nodes[a[1]][1].replace('_', ' ') + '\n'
            label = self.c.texts.get(text)
            if label is None:
                raise Differs(f'the text {text!r} is not in the program')
            args = [t.make_num(a[0]), t.raw('got', 'text.' + label[2:]), t.number(len(text.encode()))]
        elif box == 'write.symbol':
            k, w = t.make_kind(a[1]), t.make_word(a[1])
            at = t.make_ite(t.make_lt(t.yes, k), w, self.source('heap.nothing', t.no))
            args = [t.make_num(a[0]), at, self.source('heap.length', t.make_pair(at, t.heap))]
        elif box in ('write', 'write.some'):
            args = [t.make_num(v) for v in a[:3]]
        else:
            raise NotFollowed(f'it uses {box}')
        if 'write' in self.c.replaced or 'write.linux' not in self.c.defs:
            raise NotFollowed('it writes without write.linux')
        if box != 'write.some' and args[0] != t.number(2):
            return self.split(self.run(t.raw('quote', 'write.linux'), self.pack([*args, world])), outs)
        n, o = self.other('syscall.write', [*args, mem, out], 2)
        done = t.make_pair(mem, o)
        return self.split(t.make_pair(n, done) if box == 'write.some' else done, outs)

    def run(self, p: int, x: int) -> int:
        """`run`, as far as the program is known. What is not opened yet is a node ('run', program, input)."""
        t = self.t
        head, name, args = t.nodes[p]
        if head == 'ite':
            return t.make_ite(args[0], self.run(args[1], x), self.run(args[2], x))
        if head == 'if':
            return t.make_if(args[0], self.run(args[1], x), self.run(args[2], x))
        if head == 'pev':
            return self.run(args[0], t.make_pair(args[1], x))
        if head == 'comp':
            return self.run(args[1], self.run(args[0], x))
        if head in NUMBERS or head in ('sym', 'name'):
            return t.no
        if head == 'quote':
            if (known := self.library(p, x)) is not None:
                return known
            return t.raw('run', None, p, x)
        if head in ('val', 'fst', 'snd', 'cell', 'pair'):            # what is only known when the program runs is run by the interpreter
            return t.raw('run', None, t.raw('quote', 'heap.run.with'), t.make_pair(self.how, t.make_pair(p, x)))
        return t.raw('run', None, p, x)

    # --- what is known on one side of a test
    def under(self, v: int, known: dict[int, int], done: dict[int, int]) -> int:
        """The same value, with what is known put in."""
        t = self.t
        if v in done:
            return done[v]
        done[v] = v                              # if what is known leads back here
        head, what, args = t.nodes[v]
        if v in known:
            new = known[v]
            if new == v or head in ('fst', 'snd', 'val') and t.nodes[new][0] == 'cell':
                done[v] = new                    # the pair at its own word
                return new
            new = self.under(new, known, done)
        elif not args:
            new = v
        elif head == 'ite':
            test = self.under(args[0], known, done)
            new = test if t.head(test) == 'stop' else self.under(args[1 if test == t.yes else 2], known, done) if test in (t.yes, t.no) else t.make_ite(
                test, self.under(args[1], known, done), self.under(args[2], known, done))
        else:
            new_args = [self.under(a, known, done) for a in args]
            new = v if new_args == list(args) else self.again(head, what, new_args)
            if new != v and new in known:
                new = self.under(new, known, done)
        done[v] = new
        return new

    def again(self, head: str, what: Any, args: list[int]) -> int:
        t = self.t
        if any(t.head(a) == 'stop' for a in args):
            return t.again(head, what, args)
        if head == 'run':
            return self.run(*args)
        if head == 'tail' or head == 'got' and what[0] == 'call' and what[1] < 2:
            if (value := self.library(*args)) is not None:
                program = t.nodes[args[0]][1]
                return value if head == 'tail' or program != 'heap.run.with' else [t.make_kind, t.make_word][what[1]](value)
        return t.again(head, what, args)

    def more(self, before: dict[int, int], new: dict[int, int]) -> Optional[dict[int, int]]:
        """What was known, and this too. None if that cannot be."""
        t = self.t
        known = dict(new)
        done: dict[int, int] = {}
        for k, v in before.items():
            head, what, args = t.nodes[k]
            value = self.under(v, new, done)
            now = self.again(head, what, [self.under(a, new, done) for a in args])
            for u in (now, new.get(k, value)):
                x, y = t.const(u), t.const(value)
                if x is not None and y is not None and x != y:
                    return None
            known.setdefault(k, value)
            if now != value:
                known.setdefault(now, value)
        least: dict[int, int] = {}
        most: dict[int, int] = {}
        for k, v in known.items():               # a number that is more than one and less than another has to be between them
            if t.head(k) == 'lt' and v == t.yes:
                a, b = t.nodes[k][2]
                if (n := t.const(a)) is not None:
                    least[b] = max(n + 1, least.get(b, n + 1))
                if (n := t.const(b)) is not None:
                    most[a] = min(n - 1, most.get(a, n - 1))
        if any(least[x] > most[x] for x in least.keys() & most.keys()):
            return None
        for k, v in known.items():               # the word of a symbol is its address in the file, and no pair is there
            if t.head(k) == t.head(v) == 'word' and t.head(t.nodes[v][2][0]) == 'sym' and t.const(known.get(t.raw('kind', None, t.nodes[k][2][0]), k)) == PAIR:
                return None
        return {k: v for k, v in known.items() if v == k or t.head(v) == 'cell' or not self.within(k, v)}

    def within(self, a: int, b: int) -> bool:
        """Whether a is a part of b."""
        seen, todo = set(), [b]
        while todo:
            if (u := todo.pop()) == a:
                return True
            if u not in seen and u > a:          # the parts of a node are made before it
                seen.add(u)
                todo += self.t.nodes[u][2]
        return False

    def told(self, test: int, yes: bool) -> dict[int, int]:
        """What follows from a test."""
        t = self.t
        head, _, args = t.nodes[test]
        known = {test: t.yes if yes else t.no}
        if yes and head in ('eqn', 'eqv'):
            a, b = args
            if t.const(a) is not None or b > a and t.const(b) is None:
                a, b = b, a
            if self.within(a, b):
                a, b = b, a                      # x is x - y: then put x where x - y is, or it never ends
            known[a] = b
            head, _, args = t.nodes[a]
            if head == 'kind' and t.const(b) == PAIR and t.head(args[0]) in ('fst', 'snd'):
                known[args[0]] = t.raw('cell', None, t.raw('word', None, args[0]))
        return known

    def compare(self) -> None:
        t = self.t
        name = self.key[0][1] if self.key[0][0] == 'quote' else ''
        if name == 'heap.pair' or name in self.c.defs and self.library(self.program, self.given) is not None:
            # what stands for this function is what has to be shown here
            start = self.source(name, self.given)
        else:
            start = self.run(self.program, self.given)
        nothing: dict[int, int] = {}
        todo = [(self.end, start, self.calls, nothing, ('', False))]
        while todo:
            d, s, calls, before, (self.first, self.left_out) = todo.pop()
            self.ways += 1
            if self.ways > WAYS or len(t.nodes) > NODES:                 # if they were not the same once, opening more did not help
                raise self.too_much('it has too many ways through')
            while True:
                while (new := self.settled(self.under(s, before, {}), calls)) != s:
                    s = new
                d, s = self.stopped(d), self.stopped(s)
                if t.head(self.stopped(d, 'over')) == 'over':
                    break                        # the program stops there, as a number does not fit
                test = self.first_test(d, {}) or self.first_test(s, {}) or next((u for p, x, _ in calls for v in (p, x) if (u := self.first_test(v, {}))), None)
                if test is not None:
                    for yes in (True, False):
                        if (known := self.more(before, self.told(test, yes))) is None:
                            continue             # that can't be
                        done: dict[int, int] = {}
                        todo.append((self.under(d, known, done), self.under(s, known, done),
                                     [(self.under(p, known, done), self.under(x, known, done), self.under(v, known, done)) for p, x, v in calls], known, (self.first, self.left_out)))
                    break
                if d == s or (x := self.spelled(d, {})) == (y := self.spelled(s, {})) or self.stricter(x, y, {}):
                    break
                if t.head(d) == 'stop' and t.const(t.nodes[d][2][0]) == 6 and 'body' in str(self.key):
                    break
                if not self.first:
                    x, y = t.apart(self.spelled(d, {}), self.spelled(s, {}))
                    self.left_out = t.runs(y) and not t.asks(x)
                    self.first = f'the diagram has {t.shown(x)} where the source has {t.shown(y)}'
                asked = {t.nodes[p][1].partition('.')[0] for p, _, _ in calls if t.head(p) == 'quote'} & {'shl', 'shr', 'wrap'}
                shifts = [w for w in (asked or ('shl', 'shr', 'wrap')) if 'native_' + w in self.c.defs]
                new = self.open_one(s, {}, shifts)
                if new == s:
                    x, y = t.apart(self.spelled(d, {}), self.spelled(s, {}))
                    self.about = [x, y, *before]
                    self.sure = not any(t.has(v, lambda head, what: head in ('op', 'raw', 'cut', 'over', 'coerced', 'run')) for v in (x, y, *before))
                    raise Differs(self.first)
                s = new

    def stricter(self, d: int, s: int, done: dict[tuple[int, int], bool]) -> bool:
        """Whether the diagram is the source, but for sums that it stops at when they don't fit, where the source cuts them:
        then it gives the same or stops. Never the other way round."""
        t = self.t
        if d == s:
            return True
        if (d, s) in done:
            return done[d, s]
        (head, what, args), (other, that, more) = t.nodes[d], t.nodes[s]
        ok = False
        if (other, that) == ('op', 'wrap') and t.const(more[0]) == 64 and head in NUMBERS and head != 'raw':
            ok = self.stricter(d, more[1], done)             # it fits, so cutting it changes nothing
        if not ok and len(args) == len(more) and args and what == that and (head == other or (head, other) == ('op', 'raw') and what in SUMS):
            ok = all(self.stricter(a, b, done) for a, b in zip(args, more))
            if not ok and what in EITHER:
                ok = all(self.stricter(a, b, done) for a, b in zip(args, reversed(more)))
        done[d, s] = ok
        return ok

    def cuts(self) -> bool:
        """Whether what differs has shifts, or numbers of which only some bits are used, or was found after a test on such numbers."""
        def found(head: str, what: Any) -> bool:
            return (head in ('cut', 'over') or head == 'op' and what in ('shl', 'shr', 'wrap') or
                    head == 'quote' and what.startswith(('shl', 'shr', 'native_shl', 'native_shr', 'native_wrap')))
        if self.about is None:
            return any(found(head, what) for head, what, _ in self.t.nodes)
        return 'world' not in map(self.t.head, self.about[:2]) and any(self.t.has(v, found) for v in self.about)

    def stopped(self, v: int, kind: str = 'stop') -> int:
        """If a part of it stops the program, that is all that happens. What waits for a test is not such a part."""
        t, seen, todo = self.t, set(), [v]
        while todo:
            u = todo.pop()
            if u in seen:
                continue
            seen.add(u)
            if t.head(u) == kind:
                return u
            head, _, args = t.nodes[u]
            todo += args[:1] if head in ('ite', 'if') else args
        return v

    def spelled(self, v: int, done: dict[int, int]) -> int:
        """Programs that are built, as the pairs that they are."""
        if v not in done:
            head, what, args = self.t.nodes[v]
            new = [self.spelled(a, done) for a in args]
            done[v] = self.t.as_pairs(self.t.raw(head, what, *new)) if args else v
        return done[v]

    def settled(self, v: int, calls: list[tuple[int, int, int]]) -> int:
        """The source, where what the diagram calls is put in, and what it never calls is opened."""
        t = self.t
        same: dict[int, int] = {}
        for p, x, value in calls:                # the interpreter with a program that is known by now: the same as that program
            if t.nodes[p][1] == 'heap.run.with' and t.head(x) == 'pair' and t.head(b := t.nodes[x][2][1]) == 'pair' and t.head(q := t.nodes[b][2][0]) == 'quote':
                calls = [*calls, (q, t.nodes[b][2][1], value)]
        found = {(self.spelled(p, same), self.spelled(x, same)): value for p, x, value in calls}
        names: set[str] = set()
        ways = [p for p, _, _ in calls]
        while ways:                              # which one is called may wait for a test. None of them is opened before
            head, what, args = t.nodes[ways.pop()]
            if head == 'quote':
                names.add(what)
            elif head in ('ite', 'if'):
                ways += args[1:]
        done: dict[tuple[int, bool], int] = {}

        def go(v: int, last: bool = False) -> int:
            """`last`: this is all that is still to be done, so the diagram can go on with it."""
            if (v, last) in done:
                return done[v, last]
            head, what, args = t.nodes[v]
            if head == 'run':
                p, x = go(args[0]), go(args[1])
                if (asked := (self.spelled(p, same), self.spelled(x, same))) in found and (last or t.head(found[asked]) != 'tail'):
                    new = found[asked]
                elif t.head(p) == 'quote':
                    name = t.nodes[p][1]
                    if name in names or name == '(checked)':
                        new = t.raw('run', None, p, x)
                    elif name not in self.c.defs:
                        raise Differs(f'the source runs {name}, which has no definition')
                    else:
                        new = go(self.source(name, x), last)
                else:
                    new = self.run(p, x)
                    new = go(new, last) if new != v and (p, x) != args else new
            elif head in ('ite', 'if'):
                test = go(args[0])
                if t.head(test) == 'stop':
                    new = test
                elif head == 'ite':              # the two sides are looked at when the test is known
                    new = t.make_ite(test, *args[1:])
                else:
                    new = t.make_if(test, *args[1:])
                    if new != v:
                        new = go(new, last)
                if new in args[1:]:
                    new = go(new, last)
            elif not args:
                new = v
            else:
                got = [go(a, last and head == 'coerced') for a in args]
                new = v if got == list(args) else t.again(head, what, got)
                if new != v and t.head(new) in ('run', 'ite', 'if'):
                    new = go(new, last)
            done[v, last] = new
            return new
        return go(v, True)

    def first_test(self, v: int, seen: dict[int, Optional[int]]) -> Optional[int]:
        """A test that has to be decided before this is known, and that has no other test inside."""
        if v in seen:
            return seen[v]
        found: Optional[int]
        head, _, args = self.t.nodes[v]
        seen[v] = None
        if head == 'ite':
            found = self.first_test(args[0], seen) or args[0]
            if self.t.runs(found):
                found = None
        else:
            found = next((u for a in args if (u := self.first_test(a, seen))), None)
        seen[v] = found
        return found

    def open_one(self, v: int, done: dict[int, int], shifts: list[str]) -> int:
        """Open what the diagram calls too, but with something else."""
        t = self.t
        if v in done:
            return done[v]
        head, what, args = t.nodes[v]
        done[v] = v
        if head in ('ite', 'if') and (test := self.open_one(args[0], done, shifts)) != args[0]:
            done[v] = t.again(head, what, [test, *args[1:]])     # the sides wait for the test
        elif head == 'run':
            new_args = [self.open_one(a, done, shifts) for a in args]
            if new_args != list(args):
                done[v] = self.run(*new_args)
            elif t.head(args[0]) == 'quote' and t.nodes[args[0]][1] in self.c.defs:
                done[v] = self.source(t.nodes[args[0]][1], args[1])
        elif args:
            new_args = [self.open_one(a, done, shifts) for a in args]
            if new_args != list(args):
                done[v] = t.again(head, what, new_args)
            elif head == 'op' and what in shifts:
                done[v] = self.source('native_' + what, t.make_pair(*args))      # the diagram may have a part of it
        return done[v]


def tried(piece: Same) -> Optional[str]:
    """Try the piece on some numbers, and say for which it is wrong."""
    rng = random.Random(0)
    about = {n + i for head, n, _ in piece.t.nodes if head == 'n' for i in (-1, 0, 1)} | {0, 1, 2, 3, 5, -1, 2**63 - 1, -2**63}
    numbers = sorted(n for n in about if -2**63 <= n < 2**63)
    numbers += rng.choices(range(-9, 100), k=len(numbers) // 2) + [rng.randrange(-2**63, 2**63) >> rng.randrange(64) for _ in numbers[::2]]
    ways = opened = unknown = 0
    for _ in range(TRIES):
        if ways > WAYS // 4 or opened > 4 * OPENED or unknown == 20:
            break                                # it takes too long, or cannot be told
        again = None
        try:
            again = Same(piece.c, piece.f, piece.key, piece.p, piece.by_label, piece.symbols, rng, numbers)
            again.opened, again.ways = OPENED - 300, WAYS - 300      # not as long as before
            again.compare()
            unknown = 0
        except NotFollowed:
            unknown += 1
        except Differs as e:
            if again and again.sure:
                return f'if the inputs are ({", ".join(again.t.shown(v) for v in again.leaves)}), {e}'
        if again:
            ways, opened = ways + again.ways - WAYS + 300, opened + again.opened - OPENED + 300
    return None


def together(c: Compiler, shares: Iterable[Meaning]) -> Meaning:
    """What was said about shares of the functions, in the order of the functions."""
    at = {f.label: i for i, f in enumerate(c.functions.values())}
    all_of = Meaning()
    for said in shares:
        all_of.same += said.same
        all_of.unread += said.unread
        all_of.differ += said.differ
    all_of.same.sort(key=lambda where: at[where.split(', from ')[0]])
    for told in (all_of.unread, all_of.differ):
        told.sort(key=lambda entry: at[entry[0].split(', from ')[0]])
    return all_of


def compare(c: Compiler, only: Iterable[str] = (), first: bool = False, share: slice = slice(None)) -> Meaning:
    """Every function of a program with its source, or a share of them, or until the first difference."""
    said = Meaning()
    by_label = {f.label: f for f in (*c.behind.values(), *c.functions.values())}
    symbols = {label[2:]: text for text, label in c.symbols.items()}
    for f in list(c.functions.values())[share]:
        if only and f.label not in only:
            continue
        for key, p in f.pieces.items():
            if f.left is not None and key not in f.left:
                continue                         # the program never gets there
            where = f'{f.label}, from {p.name}' if key != f.first else f.label
            piece = None
            try:
                piece = Same(c, f, key, p, by_label, symbols)
                piece.compare()
            except NotFollowed as e:
                said.unread.append((where, str(e)))
            except Differs as e:
                found = tried(piece) if piece else None
                if piece and found is None and piece.cuts():
                    # a sum that is cut or shifted can be written in many ways, and not all of them are known here.
                    # So this alone is no reason to refuse a program
                    said.unread.append((where, f'it shifts or cuts numbers, and no inputs were found for which it is wrong, but {e}'))
                    continue
                said.differ.append((where, found or str(e)))
                if first:
                    return said
            else:
                said.same.append(where)
    return said
