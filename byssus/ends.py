"""Which programs are known to end.

A program that calls itself is known to end when every call to itself gets a smaller input: a
part of a pair, a number above 0 made smaller, or a count that goes up to a fixed number. Several
inputs may take turns, as in Ackermann's function. This follows the inputs through the program
without running it. Whatever is not recognized counts as "not known to end", so the answer can be
too careful. It is not careful about programs that arrive as inputs: a program that runs one of its
inputs is taken to end if that input does. Only giving a program to itself is noticed.
"""
from __future__ import annotations

import sys
from typing import Any, Iterator, Optional

from .folds import known
from .kernel.graph import Graph
from .loader import Translator, components, erased, prim_name
from .values import Name
from .walk import Domain, drive

STEPS = 100000       # give up on one recursion after this much
Path = tuple[int, ...]
Fact = tuple[Any, ...]
Facts = frozenset[Fact]


class GiveUp(Exception):
    pass


def names(c: Any) -> Iterator[str]:
    """Every definition that some code mentions, called or quoted. A part that is used in several places is read once."""
    todo, seen = [c], set()
    while todo:
        x = todo.pop()
        if isinstance(x, Name):
            yield x.name
        elif type(x) is tuple and id(x) not in seen:
            seen.add(id(x))
            todo += x


class Walk(Domain):
    """Follows one program, whose input is ('in', ()), up to its calls to itself.

    Values: ('in', path), ('k', constant), ('p', a, b), ('op', name, a, b) and ('?', n), which
    is unknown, but the same as itself."""

    def __init__(self, codes: dict[str, Any], ring: set[str], head: str) -> None:
        self.codes, self.ring, self.head = codes, ring, head
        self.calls: list[tuple[Any, Facts]] = []
        self.steps = 0
        self.itself = False       # a program was given to itself

    def unknown(self) -> Any:
        self.steps += 1
        return ('?', self.steps)

    def part(self, v: Any, i: int) -> Any:
        if v[0] == 'p':
            return v[1 + i]
        if v[0] == 'in':
            return ('in', v[1] + (i,))
        if v[0] == 'k':
            return ('k', v[1][i] if type(v[1]) is tuple else 0)
        return ('op', 'snd' if i else 'fst', v, ('k', 0))

    def quoted(self, v: Any) -> Optional[str]:
        if v[0] == 'k' and type(v[1]) is tuple and len(v[1]) == 2 and isinstance(v[1][1], Name):
            return str(v[1][1].name)
        return None

    # --- the programs, as walk.py follows them. What is handed down: the facts, and the definitions that this is inside of
    def go(self, c: Any, v: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        return drive(self, c, v, (facts, stack))

    counts = True

    def step(self) -> None:
        self.steps += 1
        if self.steps > STEPS:
            raise GiveUp()

    def const(self, k: Any) -> Any:
        return ('k', k)

    def pair(self, a: Any, b: Any) -> Any:
        return ('p', a, b)

    def truth(self, t: Any) -> bool | None:
        return t[1] != 0 if t[0] == 'k' else None

    def choose(self, t: Any, sides: Any, v: Any, ctx: Any) -> Any:
        facts, stack = ctx
        return self.either(self.go(sides[0], v, facts | learn(t), stack), self.go(sides[1], v, facts, stack))

    def either(self, yes: Any, no: Any) -> Any:
        return yes if yes == no else self.unknown()

    def box(self, name: Any, v: Any, ctx: Any) -> Any:
        return self.op(name, v, *ctx)

    def enter(self, tag: str, name: Any, v: Any, ctx: Any) -> Any:
        return self.call(name.name, v, *ctx)

    def other(self, c: Any, v: Any, ctx: Any) -> Any:
        if c[0] == 'recursion' and not any(n in self.ring for n in names(v)):      # one of lib/pure/, see folds.py
            return self.unknown()
        raise GiveUp()

    def call(self, name: str, v: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        if name == self.head and self.ring:
            self.calls.append((v, facts))
            return self.unknown()
        if name not in self.codes:
            return self.unknown()
        if name in stack:
            if name in self.ring:
                raise GiveUp()        # a second recursion inside this one
            return self.unknown()     # another recursion, judged by itself
        return self.go(self.codes[name], v, facts, (*stack, name))

    def op(self, name: str, v: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        if name in ('fst', 'snd'):
            return self.part(v, name == 'snd')
        if name == 'dyn':
            return v
        a, b = self.part(v, 0), self.part(v, 1)
        if name == 'pairp':
            return ('k', 1) if v[0] == 'p' else ('op', name, v, ('k', 0))
        if name in ('run', 'pev') and a[0] != 'k' and contains(b, a):
            self.itself = True
        if name == 'run' and (f := self.quoted(a)) is not None:
            return self.call(f, b, facts, stack)
        if self.ring and any(n in self.ring for n in names(v)):
            raise GiveUp()            # the program itself is handed on as a value
        if name == 'ite':
            return self.either(self.part(b, 0), self.part(b, 1))
        return ('op', name, a, b)


def contains(v: Any, x: Any) -> bool:
    """Is x in v? An input holds all its parts."""
    return bool(v == x or v[0] == 'p' and (contains(v[1], x) or contains(v[2], x))
                or v[0] == x[0] == 'in' and x[1][:len(v[1])] == v[1])


def number(v: Any) -> Optional[int]:
    return (v[1] if type(v[1]) is int else 0) if v[0] == 'k' else None


def learn(t: Any) -> Facts:
    """What is known where the test t is not 0: ('some', path), that the input there is not 0,
    ('above0', path), and ('less', a, b)."""
    facts: set[Fact] = set()

    def some(v: Any) -> None:
        if v[0] == 'in':
            facts.update(('some', v[1][:i]) for i in range(len(v[1]) + 1))
    if t[0] == 'in':
        some(t)
    elif t[0] == 'op':
        _, name, a, b = t
        if name == 'pairp':
            some(a)
        elif name == 'lt':
            facts.add(('less', a, b))
            some(a if number(b) is not None and (number(b) or 0) <= 0 else b if (number(a) or 0) >= 0 and number(a) is not None else t)
            if b[0] == 'in' and (n := number(a)) is not None and n >= 0:
                facts.add(('above0', b[1]))
        elif name == 'eq':
            for x, y in ((a, b), (b, a)):
                if x[0] == 'k' and x[1] != 0:
                    some(y)
        elif name in ('band', 'mul'):
            facts |= learn(a) | learn(b)
    return frozenset(facts)


# ------------------------------------------------------------ does the input get smaller?

def at(walk: Walk, v: Any, path: Path) -> Any:
    for i in path:
        v = walk.part(v, i)
    return v


def plus(v: Any, base: Any) -> Optional[int]:
    """c, if v is base + c."""
    c = 0
    while v != base:
        if v[0] != 'op' or v[1] not in ('add', 'sub'):
            return None
        _, name, a, b = v
        if name == 'add' and number(a) is not None:
            a, b = b, a
        n = number(b)
        if n is None:
            return None
        c, v = c + (n if name == 'add' else -n), a
    return c


def compare(walk: Walk, kind: str, p: Path, q: Any, arg: Any, facts: Facts) -> str:
    """'smaller', 'same' or '' (neither is known) for one way to measure the input."""
    old, new = ('in', p), at(walk, arg, p)
    if kind == 'up':          # the number at p goes up, and stays below q
        limit = q if q[0] == 'k' else at(walk, arg, q[1])
        if limit != q:
            return ''
        c = plus(new, old)
        return 'same' if c == 0 else 'smaller' if c is not None and c > 0 and ('less', old, q) in facts else ''
    if new == old:
        return 'same'
    if kind == 'size':        # pairs count their parts, a number is as large as without its sign
        if new[0] == 'in' and len(new[1]) > len(p) and new[1][:len(p)] == p and ('some', p) in facts:
            return 'smaller'
        if new[0] == 'op' and new[1] == 'mod' and new[3] == old and ('some', p) in facts:
            return 'smaller'
        return ''
    if ('above0', p) not in facts:
        return ''
    c = plus(new, old)
    if c is not None and c < 0:
        return 'smaller'
    if new[0] == 'op' and new[2] == old and (n := number(new[3])) is not None and (new[1] == 'div' and n > 1 or new[1] == 'shr' and n > 0):
        return 'smaller'
    return ''


def places(calls: list[tuple[Any, Facts]]) -> set[Path]:
    found: set[Path] = {()}

    def leaves(v: Any, path: Path) -> None:
        if v[0] == 'p':
            leaves(v[1], (*path, 0))
            leaves(v[2], (*path, 1))
        else:
            found.update(path[:i] for i in range(len(path) + 1))
    for arg, facts in calls:
        leaves(arg, ())
        for f in facts:
            if f[0] != 'less':
                found.add(f[1])
            else:
                found.update(x[1] for x in f[1:] if x[0] == 'in')
    return found


def gets_smaller(walk: Walk) -> bool:
    spots = places(walk.calls)
    ways: list[tuple[str, Path, Any]] = [(k, p, None) for p in spots for k in ('number', 'size')]
    ways += list({('up', f[1][1], f[2]) for _, facts in walk.calls for f in facts
                  if f[0] == 'less' and f[1][0] == 'in' and f[2][0] in ('in', 'k')})
    left = list(walk.calls)
    while left:
        for w in ways:
            seen = [compare(walk, *w, arg, facts) for arg, facts in left]
            if all(seen) and 'smaller' in seen:
                left = [c for c, s in zip(left, seen) if s != 'smaller']
                break
        else:
            return False
    return True


# ------------------------------------------------------------ all definitions

def not_known_to_end(codes: dict[str, Any], only_calls: bool = False) -> dict[str, str]:
    """The definitions that are not known to end by themselves, and why."""
    uses = {n: {m for m in names(c) if m in codes} for n, c in codes.items()}
    comp, cyclic = components(uses)
    rings: dict[int, set[str]] = {}
    for n in codes:
        if n in cyclic:
            rings.setdefault(comp[n], set()).add(n)
    found = {}
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 15000))
    try:
        for ring in rings.values():
            if not any(ring_ends(codes, ring, head) for head in sorted(ring)):
                for n in ring:
                    found[n] = 'calls itself, and its input is not seen to get smaller'
        for n in codes:
            if n not in cyclic and not only_calls:
                walk = Walk({}, set(), n)
                try:
                    walk.go(codes[n], ('in', ()), frozenset(), (n,))
                except (GiveUp, RecursionError):
                    pass
                if walk.itself:
                    found[n] = 'gives a program to itself'
    finally:
        sys.setrecursionlimit(limit)
    return found


def ring_ends(codes: dict[str, Any], ring: set[str], head: str) -> bool:
    walk = Walk(codes, ring, head)
    try:
        walk.go(codes[head], ('in', ()), frozenset(), (head,))
        return not walk.itself and gets_smaller(walk)
    except (GiveUp, RecursionError):
        return False


# ------------------------------------------------------------ programs that may be erased

LONGEST = 12        # places in the input that are deeper than this are not followed


class Needs(Walk):
    """What has to end for a program to end, besides itself: the places in the input that it runs as a
    program (`needs`), and whatever it runs that cannot be followed (`why`)."""

    def __init__(self, codes: dict[str, Any], known: dict[str, set[Path]], bad: dict[str, str]) -> None:
        super().__init__(codes, set(), '')
        self.known, self.bad = known, bad
        self.needs: set[Path] = set()
        self.why = ''

    def blame(self, why: str) -> Any:
        self.why = self.why or why
        return self.unknown()

    def either(self, yes: Any, no: Any) -> Any:
        return yes if yes == no else ('either', yes, no)     # keep both answers, because they are often programs

    def other(self, c: Any, v: Any, ctx: Any) -> Any:
        if c[0] != 'recursion':
            raise GiveUp()
        f = ('recursion', *c[1], v)                          # one of lib/pure/, see folds.py
        return self.recursion(f, None, *ctx) if c[1][0] == 'pure.foldl' else f

    def part(self, v: Any, i: int) -> Any:
        return ('either', self.part(v[1], i), self.part(v[2], i)) if v[0] == 'either' else super().part(v, i)

    def call(self, name: str, v: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        if name in self.bad:
            return self.blame(self.bad[name] if ', which ' in self.bad[name] else f'calls {name}, which {self.bad[name]}')
        if name not in self.codes:
            return self.blame(f'{name} has no meaning here')
        if name not in stack and len(stack) < 40:
            return self.go(self.codes[name], v, facts, (*stack, name))
        for p in self.known.get(name, ()):
            self.runs(at(self, v, p), None, facts, stack)
        return self.unknown()

    def runs(self, f: Any, x: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        """Program f gets input x. None is an input that nothing is known about."""
        if f[0] == 'either':
            return self.either(self.runs(f[1], x, facts, stack), self.runs(f[2], x, facts, stack))
        if f[0] == 'in':
            self.needs.add(f[1])
            return self.blame('runs a program from deep inside its input') if len(f[1]) > LONGEST else self.unknown()
        if f[0] == 'recursion':
            return self.recursion(f, x, facts, stack)
        if f[0] == 'k' and type(f[1]) is not tuple:
            return self.unknown()                      # a number or a symbol is no program, and running it stops at once
        x = self.unknown() if x is None else x
        q = self.quoted(f)
        if q is not None:
            return self.call(q, x, facts, stack)
        if f[0] == 'op' and f[1] == 'pev':
            return self.runs(f[2], ('p', f[3], x), facts, stack)
        if f[0] == 'op' and f[1] == 'comp':
            return self.runs(f[3], self.runs(f[2], x, facts, stack), facts, stack)
        return self.blame('runs a program that is only known while running')

    def recursion(self, f: Any, x: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        """Runs a recursion of lib/pure/ on x. It ends if x was made to its shape, and the programs that it is given end on every input."""
        _, name, shapes, v = f
        x = self.unknown() if x is None else x
        def right(s: Any) -> None:                     # is this one of the shapes? If it comes from outside, whoever calls has to say
            if s[0] == 'in':
                self.needs.add(s[1])
            elif self.quoted(s) not in shapes:
                self.blame('goes over a shape that is not one of those in lib/pure/fold.chyp')
        if name == 'pure.type.of':                     # gets the shape. It ends on every value
            right(v)
            return ('made', v, self.unknown())
        shape: Any = ('k', ('call', Name('pure.shape.list' if name == 'pure.foldl' else 'pure.shape.number')))
        if name in ('pure.fold.of', 'pure.recr.of'):   # shape, z, step
            shape, over, steps = self.part(v, 0), x, [at(self, v, (1, 1))]
        elif name == 'pure.foldl':                     # step, s, list
            over, steps = at(self, v, (1, 1)), [self.part(v, 0)]
        elif name == 'pure.induct.program':            # ((b . step) . n)
            over, steps = self.part(x, 1), [at(self, x, (0, 1))]
        elif name == 'pure.recur.program':             # ((first . step) . (n . x))
            over, steps = at(self, x, (1, 0)), [at(self, x, (0, 0)), at(self, x, (0, 1))]
        else:
            raise GiveUp()
        right(shape)
        if over[0] == 'in':
            self.needs.add(over[1])                    # its first half is run, so whoever calls has to say that it is made to the shape
        elif over[0] != 'made' or over[1] != shape and (self.quoted(shape) is None or self.quoted(over[1]) != self.quoted(shape)):
            return self.blame('is a recursion on a value that is not known to have its shape')
        for step in steps:
            self.runs(step, None, facts, stack)
        return self.unknown()

    def op(self, name: str, v: Any, facts: Facts, stack: tuple[str, ...]) -> Any:
        if name == 'stop':
            return self.blame('leaves the whole program')
        if name == 'run':
            return self.runs(self.part(v, 0), self.part(v, 1), facts, stack)
        if name == 'checked':
            self.runs(self.part(v, 0), self.part(v, 1), facts, stack)
            return self.unknown()                      # what it gives also says whether the program stopped
        if name == 'ite':
            b = self.part(v, 1)
            return self.either(self.part(b, 0), self.part(b, 1))
        return super().op(name, v, facts, stack)


def erasable(codes: dict[str, Any], hidden: dict[str, Any]) -> tuple[dict[str, str], dict[str, set[Path]]]:
    """The definitions that are not known to end, and why, and for the others the places in their input that they run
    as a program. Where there are any, it ends only if that program does.

    `hidden` has, for each definition that throws away results inside, a program that gives those too:
    they are not worked out when it runs, but a proof can open the definition and find them."""
    bad = {n: why for n, why in not_known_to_end(codes, only_calls=True).items()}
    known: dict[str, set[Path]] = {n: set() for n in codes}
    changed = True
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 15000))
    try:
        while changed:
            changed = False
            for n in codes:
                if n in bad:
                    continue
                for code in (codes[n], hidden.get(n)):
                    if code is None:
                        continue
                    needs, why = look(code, codes, known, bad, n if code is codes[n] else '')
                    if why or not needs <= known[n]:
                        changed = True
                        known[n] |= needs
                        if why:
                            bad[n] = why
                            break
        return bad, known
    finally:
        sys.setrecursionlimit(limit)


def look(code: Any, codes: dict[str, Any], known: dict[str, set[Path]], bad: dict[str, str], name: str = '',
         run: bool = False) -> tuple[set[Path], str]:
    """What has to end for this code to end. With `run`, its result is a program, and is run on something unknown."""
    walk = Needs(codes, known, bad)
    stack = (name,) if name else ()
    try:
        v = walk.go(code, ('in', ()), frozenset(), stack)
        if run:
            walk.runs(v, None, frozenset(), stack)
    except (GiveUp, RecursionError):
        return set(), 'is too large to follow'
    return walk.needs, walk.why


def only(g: Graph, wires: list[int]) -> Graph:
    """The part of a diagram that makes these wires."""
    g = g.copy()
    above, todo = set(), list(wires)
    while todo:
        for e in g.in_edges(todo.pop()):
            if e not in above:
                above.add(e)
                todo += g.source(e)
    for e in list(g.edges()):
        if e not in above:
            g.remove_edge(e)
    g.set_outputs(wires)
    return g


def not_to_be_left_out(tr: Translator, codes: dict[str, Any],
                       ) -> tuple[dict[str, set[int]], dict[str, str], dict[str, set[Path]]]:
    """The boxes in each definition whose result is erased, but that are not known to end: calls, programs that are run,
    and `stop`. Whatever runs the definition has to run them too. If there are any, also what `erasable` says."""
    found: dict[str, list[int]] = {}
    for name, g in tr.defs.items():
        runs = [e for e in erased(g) if (l := str(g.edge_data(e).value)) in tr.defs or prim_name(l) in ('run', 'stop')]
        if runs and name in codes:
            found[name] = runs
    if not found:
        return {}, {}, {}
    codes = {**codes, **known(tr.defs)}
    alone = {(n, e): tr.translate(n, only(tr.defs[n], list(tr.defs[n].target(e)))) for n, es in found.items() for e in es}
    # a definition is as good as the boxes that it erases
    bad, needs = erasable(codes, {n: ('fork', (codes[n], both([alone[n, e] for e in es]))) for n, es in found.items()})
    out = {}
    for n, es in found.items():
        if stay := {e for e in es if any(look(alone[n, e], codes, needs, bad))}:
            out[n] = stay
    return out, bad, needs


def both(cs: list[Any]) -> Any:
    c = cs[-1]
    for a in reversed(cs[:-1]):
        c = ('fork', (a, c))
    return c
