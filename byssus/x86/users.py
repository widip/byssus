"""Who frees a value in memory, and when. In Python and in prelude/compiler/users.chyp. Used by emit.py, native.py, select.py and write.py."""
from __future__ import annotations

from typing import Any, Iterable

from ..backed import backed, items
from .plan import NAMES

FILE = '../prelude/compiler/users.chyp'
FOUND = (lambda v: v), lambda v: [(n, items(ns)) for n, ns in items(v)]
HANDED = (lambda v: v), lambda v: (items(v[0]), (items(v[1][0]), items(v[1][1])))

Held = tuple[int, tuple[int, int]]             # a name, 1 if this piece has to free it, and the last step that needs it


@backed(FILE, 'users.reached', NAMES)
def reached(start: list[int], leads: list[tuple[int, list[int]]]) -> list[int]:
    """These names and all that they lead to."""
    to = dict(leads)
    found: dict[int, None] = {}
    left = start[::-1]
    while left:
        n = left.pop()
        if n not in found:
            found[n] = None
            left += reversed(to.get(n, []))
    return list(found)


@backed(FILE, 'users.outlast', NAMES)
def outlast(names: list[int], last: list[tuple[int, int]], inside: list[tuple[int, list[int]]]) -> list[int]:
    """The last step that needs each name, or -1. What a name was found in is needed as long as that name."""
    step = dict(last)
    more = True
    while more:
        more = False
        for n, wholes in inside:
            for m in wholes:
                if step.get(m, -1) < step.get(n, -1):
                    step[m], more = step[n], True
    return [step.get(n, -1) for n in names]


@backed(FILE, 'users.hand', HANDED)
def hand(step: int, held: list[Held], way: list[int], stay: list[int]) -> tuple[list[int], tuple[list[int], list[int]]]:
    """What happens to these names when they are handed on at this step: for each, 1 if it has to be kept first. Then
    those that are given away, because nobody needs them here any more, and those that have to be dropped. The ones in
    `stay` are not given away. A name that is not held has nothing to be counted."""
    of = dict(held)
    kept: list[int] = []
    gone: list[int] = []
    for n in way:
        if n in of and of[n] == (1, step) and n not in gone and n not in stay:
            gone.insert(0, n)
            kept.append(0)
        else:
            kept.append(int(n in of))
    return kept, (gone, [n for n, (owned, until) in held if owned and until == step and n not in gone])


@backed(FILE, 'users.several', NAMES)
def several(count: int, busy: list[str], registers: list[str]) -> list[str]:
    """The first registers that are not in use, not more than this many."""
    return [r for r in registers if r not in busy][:count]


@backed(FILE, 'users.origins', FOUND)
def origins(steps: list[tuple[list[int], tuple[list[int], int]]], given: list[int]) -> list[tuple[int, list[int]]]:
    """What each number may be a place in: itself, and all that what it is made from may be a place in. A step is
    (what it makes, (what it uses, 1 if what it makes is new))."""
    found: dict[int, set[int]] = {n: {n} for n in given}
    for made, (used, new) in steps:
        old = set() if new else set().union(*(found.get(n, set()) for n in used))  # type: set[int]
        found.update({n: old | {n} for n in made})
    return [(n, sorted(ns)) for n, ns in found.items()]


@backed(FILE, 'users.counts', NAMES)
def counts(names: list[int], uses: list[int]) -> list[int]:
    """How many times each name is used."""
    return [uses.count(n) for n in names]


CHECK, WRITES = 1, 2


@backed(FILE, 'users.waiting')
def waiting(steps: list[tuple[list[int], tuple[list[int], int]]]) -> int:
    """How many steps that write need the answer of a check. A step is (what it makes, (what it uses, CHECK, WRITES or 0))."""
    after: set[int] = set()
    count = 0
    for made, (used, kind) in steps:
        if kind == CHECK or not after.isdisjoint(used):
            after.update(made)
            count += kind == WRITES
    return count


# ------------------------------------------------------------ for values of any kind

def how_often(uses: Iterable[Any]) -> dict[Any, int]:
    """`counts` for each value that is used."""
    number: dict[Any, int] = {}
    numbers = [number.setdefault(v, len(number)) for v in uses]
    return dict(zip(number, counts(list(number.values()), numbers)))
