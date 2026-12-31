"""Which values are used, and how often. In Python and in prelude/compiler/users.chyp. Used by emit.py and native.py."""
from __future__ import annotations

from typing import Any, Iterable

from ..backed import backed, items
from .plan import NAMES

FILE = '../prelude/compiler/users.chyp'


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
