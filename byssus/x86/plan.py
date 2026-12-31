"""When a box is worked out, and what is needed then. In Python and in prelude/compiler/plan.chyp."""
from __future__ import annotations

from typing import Any, Iterable

from ..backed import backed, items

FILE = '../prelude/compiler/plan.chyp'
NAMES = (lambda v: v), items
SETS = (lambda v: v), lambda v: [items(x) for x in items(v)]


@backed(FILE, 'plan.turn', NAMES)
def in_turn(start: list[int], needs: list[tuple[int, list[int]]]) -> list[int]:
    """These names and all that they need, each after what it needs. Nothing if one needs itself."""
    needed = dict(needs)
    order: list[int] = []
    state: dict[int, int] = {}                   # 1 after it is visited, 2 when it is done
    left = [(n, False) for n in reversed(start)]
    while left:
        n, leave = left.pop()
        if leave:
            state[n] = 2
            order.append(n)
        elif state.get(n) == 1:
            return []
        elif n not in state:
            state[n] = 1
            left += [(n, True), *((m, False) for m in reversed(needed.get(n, [])))]
    return order


@backed(FILE, 'plan.needed', SETS)
def needed(steps: list[tuple[list[int], list[int]]], end: list[int]) -> list[list[int]]:
    """What is needed before each step, and at the end. A step is (what it makes, what it uses)."""
    now = set(end)
    found = [sorted(now)]
    for made, used in reversed(steps):
        now = now.difference(made).union(used)
        found.append(sorted(now))
    return found[::-1]


@backed(FILE, 'plan.heights', NAMES)
def heights(needs: list[tuple[int, list[int]]]) -> list[int]:
    """About how many registers it takes to work out each of these. Each one comes after what it needs."""
    size: dict[int, int] = {}
    for n, below in needs:
        size[n] = max([1, *(h + i for i, h in enumerate(sorted((size.get(m, 1) for m in below), reverse=True)))])
    return [size[n] for n, _ in needs]


# ------------------------------------------------------------ for sets of values

def after_each(steps: Iterable[tuple[Iterable[Any], Iterable[Any]]], end: Iterable[Any]) -> list[set[Any]]:
    """`needed` for values of any kind."""
    values: list[Any] = []
    number: dict[Any, int] = {}

    def numbers(vs: Iterable[Any]) -> list[int]:
        for v in (vs := list(vs)):
            if v not in number:
                number[v] = len(values)
                values.append(v)
        return [number[v] for v in vs]
    return [{values[n] for n in ns} for ns in needed([(numbers(made), numbers(used)) for made, used in steps], numbers(end))]
