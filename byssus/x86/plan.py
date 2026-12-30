"""When a box is worked out, and where its number is kept. In Python and in prelude/compiler/plan.chyp."""
from __future__ import annotations

from typing import Any, Iterable, Optional

from ..backed import backed, items

FILE = '../prelude/compiler/plan.chyp'
NAMES = (lambda v: v), items
SETS = (lambda v: v), lambda v: [items(x) for x in items(v)]
ONE = (lambda v: v), lambda v: v or None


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


@backed(FILE, 'plan.soonest', NAMES)
def soonest(names: list[int], uses: list[list[int]]) -> list[int]:
    """The names in the order in which they are used."""
    return sorted(names, key=lambda n: next((k for k, use in enumerate(uses) if n in use), len(uses)))


@backed(FILE, 'plan.free', ONE)
def free(busy: list[str], registers: list[str]) -> Optional[str]:
    """The first register that is not in use."""
    return next((r for r in registers if r not in busy), None)


@backed(FILE, 'plan.homes', NAMES)
def homes(have: list[Optional[str]], registers: list[str]) -> list[str]:
    """A register for each of these values: the one where it is, but a new one for a constant (0), and for a
    value that is there twice. Nothing if there are not enough."""
    taken, found = {r for r in have if r}, []  # type: tuple[set[Optional[str]], list[str]]
    for r in have:
        if not r or r in found:
            r = next((r for r in registers if r not in taken), None)
            if r is None:
                return []
            taken.add(r)
        found.append(r)
    return found


@backed(FILE, 'plan.heights', NAMES)
def heights(needs: list[tuple[int, list[int]]]) -> list[int]:
    """About how many registers it takes to work out each of these. Each one comes after what it needs."""
    size: dict[int, int] = {}
    for n, below in needs:
        size[n] = max([1, *(h + i for i, h in enumerate(sorted((size.get(m, 1) for m in below), reverse=True)))])
    return [size[n] for n, _ in needs]


@backed(FILE, 'plan.swapped', ((lambda v: v), bool))
def swapped(a: int, b: int) -> bool:
    """Whether to write over the register of the second operand. 0 is for a constant, and else 1 more than how good that is."""
    return a < b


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
