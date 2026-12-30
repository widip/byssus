"""What emit.py asks about programs that it has written: which terms of an exclusive or are left, and how long they are.
In Python and in prelude/compiler/alike.chyp.
"""
from __future__ import annotations

from ..backed import backed, items

FILE = '../prelude/compiler/alike.chyp'
Term = tuple[int, int | str]                     # (0, number), or (1, the name of a value)


@backed(FILE, 'alike.left', ((lambda v: v), items))
def left_over(terms: list[Term]) -> list[Term]:
    """What an exclusive or of all these puts together: equal values cancel, and the numbers become one."""
    left: list[Term] = []
    fixed = 0
    for named, x in terms:
        if not named:
            assert isinstance(x, int)
            fixed ^= x
        elif (1, x) in left:
            left.remove((1, x))
        else:
            left.append((1, x))
    return [*left, (0, fixed)] if fixed else left


@backed(FILE, 'alike.weigh')
def weigh(lines: list[tuple[int, int]]) -> int:
    """How long a program takes, about: each line counts (what it says, the line it jumps to or -1), ten times if it is
    in a loop, between a jump back and where that goes."""
    total, reach = 0, len(lines)
    for i in range(len(lines) - 1, -1, -1):
        counts, to = lines[i]
        if 0 <= to < i:
            reach = min(reach, to)
        total += counts * (10 if reach <= i else 1)
    return total
