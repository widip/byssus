"""How to bring two copies of a value together, and equal terms of a sum. In Python and in prelude/compiler/terms.chyp.
Used by optimize.py."""
from __future__ import annotations

from typing import Optional

from ..backed import backed, items

FILE = '../prelude/compiler/terms.chyp'
Way = list[tuple[int, int]]                    # the copy boxes above a value, from the top, and which output leads to it
STEP = (lambda v: v), lambda v: (v[0], v[1][0], items(v[1][1])) if v else None
TERMS = (lambda v: v), lambda v: (v[0], items(v[1])) if v else None


@backed(FILE, 'terms.meet', STEP)
def meet(one: Way, two: Way) -> Optional[tuple[str, int, list[int]]]:
    """The next step to make two copies of a value come from one copy box, the first one first: a rule, 1 if it is
    used backwards, and the boxes. None if they do already, or if they are not copies of the same."""
    if not one or not two:
        return None
    while len(one) > 1 and len(two) > 1 and one[0] == two[0]:
        one, two = one[1:], two[1:]
    if one[0][0] != two[0][0] or one[0] == two[0]:
        return None
    if len(one) == len(two) == 1:
        return ('copy_comm', 1, [one[0][0]]) if one[0][1] else None
    left, right = (two, one) if one[0][1] else (one, two)
    top = left[0][0]
    if len(left) > 1:
        inner, way = left[1]
        return ('copy_assoc', 0, [top, inner]) if way else ('copy_comm', 1, [inner])
    inner, way = right[1]
    return ('copy_comm', 1, [inner]) if way else ('copy_assoc', 1, [top, inner])


@backed(FILE, 'terms.pair', ((lambda v: v), items))
def pair(of: list[int]) -> list[int]:
    """The places of the first two terms that are multiples of the same, or nothing."""
    return next(([i, j] for i in range(len(of)) for j in range(i + 1, len(of)) if of[i] == of[j]), [])


@backed(FILE, 'terms.join', TERMS)
def join(last: int, i: int, j: int, numbers: bool) -> Optional[tuple[str, list[int]]]:
    """How to join terms i and j of t0 + (t1 + (t2 + ...)), where `last` is the place of the last term. Box k adds
    term k to the rest. Gives a rule and its boxes: `like` stands for the rules that add two multiples."""
    if j > i + 1:
        return ('sum64_comm', [last - 1]) if j == last else ('sum64_swap', [j - 1, j])
    if numbers:
        return ('sum64_assoc', [i, j]) if j < last else None
    return 'like', [i, j] if j < last else [i]


@backed(FILE, 'terms.first', STEP)
def first_copy(way: Way) -> Optional[tuple[str, int, list[int]]]:
    """The next step to make a copy of a value the first of all, where there are at least two copy boxes above it."""
    (top, side), (inner, below) = way[:2]
    if side or below:
        return 'copy_comm', 1, [top if side else inner]
    return 'copy_assoc', 0, [top, inner]
