"""Sums, products and shifts with known numbers: which rule of x86/arithmetic/multiples.chyp comes next, and where.
In Python and in prelude/compiler/sums.chyp. Used by optimize.py.

What makes a value is a tree here: a known number, or a box and what makes its inputs, as (box, tree, tree). ('',) is
something that is not looked into. A place in a tree is the way to it from the top: [0, 1] is the second input of the first.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Any, Callable, Optional

from ..backed import backed, items
from ..kernel.graph import Graph
from ..shapes import YES_NO, there
from ..numbers import power_of_two

FILE = '../prelude/compiler/sums.chyp'
Tree = Any
Way = list[int]
SUMS = ('x86_add64', 'x86_sub64')
SHIFTS = {('x86_shl64', 'x86_shr64'): (64, 0), ('x86_shr64', 'x86_shl64'): (64, 1),
          ('x86_shl32', 'x86_shr32'): (32, 0), ('x86_shr32', 'x86_shl32'): (32, 1)}
RULE = there, lambda v: (v[0], [items(w) for w in items(v[1])]) if v else None
WAYS = there, lambda v: ([items(w) for w in items(v[0])], [items(w) for w in items(v[1])])
JOINED = there, lambda v: (v[0], items(v[1][0]), v[1][1]) if v else None


# ------------------------------------------------------------ from a diagram to trees and back
def tree(g: Graph, v: int, number: Callable[[str], Optional[int]], depth: int, sums: bool = False) -> Tree:
    """What makes the value on this wire. With `sums`, additions and subtractions do not count for the depth."""
    e = next(iter(g.in_edges(v)), None)
    if e is None:
        return ('',)
    box = str(g.edge_data(e).value)
    if (n := number(box)) is not None:
        return n
    more = depth if sums and box in SUMS else depth - 1
    return (box, *(tree(g, w, number, more, sums) for w in g.source(e))) if more >= 0 else (box,)


def box_at(g: Graph, e: int, way: Way) -> int:
    """The box at this place above box e."""
    for i in way:
        e = next(iter(g.in_edges(g.source(e)[i])))
    return e


# ------------------------------------------------------------ what comes next
@backed(FILE, 'sums.disjoint', YES_NO)
def disjoint(c: int, k: int) -> bool:
    """Whether every multiple of c has zeros where k has ones, in 64 bits. As `x86_disjoint`."""
    return (c | -c | -2**63) & k == 0


@backed(FILE, 'sums.known', RULE)
def with_known(t: Tree, user: Tree, ors: bool) -> Optional[tuple[str, list[Way]]]:
    """The rule for a sum, product or shift with a known number, and the boxes it is about. `user` is the box that uses
    the result, and its second input. `ors` says whether an `or` may be seen as a sum. `shift` stands for x * 2^k = x << k."""
    box, a, b = t
    after = user[0]

    def is_or(c: int, k: Tree) -> bool:
        return ors and isinstance(k, int) and disjoint(c, k)

    def times(x: Tree) -> bool:
        return isinstance(x, tuple) and x[0] == 'x86_mul64' and isinstance(x[2], int)
    if box == 'x86_or':
        return ('or_as_sum', [[], [0]]) if times(a) and is_or(a[2], b) else None
    if isinstance(a, int) and box in ('x86_mul64', 'x86_add64'):
        return 'mul_comm' if box == 'x86_mul64' else 'sum64_comm', [[]]
    if not isinstance(b, int):
        return None
    above = a[0] if isinstance(a, tuple) else ''
    if box in ('x86_mul64', 'x86_shl64') and after == 'x86_or' and is_or(b if box == 'x86_mul64' else 1 << b % 64, user[1]):
        after = 'x86_add64'                      # it will be a part of a sum
    if box == 'x86_mul64' and times(a):
        return 'known_times_times', [[], [0]]
    if box == 'x86_mul64' and above == 'x86_add64' and isinstance(a[2], int) and times(a[1]):
        return 'known_plus_times', [[], [0], [0, 0]]
    if box == 'x86_sub64' and (above in SUMS and isinstance(a[2], int) or after in SUMS):
        return 'known_minus', [[]]
    if box == 'x86_shl64' and (times(a) or after in (*SUMS, 'x86_mul64')):
        return 'known_shift', [[]]
    if box == 'x86_mul64' and after not in (*SUMS, 'x86_mul64') and power_of_two(b) > 0:
        return 'shift', [[]]
    return None


@backed(FILE, 'sums.parts', WAYS)
def parts(t: Tree) -> tuple[list[Way], list[Way]]:
    """The boxes that add the terms of a whole sum, and its terms. What is taken away is one term."""
    boxes: list[Way] = [[]]
    terms: list[Way] = []
    for i, x in enumerate(t[1:]):
        if isinstance(x, tuple) and x[0] in SUMS and (i == 0 or t[0] == 'x86_add64'):
            more, below = parts(x)
            boxes += [[i, *w] for w in more]
            terms += [[i, *w] for w in below]
        else:
            terms.append([i])
    return boxes, terms


@backed(FILE, 'sums.last', RULE)
def last_rule(t: Tree) -> Optional[tuple[str, list[Way]]]:
    """What to do with a sum of which no two terms can be joined: a + b * -1 is a - b (`minus`), and a*c + b*c
    is (a + b)*c (`factor`)."""
    def times(x: Tree) -> bool:
        return isinstance(x, tuple) and x[0] == 'x86_mul64' and isinstance(x[2], int)
    for way in parts(t)[0]:
        x = t
        for i in way:
            x = x[1 + i]
        if x[0] == 'x86_add64' and times(x[2]) and x[2][2] == -1:
            return 'minus', [way, [*way, 1]]
    if t[0] == 'x86_add64' and times(t[1]) and times(t[2]) and t[1][2] == t[2][2]:
        return 'factor', [[], [0], [1]]
    return None


@backed(FILE, 'sums.shifts', JOINED)
def two_shifts(t: Tree) -> Optional[tuple[int, list[int], int]]:
    """If these are a << j and b >> k that fill a word together: how many bits it has, j and k in the order of the
    inputs, and 1 if the shift to the right is first."""
    box, a, b = t
    if isinstance(a, int) or isinstance(b, int) or (a[0], b[0]) not in SHIFTS:
        return None
    bits, turned = SHIFTS[a[0], b[0]]
    j, k = a[2], b[2]
    if box == 'x86_add64' and bits != 64 or not isinstance(j, int) or not isinstance(k, int) or j <= 0 or k <= 0 or j + k != bits:
        return None
    return bits, [j, k], turned


next_known = lru_cache(1 << 14)(with_known)
next_last = lru_cache(1 << 14)(last_rule)
next_shifts = lru_cache(1 << 14)(two_shifts)
