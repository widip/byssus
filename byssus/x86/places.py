"""Which places in memory have bytes in common. In Python and in prelude/compiler/places.chyp."""
from __future__ import annotations

from functools import lru_cache

from ..backed import backed, items

FILE = '../prelude/compiler/places.chyp'
Bytes = tuple[tuple[int, int], int]            # ((pointer, distance), how many). A number is a distance from pointer 0
Group = tuple[list[int], int]
FAR = 2**60                                    # distances below this never go round the end of memory
YES_NO = (lambda v: v), bool


@backed(FILE, 'places.apart', YES_NO)
def apart(a: Bytes, b: Bytes) -> bool:
    """Whether these have no byte in common. Different pointers lead to different memory."""
    ((p, x), n), ((q, y), m) = a, b
    return p != q or x + n <= y or y + m <= x


@backed(FILE, 'places.before', YES_NO)
def before(a: Bytes, place: tuple[int, int]) -> bool:
    """Whether these bytes end before a place. A lower pointer comes before a higher one."""
    (p, x), n = a
    return p < place[0] or p == place[0] and x + n <= place[1]


# ------------------------------------------------------------ what a caller says: ([the pointers], how many bytes at each) have none in common
@backed(FILE, 'places.said')
def said_size(groups: list[Group], p: int, q: int) -> int:
    """How many bytes at each of these two pointers have none in common, as the caller says. 0 if nothing is said."""
    return max((size for pointers, size in groups if p in pointers and q in pointers), default=0)


@backed(FILE, 'places.surely', YES_NO)
def surely_apart(a: Bytes, b: Bytes, groups: list[Group]) -> bool:
    """Whether it is known that these have no byte in common. Here another pointer may lead to the same memory. A
    number is an address in the function's own stack, below 0, and pointers lead away from there."""
    ((p, x), n), ((q, y), m) = a, b
    if p == q:
        return apart(a, b) and (p == 0 or max(abs(x), abs(y)) < FAR)
    if p and q:
        size = said_size(groups, p, q)
        return 0 <= x and x + n <= size and 0 <= y and y + m <= size
    (at, k), far = ((x, n), y) if p == 0 else ((y, m), x)
    return -2**62 <= at < 0 and at + k <= 0 and 0 <= far < 2**62


@backed(FILE, 'places.up', YES_NO)
def goes_up(top: Bytes, below: Bytes) -> bool:
    """Whether the lower one of two stores that can change order belongs on top. Stores to the own stack go on top of all
    others: what is read through a pointer does not see them, and in the end they do not count."""
    p, q = top[0][0], below[0][0]
    return before(top, below[0]) if (p == 0) == (q == 0) else q == 0


@backed(FILE, 'places.hidden')
def hidden(top: Bytes, below: list[Bytes], groups: list[Group]) -> int:
    """Which of the stores below a store, the last one first, is useless because this one writes the same bytes and what
    is between does not touch them. -1 if there is none."""
    for i, b in enumerate(below):
        if b == top:
            return i
        if not surely_apart(top, b, groups):
            return -1
    return -1


@backed(FILE, 'places.firsts', ((lambda v: v), lambda v: [items(x) for x in items(v)]))
def firsts(steps: list[tuple[Bytes, tuple[int, int]]], groups: list[Group]) -> list[list[int]]:
    """For each load or store, which others have to come before it. A step is (its bytes, (when, 1 if it is a store)):
    it comes after an earlier one that may touch the same bytes, if one of the two is a store."""
    return [[j for j, (b, (sooner, puts)) in enumerate(steps) if sooner < when and (stores or puts) and not surely_apart(b, a, groups)]
            for a, (when, stores) in steps]


known_apart = lru_cache(1 << 16)(lambda a, b, groups: surely_apart(a, b, [(list(p), n) for p, n in groups]))
