"""What is known about a value while compiling, in Python and in prelude/compiler/shapes.chyp.

A shape is a string, or a tuple of a string and what it is made of: ('pair', 'number', 'number').
Chyp has pairs in place of tuples, so shapes are turned into lists on the way there, and back.
"""
from __future__ import annotations

from functools import reduce
from typing import Any, Optional

from .backed import backed, items

FILE = 'prelude/compiler/shapes.chyp'
PROGRAMS = ('quote', 'pev', 'comp', 'ite')
ATOMS = ('quote', 'sym', 'entry', 'size')                # an entry is a quoted program that is run from memory
CELL_SHAPE, ANY_SHAPE = ('cell', 'number'), ('any', 'number', 'number')
ROW_SHAPE = ('array', 'number', ('row', 'number'))     # an array whose numbers are in memory: its size, and where


# ------------------------------------------------------------ to chyp and back

def there(s: Any) -> Any:
    return [s[0], *map(there, s[1:])] if isinstance(s, tuple) else s


def back(v: Any) -> Any:
    return tuple(map(back, items(v))) if isinstance(v, tuple) else v


LIST = there, items
FLAGS = there, lambda v: [x == 1 for x in items(v)]
PLACES = there, lambda v: [(None if k == 'none' else k, w) for k, w in reversed(items(v))]
NUMBER = there, int
YES_NO = there, bool
SHAPE = there, back
MAYBE = there, lambda v: back(v) or None


# ------------------------------------------------------------ what follows from a shape


@backed(FILE, 'shapes.kinds', LIST)
def kinds(s: Any) -> list[str]:
    if isinstance(s, str):
        return [s]
    return [] if s[0] in ATOMS else [k for x in s[1:] for k in kinds(x)]


@backed(FILE, 'shapes.plain', YES_NO)
def plain_data(s: Any) -> bool:
    """Whether something of this shape can be put in memory."""
    return s == 'number' or s[0] in ('sym', 'cell', 'any', 'quote', 'array') or (
        s[0] in ('pair', *PROGRAMS) and all(plain_data(x) for x in s[1:]))


@backed(FILE, 'shapes.table', SHAPE)
def table_shape(size: Any) -> Any:
    """An array of a few numbers that are not in memory. Its size is ('size', n)."""
    return ('array', size, ('table', *['number'] * size[1]))


@backed(FILE, 'shapes.join', MAYBE)
def join(a: Any, b: Any) -> Any:
    """The most that is known about a value that has one of two shapes. None if they have nothing in common."""
    if a == b:
        return a
    if isinstance(a, str) and isinstance(b, str):
        return None
    if a[0] == b[0] == 'array':
        return table_shape(a[1]) if a[1] == b[1] and a[1][0] == 'size' else ROW_SHAPE
    if a[0] == b[0] and a[0] in ('pair', 'pev', 'comp', 'ite'):
        parts = [join(x, y) for x, y in zip(a[1:], b[1:])]
        return None if None in parts else (a[0], *parts)
    if not plain_data(a) or not plain_data(b):
        return None
    return CELL_SHAPE if {a[0], b[0]} <= {'pair', 'cell', *PROGRAMS} else ANY_SHAPE     # programs are pairs too


@backed(FILE, 'shapes.size', NUMBER)
def size(s: Any) -> int:
    return 1 if isinstance(s, str) or s[0] in ('quote', 'sym', 'cell', 'any', 'size') else 1 + sum(size(x) for x in s[1:])


@backed(FILE, 'shapes.smaller', SHAPE)
def smaller(s: Any) -> Any:
    """The same with its pairs in memory, for when there are not enough registers."""
    if isinstance(s, str) or s[0] in ('quote', 'sym', 'cell', 'any', 'size'):
        return s
    if s[0] == 'array':
        return s if s[2][0] == 'row' else ROW_SHAPE
    t = (s[0], *(smaller(x) for x in s[1:]))
    return CELL_SHAPE if s[0] == 'pair' and plain_data(s) and (t == s or not arrays(s)) else t      # arrays go to memory first


@backed(FILE, 'shapes.small', SHAPE)
def small(s: Any, limit: int) -> Any:
    """The same with not more than this many numbers, if that can be."""
    while len(kinds(s)) > limit and (t := smaller(s)) != s:
        s = t
    return s


@backed(FILE, 'shapes.arrays', YES_NO)
def arrays(s: Any) -> bool:
    return not isinstance(s, str) and (s[0] == 'array' or s[0] not in ATOMS and any(arrays(x) for x in s[1:]))


@backed(FILE, 'shapes.rows', FLAGS)
def rows(s: Any) -> list[bool]:
    """For each of `kinds`, whether it is the address of a row of numbers."""
    if isinstance(s, str):
        return [False]
    return [True] if s[0] == 'row' else [] if s[0] in ATOMS else [r for x in s[1:] for r in rows(x)]


@backed(FILE, 'shapes.programs', LIST)
def programs(s: Any) -> list[str]:
    """The definitions that a program is made from."""
    if isinstance(s, str) or s[0] not in PROGRAMS:
        return []
    return [s[1]] if s[0] == 'quote' else [n for x in s[1:] for n in programs(x)]


@backed(FILE, 'shapes.places', PLACES)
def places(s: Any) -> list[tuple[Optional[int], int]]:
    """Where in `kinds` there is a value that may be a pair in memory: its kind, if that is not known, and its word."""
    found: list[tuple[Optional[int], int]] = []

    def look(s: Any, at: int) -> int:
        if isinstance(s, str):
            return at + 1
        if s == CELL_SHAPE:
            found.append((None, at))
        elif s == ANY_SHAPE:
            found.append((at, at + 1))
        return at if s[0] in ATOMS else reduce(lambda n, x: look(x, n), s[1:], at)
    look(s, 0)
    return found
