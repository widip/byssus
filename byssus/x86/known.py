"""What the native compiler can answer about a value that it knows in part, without making any code.
In Python and in prelude/compiler/known.chyp. Used by native.py, which says how values are written.
"""
from __future__ import annotations

from typing import Optional

from ..backed import backed
from ..partly import VALUE, VALUES, Value
from ..shapes import ATOMS, PROGRAMS, YES_NO, back, there

FILE = '../prelude/compiler/known.chyp'
NO_SIZE = ('sym', 'size')                        # of an array that is only read where there is a number
READ_INSIDE = ('array.zip.at', 'array.map.at', 'array.reverse.at', 'array.drop.at')     # they read with array.in
KNOWN_AS = there, back
MAYBE = there, lambda v: back(v) or None


@backed(FILE, 'known.extent', VALUE)
def extent(v: Value) -> Value:
    """The size of an array, as a number."""
    return ('k', v[1][1]) if v[1][0] == 'size' else v[1]


@backed(FILE, 'known.number', VALUE)
def as_number(v: Value) -> Value:
    """What arithmetic sees: something that is not a number counts as 0. Not for ('any', kind, word)."""
    return ('k', 0) if v[0] in ('pair', 'cell', 'sym', 'array', *PROGRAMS) else v


@backed(FILE, 'known.pairp', YES_NO)
def is_pair(v: Value) -> bool:
    """Whether it is a pair. Not for arrays, nor for ('any', kind, word)."""
    return v[0] in ('pair', 'cell', *PROGRAMS)


@backed(FILE, 'known.as', KNOWN_AS)
def known_as(v: Value, kind: Value) -> Value:
    """The same where a test found that this is the kind of a pair."""
    if v[0] in ('w', 'k', 'mem', 'out', 'cell', *ATOMS):
        return v
    if v[0] == 'any':
        return ('cell', v[2]) if v[1] == kind else v
    return (v[0], *(known_as(x, kind) for x in v[1:]))


@backed(FILE, 'known.lighter', VALUE)
def lighter(p: Value) -> Value:
    """The program for one number of an array. Those of array.chyp only use array.in, which does not
    ask for the size. So where a number is read from memory, the address is enough."""
    def light(v: Value) -> Value:
        if v[0] == 'pair':
            return ('pair', light(v[1]), light(v[2]))
        return ('array', NO_SIZE, v[2]) if v[0] == 'array' and v[2][0] == 'row' else v
    if p[0] == 'pev' and p[1][0] == 'quote' and p[2][0] == 'pair':
        name, (_, a, b) = p[1], p[2]
        if name[1] == 'array.put.at':
            return ('pev', name, ('pair', light(a), b))
        if name[1] in READ_INSIDE:               # a is a number or a program
            return ('pev', name, ('pair', a, light(b)))
    return p


@backed(FILE, 'known.rows', VALUES)
def rows_read(p: Value) -> list[Value]:
    """The addresses of the rows of which this program for number i only reads number i. The programs of array.chyp
    do that with array.in. What another program does with a row that is in it is not known, but then the row
    is handed on twice, and it is not written over."""
    found: list[Value] = []
    if p[0] == 'pev' and p[2][0] == 'pair':
        name, (_, a, b) = p[1], p[2]
        read = [b[1], b[2]] if name == ('quote', 'array.zip.at') and b[0] == 'pair' else [b] if name == ('quote', 'array.map.at') else (
            [a] if name == ('quote', 'array.put.at') else [])
        for v in read:
            if v[0] == 'array':
                found += [v[2][1]] if v[2][0] == 'row' else rows_read(v[2])
    return list(dict.fromkeys(found))


@backed(FILE, 'known.pairs', MAYBE)
def as_pairs(v: Value) -> Optional[Value]:
    """A program that is built, `pev` or `comp`, as the pairs that it is in the Python runtime. None for the others."""
    def two(tag: str, a: Value) -> Value:
        return ('pair', ('sym', tag), a)
    if v[0] == 'pev':
        return two('seq', ('pair', two('fork', ('pair', two('const', v[2]), two('id', ('k', 0)))), v[1]))
    return two('seq', ('pair', v[1], v[2])) if v[0] == 'comp' else None
