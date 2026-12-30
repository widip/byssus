"""Values that are partly known while compiling: a shape, as in shapes.py, and the numbers in it.
In Python and in prelude/compiler/values.chyp.
"""
from __future__ import annotations

from typing import Any

from .backed import backed, items
from .shapes import ATOMS, SHAPE, back, places, there

FILE = 'prelude/compiler/values.chyp'
Value = tuple[Any, ...]                          # ('w', wire), ('k', number), ('pair', Value, Value), ... as in x86/native.py
PAIR = 1                                         # the kind of a pair, as in x86/native.py and heap.chyp


def _listed(v: Any) -> Any:
    return [there(x) for x in v] if isinstance(v, list) else there(v)


VALUES = _listed, lambda v: [back(x) for x in items(v)]
FILLED = _listed, lambda v: (back(v[0]), [back(x) for x in items(v[1])])
VALUE = _listed, back


@backed(FILE, 'values.shape', SHAPE)
def shape_of(v: Value) -> Any:
    """What is known about a value, with its numbers left open."""
    if v[0] in ('w', 'k'):
        return 'number'
    if v[0] in ('mem', 'out'):
        return v[0]
    return v if v[0] in ATOMS else (v[0], *map(shape_of, v[1:]))


@backed(FILE, 'values.leaves', VALUES)
def leaves_of(v: Value) -> list[Value]:
    """Its numbers, from left to right."""
    if v[0] in ('w', 'k', 'mem', 'out'):
        return [v]
    return [] if v[0] in ATOMS else [n for x in v[1:] for n in leaves_of(x)]


@backed(FILE, 'values.fill', FILLED)
def filled(s: Any, leaves: list[Value]) -> tuple[Value, list[Value]]:
    """The value of this shape with these numbers, and the numbers that are left over."""
    if isinstance(s, str):
        return leaves[0], leaves[1:]
    if s[0] in ATOMS:
        return s, leaves
    parts = [s[0]]
    for x in s[1:]:
        part, leaves = filled(x, leaves)
        parts.append(part)
    return tuple(parts), leaves


@backed(FILE, 'values.pack', VALUE)
def packed(vs: list[Any]) -> Any:
    """Values, or shapes, as one: ('pair', a, ('pair', b, c)). There is at least one."""
    v = vs[-1]
    for a in reversed(vs[:-1]):
        v = ('pair', a, v)
    return v


@backed(FILE, 'values.unpack', VALUES)
def unpack(v: Value, n: int) -> list[Value]:
    out = []
    for _ in range(n - 1):
        out.append(v[1])
        v = v[2]
    return [*out, v]


# ------------------------------------------------------------ as the compiler uses them

def shape(v: Value, leaves: list[Value]) -> Any:
    """The shape of a value. Its numbers are added to `leaves`."""
    leaves += leaves_of(v)
    return shape_of(v)


def fill(s: Any, leaves: list[Value]) -> Value:
    """The value of this shape. Its numbers are taken from the start of `leaves`."""
    v, leaves[:] = filled(s, leaves)
    return v


def pack(vs: list[Value]) -> Value:
    return packed(vs) if vs else ('k', 0)


def pack_shape(s: list[Any]) -> Any:
    return packed(s)


def pairs_at(outs: list[Any], shapes: Any) -> list[tuple[Any, Any, int]]:
    """The kinds and words among these numbers that may be pairs in memory, and where the word is."""
    return [(PAIR if k is None else outs[k], outs[w], w) for k, w in places(('all', *shapes))]
