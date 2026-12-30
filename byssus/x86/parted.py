"""Where two ways to build a loop's input differ. In Python and in prelude/compiler/parted.chyp. Used by optimize.py."""
from __future__ import annotations

from typing import Any, Optional

from ..backed import backed, items
from ..shapes import there
from .memory import STORES

FILE = '../prelude/compiler/parted.chyp'
Tree = Any                                       # '?' for a value that is left open, or a box and what it is made of
Store = Optional[tuple[str, str]]                # its box and address, or None if the address is not known
STORED = there, lambda v: [(x[0], x[1][0]) if x else None for x in items(v)]
PARTED = there, lambda v: (v[0], items(v[1])) if v else None


@backed(FILE, 'parted.stores', STORED)
def stored_at(m: Tree) -> list[Store]:
    """The stores that make up a memory."""
    found: list[Store] = []
    while m[0] in STORES:
        found.append((m[0], m[2][0]) if m[2] != '?' else None)
        m = m[3]
    return found


@backed(FILE, 'parted.where', PARTED)
def parted(a: Tree, b: Tree) -> Optional[tuple[str, list[int]]]:
    """The first place where these differ, as the way there, and what to do about it: `open` it, look at the `stores`
    that only one of them has, or nothing, because it `grows`. None if they are the same."""
    if a == b:
        return None
    if a == '?' or b == '?':
        return 'open', []
    if stored_at(a) != stored_at(b):
        return 'stores', []
    if a[0] == b[0]:
        for i, (x, y) in enumerate(zip(a[1:], b[1:])):
            if found := parted(x, y):
                return found[0], [i, *found[1]]
        return None
    return ('grows' if len(a) > 1 or len(b) > 1 else 'open'), []
