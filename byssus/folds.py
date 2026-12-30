"""The recursions of lib/pure/ that are known to end.

They are programs made by a fixpoint, so that they call themselves can't be seen by following them (ends.py). By hand: a value that
`pure.type.of` made to a shape is a finite number, list or tree of that shape, and `pure.fold` and the others run themselves only on
the smaller ones in it. So they end if the step ends on every input. `pure.type.of` itself ends on every value: it goes on only into
the second half of a pair.

This holds for the shipped definitions, so names are not enough: `known` compares the diagrams, and those of all that they use. It holds
for the three shipped shapes only. Another program in the place of a shape may run the recursion on something that is not smaller.
"""
from __future__ import annotations

import os
from functools import lru_cache
from typing import Any

from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .loader import constant, load
from .values import Name

SHAPES = ('pure.shape.number', 'pure.shape.list', 'pure.shape.tree')
# Each gives a program, but for foldl, which gives its result
RECURSIONS = ('pure.type.of', 'pure.fold.of', 'pure.recr.of', 'pure.induct.program', 'pure.recur.program', 'pure.foldl')


@lru_cache(maxsize=1)
def shipped() -> dict[str, Graph]:
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prelude', 'machine', 'unique.chyp')
    return load(path).defs if os.path.exists(path) else {}        # a copy of byssus without lib/machine/: nothing is known


def named(g: Graph) -> set[str]:
    """The definitions that the boxes of a diagram call or quote."""
    found = set()
    for e in g.edges():
        label = str(g.edge_data(e).value)
        c = constant(label)
        found.add(str(c.name) if isinstance(c, Name) else label)
    return found


def as_shipped(name: str, defs: dict[str, Graph]) -> bool:
    """Is this definition the shipped one, and everything that it uses?"""
    if name not in shipped() or name not in defs:
        return False
    todo, seen = [name], {name}
    while todo:
        n = todo.pop()
        ours, theirs = shipped().get(n), defs.get(n)
        if ours is None and theirs is None:
            continue                       # a basic box
        if ours is None or theirs is None or find_iso(ours, theirs) is None:
            return False
        new = named(ours) - seen
        seen |= new
        todo += new
    return True


def known(defs: dict[str, Graph]) -> dict[str, Any]:
    """A code for each of these recursions and shapes that is the shipped one, which `Needs` in ends.py understands."""
    here = [n for n in RECURSIONS if n in defs]
    if not here:
        return {}
    shapes = frozenset(s for s in SHAPES if as_shipped(s, defs))
    return {n: ('recursion', (n, shapes)) for n in here if as_shipped(n, defs)}
