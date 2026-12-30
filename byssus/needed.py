"""Which steps of a program have to run: those that make something that is needed later, and those that stay anyway.

`alive` says it for steps in a row, here and in prelude/compiler/users.chyp. The rest of this file is about the programs that smix makes,
and turns them into such steps. Used by the compiler (x86/native.py), the Python runtime, export.py and unread.py.
"""
from __future__ import annotations

from typing import Any, Iterator

from .backed import backed, items
from .unread import stays

FILE = 'prelude/compiler/users.chyp'
NAMES = (lambda v: v), items


def alive_here(steps: list[tuple[list[int], tuple[list[int], int]]], end: list[int]) -> list[int]:
    """For each step, 1 if something later or the end needs what it makes, or if it stays anyway. A step is
    (what it makes, (what it uses, 1 if it stays))."""
    need, found = set(end), []
    for made, (used, stays) in reversed(steps):
        found.append(int(stays or not need.isdisjoint(made)))
        if found[-1]:
            need.update(used)
    return found[::-1]


alive = backed(FILE, 'users.alive', NAMES)(alive_here)          # not used below: the runtime needs an answer before it can run Chyp


def listed(v: Any) -> Iterator[Any]:
    while type(v) is tuple:
        yield v[0]
        v = v[1]


def shape_vars(s: Any) -> list[int]:
    out: list[int] = []
    while s[0] == 'P':
        out += shape_vars(s[1][0])
        s = s[1][1]
    return out + [s[1]] if s[0] == 'D' else out


def uses(rhs: Any, ends: Any = 0) -> list[int]:
    """The variables that a step needs. A choice needs what its two sides need from outside."""
    tag, arg = rhs
    if tag == 'if':
        test, (yes, (no, _)) = arg
        return shape_vars(test) + worked_out(yes, ends)[1] + worked_out(no, ends)[1]
    return shape_vars(arg[1])


def worked_out(blk: Any, ends: Any = 0) -> tuple[list[tuple[int, Any, bool]], list[int]]:
    """The steps of a block that have to run, with whether something uses their result, and the variables it needs from outside."""
    binds, result = blk
    steps = list(listed(binds))[::-1]
    rows = [([k], (uses(rhs, ends), stays(rhs, ends))) for k, rhs in steps]
    end = shape_vars(result)
    kept = [(k, rhs, used) for (k, rhs), (_, (used, _)), needed in zip(steps, rows, alive_here(rows, end)) if needed]
    read = {n for _, _, used in kept for n in used}.union(end)
    return [(k, rhs, k in read) for k, rhs, _ in kept], sorted(read - {k for k, _, _ in kept})
