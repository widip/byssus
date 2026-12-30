"""Functions of byssus that are written twice: in Python, and in a .chyp file of the prelude.

    @backed('prelude/compiler/numbers.chyp', 'numbers.signed')
    def signed(v: int, bits: int) -> int: ...the same in Python...

BYSSUS_BACKEND says which one runs, here and for `@chyp` in link.py: `python`, `chyp`, or `both`, which
raises Disagree where the answers differ. The tests run with `both`. When nothing is said, Python runs
here, which is quicker and needs no files, and chyp runs for `@chyp`.

Reading and running a .chyp file takes byssus itself, so whatever is called meanwhile runs in Python.
"""
from __future__ import annotations

import functools
import os
import threading
from contextlib import contextmanager
from typing import Any, Callable, Iterable, Iterator, Optional

Convert = tuple[Callable[[Any], Any], Callable[[Any], Any]]
BACKENDS = ('python', 'chyp', 'both')
ALL: list[Callable[..., Any]] = []             # the functions with @backed


class LinkError(Exception):
    """The Python function and the .chyp file do not fit together."""


class Disagree(Exception):
    """The Python function and the .chyp file give different answers."""


def _checked(name: Optional[str]) -> Optional[str]:
    if name not in (None, *BACKENDS):
        raise LinkError(f'a backend is one of {", ".join(BACKENDS)}, not {name}')
    return name


_chosen = _checked(os.environ.get('BYSSUS_BACKEND') or None)
_inside = threading.local()


def chosen(otherwise: str) -> str:
    return 'python' if getattr(_inside, 'one', False) else _chosen or otherwise


@contextmanager
def backend(name: str) -> Iterator[None]:
    """Which of the two runs from here on."""
    global _chosen
    old, _chosen = _chosen, _checked(name)
    try:
        yield
    finally:
        _chosen = old


def inside(fn: Callable[..., Any], *args: Any) -> Any:
    """Call this while one of the two is running: what it calls runs in Python, and is not compared again."""
    old = getattr(_inside, 'one', False)
    _inside.one = True
    try:
        return fn(*args)
    finally:
        _inside.one = old


def backed(path: str, definition: str, convert: Optional[Convert] = None) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """`convert` is for values that chyp does not have, as in link.py. The file is read at the first call that needs it."""
    def wrap(fn: Callable[..., Any]) -> Callable[..., Any]:
        made: list[Callable[..., Any]] = []

        def link() -> Callable[..., Any]:
            if not made:
                from .link import chyp
                made.append(inside(chyp(path, definition, convert), fn))
            return made[0]

        @functools.wraps(fn)
        def ask(*args: Any) -> Any:
            return fn(*args) if chosen('python') == 'python' else link()(*args)
        ask.link = link  # type: ignore[attr-defined]
        ALL.append(ask)
        return ask
    return wrap


def items(v: Any) -> list[Any]:
    """A list of chyp, which is made of pairs and ends in 0."""
    out = []
    while v:
        out.append(v[0])
        v = v[1]
    return out


def as_list(xs: Iterable[Any]) -> Any:
    """The other way."""
    out: Any = 0
    for x in reversed([*xs]):
        out = (x, out)
    return out
