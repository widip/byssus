"""Proofs of the library that were checked before on this computer, and rules of it that held when they were tried, so that `optimize` and
`compile` don't do it again each time.

What is kept for a theorem is the rules that its steps name, and for a rule a hash of it, all under a hash of byssus itself and of its
whole library: any change to either forgets them all. `byssus check` never looks here, and forgetting them is safe: `~/.cache/byssus` can be deleted.
"""
from __future__ import annotations

import glob
import hashlib
import json
import os
from typing import Any, Callable

from .loader import LIBRARY, ProgramState, StepReport, check_imported, named
from .specialize import PRELUDE


def place() -> str:
    from .saved import HERE, cache, digest               # which needs check.py
    files = [f for kind in ('*.py', '*.chyp') for f in glob.glob(os.path.join(HERE, '**', kind), recursive=True)]
    return os.path.join(cache('proofs-of-the-library'), hashlib.sha256(digest(*sorted(files))).hexdigest())


class Proved:
    """The theorems of the library that hold, and the rules that each one names"""

    def __init__(self, st: ProgramState, ours: Callable[[str], bool]) -> None:
        self.st, self.ours = st, ours
        self.place = ''                                   # where it is kept, or nothing
        self.rests: dict[str, list[str]] = {}             # theorem -> the rules that its steps name
        self.held: set[str] = set()
        self.new: tuple[dict[str, list[str]], set[str]] = {}, set()
        # a program can have its own copy of the library, and may have changed it: then its proofs are about other rules
        for f, _ in st.imported:
            _, found, inside = f.rpartition(f'{os.sep}{LIBRARY}{os.sep}')
            if found and os.path.isfile(os.path.join(PRELUDE, inside)) and not ours(f):
                return
        self.place = place()
        rests, held = self.kept()
        self.rests, self.held = {n: names for n, names in rests.items() if n in st.where and ours(st.where[n][0])}, set(held)

    def kept(self) -> tuple[dict[str, list[str]], list[str]]:
        if not os.path.exists(self.place):
            return {}, []
        with open(self.place) as f:
            rests, held = json.load(f)
        return rests, held

    def check(self, theorems: list[str], ordinary: Callable[[str], bool]) -> list[StepReport]:
        """As `check_imported`. Those of the library that hold are kept, if there is nothing else to say about them."""
        out = check_imported(self.st, theorems)
        good = {r.name for r in out if r.ok} - {r.name for r in out if not r.ok}
        self.new[0].update({n: named(self.st, self.st.steps_of(n)) for n in theorems if n in good and self.place and self.ours(self.st.where[n][0]) and ordinary(n)})
        return out

    def did_hold(self, name: str, meaning: Any) -> bool:
        return mark(meaning) in self.held

    def holds(self, name: str, meaning: Any) -> None:
        if self.place and self.ours(self.st.where[name][0]) and mark(meaning) not in self.held:
            self.new[1].add(mark(meaning))

    def keep(self) -> None:
        if not any(self.new):
            return
        rests, held = self.kept()                         # with what another process found meanwhile
        os.makedirs(os.path.dirname(self.place), exist_ok=True)
        with open(f'{self.place}.{os.getpid()}', 'w') as f:
            json.dump([{**rests, **self.new[0]}, sorted({*held, *self.new[1]})], f)
        os.replace(f'{self.place}.{os.getpid()}', self.place)


def mark(meaning: Any) -> str:
    return hashlib.sha256(repr(meaning).encode()).hexdigest()
