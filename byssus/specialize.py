"""Specialize a definition by running the chyp supercompiler on it."""
from __future__ import annotations

import os
from typing import Any

from .export import Module, exported
from .loader import Loaded, load
from .runtime import Runtime, RunError
from .values import Name

PRELUDE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prelude')
PREFIX = 'supercompiler'


def with_supercompiler(prog: Loaded, whole: bool = False) -> Runtime:
    """A runtime for prog that can also run the supercompiler, under names of its own. `whole`: the one of turchin.chyp too."""
    file = 'supercompiler.chyp'
    tool = load(os.path.join(PRELUDE, file), PREFIX)
    if tool.errors:
        raise RunError(f'{file} is broken: {tool.errors[0]}')
    rt = Runtime(prog)
    rt.codes = {**tool.codes, **prog.codes}
    return rt


def specialize(rt: Runtime, name: str, known: list[Any], runs: bool = False, whole: bool = False, inside: bool = False) -> Any:
    """The program `name` with its first inputs known, as a value. With `runs`, suppose that it surely runs, and work
    out its calls. With `whole`, a call is followed together with what waits for it (turchin.chyp). With `inside`, the last input is
    a pair, and some of the known ones are first parts in it."""
    ins = len(rt.prog.defs[name].inputs())
    if not inside and not 0 < len(known) < ins + (ins == 1):
        raise RunError(f'{name} takes {ins} input(s); give between 1 and {max(ins - 1, 1)} known ones')
    code = rt.quotes[name]
    value = known[-1]
    for k in reversed(known[:-1]):
        value = (k, value)
    smix = 'smix.whole' if whole else 'smix.runs' if runs else 'smix'
    return rt.run_code(('call', Name(f'{PREFIX}.{smix}')), (nest(code, len(known)), value))


def nest(code: Any, n: int) -> Any:
    """smix knows the first half of a pair. For n known inputs (a . (b . rest)),
    regroup ((a . b) . rest) first."""
    if n == 1:
        return code
    fst, snd = ('op', 'fst'), ('op', 'snd')
    parts = []
    for i in range(n):
        c: Any = fst
        for _ in range(i):
            c = ('seq', (c, snd))
        parts.append(('seq', (c, fst)) if i < n - 1 else c)
    out: Any = snd
    for c in reversed(parts):
        out = ('fork', (c, out))
    return ('seq', (out, code))


def export(rt: Runtime, name: str, known: list[Any], out: str, runs: bool = False, whole: bool = False,
           inside: bool = False) -> Module:
    prog = specialize(rt, name, known, runs, whole, inside)
    params: Any = ('D', 0)
    for v in reversed(known):
        params = ('P', (('S', v), params))
    return exported(prog, out, ('call', name, params), drop=runs or whole)       # these two are tested, not proved, and so is `drop`
