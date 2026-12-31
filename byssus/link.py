"""Use a definition from a .chyp file as a Python function, next to the same function in Python:

    @chyp('power.chyp')
    def power(n: int, x: int) -> int:
        return x**n if n > 0 else 1

    @chyp('power.chyp', 'power', n=5)      # specialized for n = 5 when defined
    def power5(n: int, x: int) -> int:
        return x**n

    power(5, 3) == power5(3) == 243

The chyp definition is what runs. The Python body says the same in another way, and tests compare
the two: with BYSSUS_BACKEND=both, or inside `with backend('both'):`, every call runs both and
raises Disagree where they differ. With BYSSUS_BACKEND=python only the Python body runs.
The functions of byssus itself use `backed` in backed.py, where Python runs unless something else is chosen.
"""
from __future__ import annotations

import functools
import hashlib
import inspect
import marshal
import os
from types import CodeType
from typing import Any, Callable, Optional

from .backed import Convert, Disagree, LinkError, chosen, inside
from . import ready
from .loader import Kept, Loaded, load
from .runtime import Runtime, _eq, deeply
from .specialize import PRELUDE, specialize, with_supercompiler
from .values import Name


def _alike(a: Any, b: Any) -> bool:
    """Equal, and 1 is not True, nor a list a tuple."""
    left = [(a, b)]              # not a recursion: a text is a list of thousands of pairs inside pairs
    while left:
        a, b = left.pop()
        if type(a) is not type(b):
            return False
        if isinstance(a, (list, tuple)):
            if len(a) != len(b):
                return False
            left += zip(a, b)
        elif not a == b:
            return False
    return True


@functools.lru_cache(maxsize=None)
def _load(path: str) -> Loaded:
    return deeply(lambda: inside(_own if path.startswith(OWN) else load, path))      # type: ignore[no-any-return]


OWN = os.path.join(os.path.realpath(PRELUDE), 'compiler', '')


def _own(path: str) -> Loaded:
    """A file of the compiler itself. It is read once, and then kept as programs."""
    where = ready.place('own', path[len(OWN):], library=True)
    found = ready.get(where)
    if not found:
        prog = load(path)
        if prog.errors:
            return prog
        found = prog.codes, Runtime(prog).quotes, {n: len(g.inputs()) for n, g in prog.defs.items()}
        if ready.using:                          # draw.py reads files in another way meanwhile
            ready.put(where, found)
    return Kept(path, *found)


@functools.lru_cache(maxsize=None)
def _runtime(path: str, tools: bool) -> Runtime:
    rt: Runtime = deeply(lambda: inside(with_supercompiler if tools else Runtime, _load(path)))
    return rt


def _plain() -> None: ...


def _documented() -> None:
    """Has a docstring."""


def _is_stub(fn: Callable[..., Any]) -> bool:
    code: CodeType = fn.__code__
    return (code.co_code in (_plain.__code__.co_code, _documented.__code__.co_code)
            and all(c is None or c == fn.__doc__ for c in code.co_consts))


def to_chyp(v: Any) -> Any:
    """Integers, symbols (str), pairs (2-tuples) and lists, which end in 0."""
    if isinstance(v, bool):
        return int(v)
    if type(v) in (int, str) or isinstance(v, Name):
        return v
    if type(v) is tuple and len(v) == 2:
        # along the second half without recursion, so that long lists work
        heads = []
        while type(v) is tuple and len(v) == 2:
            heads.append(to_chyp(v[0]))
            v = v[1]
        out = to_chyp(v)
    elif type(v) is list:
        heads, out = [to_chyp(i) for i in v], 0
    else:
        raise TypeError(f'chyp programs take integers, strings, pairs and lists, not {v!r:.80}')
    for h in reversed(heads):
        out = (h, out)
    return out


def chyp(path: str, definition: Optional[str] = None, convert: Optional[Convert] = None, /, **known: Any) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Back a Python function by a definition of the .chyp file at `path`,
    which is relative to the Python file. The definition has the function's name
    unless given. `known` fixes the first parameters and specializes for them.
    `convert` is for values that chyp does not have: what to do with each argument
    on the way there, and with the answer on the way back.

    The file is read once per process. Proofs are not checked here: use
    `byssus check`."""

    def link(fn: Callable[..., Any]) -> Callable[..., Any]:
        name = definition or fn.__name__
        where = fn.__code__.co_filename
        base = os.path.dirname(os.path.abspath(where)) if os.path.exists(where) else os.getcwd()
        full = os.path.realpath(os.path.join(base, path))
        if not os.path.isfile(full):
            raise LinkError(f'{fn.__name__}: there is no file {full}')
        if _is_stub(fn):
            raise LinkError(f'{fn.__name__}: write the body in Python too, so that tests can compare it with {path}')
        prog = _load(full)
        if prog.errors:
            raise LinkError(f'{full}: {prog.errors[0]}')
        if name not in prog.defs:
            raise LinkError(f'{path} does not define {name}')
        sig = inspect.signature(fn)
        params = list(sig.parameters.values())
        if any(p.kind not in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD) for p in params):
            raise LinkError(f'{fn.__name__}: only plain parameters can be linked')
        want = len(prog.defs[name].inputs())
        if len(params) != want:
            raise LinkError(f'{fn.__name__} has {len(params)} parameter(s), but {name} in {path} takes {want}')
        if set(known) != {p.name for p in params[:len(known)]}:
            raise LinkError(f'{fn.__name__}: only the first parameters can be fixed')
        if known and len(known) == len(params):
            raise LinkError(f'{fn.__name__}: leave at least one parameter open')

        rt = _runtime(full, bool(known))
        code: Any = ('call', Name(name))
        if known:
            values = [to_chyp(known[p.name]) for p in params[:len(known)]]
            code = deeply(lambda: inside(specialize, rt, name, values))
        sig = sig.replace(parameters=params[len(known):])
        count = len(params) - len(known)

        def run(args: tuple[Any, ...]) -> Any:
            given = [to_chyp(convert[0](a) if convert else a) for a in args]
            x: Any = given.pop() if given else 0
            for a in reversed(given):
                x = (a, x)
            try:
                return inside(rt.run_code, code, x)
            except RecursionError:
                # programs have no side effects, so start again with a larger stack
                return deeply(lambda: inside(rt.run_code, code, x))

        first = tuple(known[p.name] for p in params[:len(known)])
        compared: set[bytes] = set()        # inputs on which the two have given the same

        def python(args: tuple[Any, ...]) -> Any:
            try:
                return inside(fn, *first, *args)
            except RecursionError:
                return deeply(lambda: inside(fn, *first, *args))

        @functools.wraps(fn)
        def linked(*args: Any, **kwargs: Any) -> Any:
            if kwargs or len(args) != count:
                bound = sig.bind(*args, **kwargs)
                bound.apply_defaults()
                args = bound.args
            which = chosen('chyp')
            if which == 'python':
                return python(args)
            mark = b''
            if which == 'both':
                try:
                    mark = hashlib.blake2b(marshal.dumps(args, 2), digest_size=16).digest()
                except ValueError:                   # something that is not a number, a text or made of these
                    pass
                if mark in compared:
                    return python(args)
            answer = run(args)
            if convert:
                answer = convert[1](answer)
            if which == 'both':
                other = python(args)
                if not (_alike(answer, other) if convert else _eq(answer, to_chyp(other))):
                    raise Disagree(f'{fn.__name__}{args!r:.500}: {path} gives {answer!r:.500}, and Python {other!r:.500}')
                if mark:
                    compared.add(mark)
            return answer

        del linked.__wrapped__
        linked.__signature__ = sig  # type: ignore[attr-defined]
        return linked
    return link
