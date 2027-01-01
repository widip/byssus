"""The Python runtime: compiles program bodies to Python functions and runs them."""
from __future__ import annotations

import hashlib
import re
import sys
import threading
from functools import partial
from typing import Any, Callable

from .loader import Kept, Loaded, Translator
from .needed import worked_out
from .values import Name
from .walk import Domain, drive


class RunError(Exception):
    """The program could not finish: too deep, too long, or a missing definition."""


class Stopped(Exception):
    """The box `stop` was reached; `checked` catches it."""


# ------------------------------------------------------------ operations (total)

def _num(v: Any) -> int:
    return v if type(v) is int else 0


def _div(a: Any, b: Any) -> int:
    b = _num(b)
    return _num(a) // b if b else 0


def _mod(a: Any, b: Any) -> int:
    b = _num(b)
    return _num(a) % b if b else 0


def _eq(a: Any, b: Any) -> int:
    # structural, without recursing along long lists
    while type(a) is tuple and type(b) is tuple:
        if a is b:
            return 1
        if not _eq(a[0], b[0]):
            return 0
        a, b = a[1], b[1]
    return 1 if type(a) is type(b) and a == b else 0


def _assoc(key: Any, lst: Any) -> Any:
    while type(lst) is tuple:
        e = lst[0]
        if type(e) is tuple and _eq(e[0], key):
            return e[1]
        lst = lst[1]
    return 0


def _shl(a: Any, b: Any) -> int:
    b = _num(b)
    return _num(a) << b if 0 <= b <= 65536 else 0


def _shr(a: Any, b: Any) -> int:
    return _num(a) >> max(_num(b), 0)


def _wrap(n: Any, a: Any) -> int:
    n = _num(n)
    if not 0 < n <= 65536:
        return 0
    half: int = 1 << n - 1
    return (_num(a) + half) % (2 * half) - half


def _range(where: Any) -> tuple[int, int]:
    a, size = where if type(where) is tuple else (0, 0)
    return _num(a), min(max(_num(size), 0), 8)


def _peek(where: Any, mem: Any) -> int:
    """The bytes there, the lowest first. A list that `poke` didn't make may say a byte twice: the first entry counts, as for `poke`."""
    at, size = where = _range(where)
    value, need = 0, (1 << 8 * size) - 1                    # the bits that no entry gave yet
    while need and type(mem) is tuple:
        e, mem = mem
        if type(e) is tuple:
            if e[0] == where and need + 1 == 1 << 8 * size:
                return _wrap(8 * size, _num(e[1]))
            a, n = _range(e[0])
            if a >= at + size or a + n <= at:
                continue
            here = ((1 << 8 * n) - 1) << 8 * (a - at) if a >= at else (1 << 8 * n) - 1 >> 8 * (at - a)
            here &= need
            if here:
                x = _num(e[1])
                value |= (x << 8 * (a - at) if a >= at else x >> 8 * (at - a)) & here
                need ^= here
    return _wrap(8 * size, value)


def _poke(what: Any, mem: Any) -> Any:
    """Memory is kept in one form: the 8-byte words at multiples of 8, sorted by address, and without zeros, which is
    what memory that was never written reads as. So equal contents are equal lists, however they were written."""
    where, v = what if type(what) is tuple else (0, 0)
    at, size = where = _range(where)
    if not size:
        return mem
    old = []
    words: dict[int, int] = {}
    while type(mem) is tuple:
        e, mem = mem
        if type(e) is tuple:
            old.append((_range(e[0]), _num(e[1])))
    for (a, n), x in [*reversed(old), (where, _num(v))]:            # the first entry for a place is the one that counts
        if n == 8 and not a % 8:
            words[a] = _wrap(64, x)
            continue
        for k in range(a, a + n):
            word, shift = k - k % 8, 8 * (k % 8)
            words[word] = _wrap(64, words.get(word, 0) & ~(255 << shift) | (x >> 8 * (k - a) & 255) << shift)
    result: Any = 0
    for a in sorted(words, reverse=True):
        if words[a]:
            result = (((a, 8), words[a]), result)
    return result


def _letters(v: Any) -> bytes:
    """The text of a symbol or of the name of a definition."""
    return v.encode() if type(v) is str else v.name.encode() if type(v) is Name else b''


def _symbyte(v: Any, i: Any) -> int:
    if type(v) is str and v.isascii():           # one byte for each letter, so a long symbol is not encoded again each time
        return ord(v[_num(i)]) if 0 <= _num(i) < len(v) else 0
    text = _letters(v)
    return text[_num(i)] if 0 <= _num(i) < len(text) else 0


MORE: dict[str, Callable[[Any, Any], Any]] = {
    'band': lambda a, b: _num(a) & _num(b), 'bor': lambda a, b: _num(a) | _num(b),
    'bxor': lambda a, b: _num(a) ^ _num(b), 'shl': _shl, 'shr': _shr, 'wrap': _wrap,
    'peek': _peek, 'poke': _poke, 'symbyte': _symbyte,
}

# templates over argument expressions; a and b are always simple Python names or literals
UNARY = {
    'fst': '({0}[0] if type({0}) is tuple else 0)',
    'snd': '({0}[1] if type({0}) is tuple else 0)',
    'pairp': '(1 if type({0}) is tuple else 0)',
    'body': '_body({0})', 'symsize': 'len(_letters({0}))',
    'dyn': '{0}', 'stop': '_stop({0})', 'checked': '_checked({0})',
}
BINARY = {
    'eq': '_eq({0}, {1})', 'lt': '(1 if _num({0}) < _num({1}) else 0)',
    'add': '(_num({0}) + _num({1}))', 'sub': '(_num({0}) - _num({1}))',
    'mul': '(_num({0}) * _num({1}))', 'div': '_div({0}, {1})', 'mod': '_mod({0}, {1})',
    'assoc': '_assoc({0}, {1})', 'run': '_run({0}, {1})',
    'pev': "('seq', (('fork', (('const', {1}), ('id', 0))), {0}))",
    'comp': "('seq', ({0}, {1}))",
    'band': '(_num({0}) & _num({1}))', 'bor': '(_num({0}) | _num({1}))', 'bxor': '(_num({0}) ^ _num({1}))',
    'shl': '_shl({0}, {1})', 'shr': '_shr({0}, {1})', 'wrap': '_wrap({0}, {1})',
    'symbyte': '_symbyte({0}, {1})', 'peek': '_peek({0}, {1})', 'poke': '_poke({0}, {1})',
}

CALLS = re.compile(r'\b(g\d+|r\d+|_run|_body|_stop|_checked)\(')
INLINE_LINES = 4000   # stop inlining branches into a function past this size
MAX_NEST = 60         # Python allows 100 levels of indentation


class Emitter(Domain):
    """Generates one Python function. Shapes known at compile time are
    ('v', python expression that is a name), ('k', constant) or ('p', a, b)."""

    def __init__(self, rt: 'Runtime', self_key: Any) -> None:
        self.rt = rt
        self.self_key = self_key
        self.lines: list[str] = []
        self.n = 0
        self.nest = 2
        self.seen: dict[Any, Any] = {}          # what was worked out on every way to here, so that it is not worked out again
        self.whole: set[str] = set()            # variables that are whole numbers
        self.asks: dict[str, str] = {}          # variables that say if another one is a pair
        self.pair_here: dict[str, bool] = {}    # what the tests on the way to here said about that

    def put(self, text: str) -> None:
        self.lines.append(' ' * self.nest + text)

    def var(self, expr: str) -> Any:
        self.n += 1
        self.put(f't{self.n} = {expr}')
        return ('v', f't{self.n}')

    def once(self, expr: str, args: list[Any], number: bool = False) -> Any:
        """A new variable for an operation without effects, or the one that has it already."""
        for a in args:
            e = self.expr(a)
            sure = a[0] == 'v' and a[1] in self.whole or a[0] == 'k' and type(a[1]) is int
            expr = expr.replace(f'_num({e})', e if sure else f'({e} if type({e}) is int else 0)')
        if expr in self.seen:
            return self.seen[expr]
        r = self.var(expr)
        if number:
            self.whole.add(r[1])
        if not any(a[0] == 'v' and a[1][0] == 'v' for a in args):          # v1, v2, ... of a made program can get new values
            self.seen[expr] = r
        return r

    def same(self, name: str, r: Any) -> None:
        """What is known of the variable `name`, which just got the value r. It may have had another one on another way through the program."""
        known = r[1] if r[0] == 'v' else None
        self.whole.discard(name)
        if known in self.whole or r[0] == 'k' and type(r[1]) is int:
            self.whole.add(name)
        self.asks.pop(name, None)
        if known in self.asks:
            self.asks[name] = self.asks[known]
        self.pair_here = {n: yes for n, yes in self.pair_here.items() if n != name}
        if known in self.pair_here or r[0] == 'p':
            self.pair_here[name] = self.pair_here.get(known, True) if known else True

    def forget(self, since: int) -> None:
        while len(self.seen) > since:
            self.seen.popitem()

    def expr(self, s: Any) -> str:
        if s[0] == 'v':
            return str(s[1])
        if s[0] == 'k':
            v = s[1]
            if type(v) is int:
                return str(v) if v >= 0 else f'({v})'
            return self.rt.const(v)
        # build long pairs without deep Python nesting
        depth, x = 0, s
        while x[0] == 'p':
            depth, x = depth + 1, x[2]
        if depth > 30:
            items = []
            while s[0] == 'p':
                items.append(self.expr(s[1]))
                s = s[2]
            t = str(self.var(self.expr(s))[1])
            for it in reversed(items):
                self.put(f'{t} = ({it}, {t})')
            return t
        return f'({self.expr(s[1])}, {self.expr(s[2])})'

    def name(self, s: Any) -> str:
        e = self.expr(s)
        return e if s[0] != 'p' else self.var(e)[1]

    def simple(self, s: Any) -> Any:
        """The same, as a variable or a constant."""
        return s if s[0] != 'p' else self.var(self.expr(s))

    # --- operations with whatever is known about the argument
    def prim(self, name: str, s: Any) -> Any:
        if s[0] == 'k':
            if name not in ('run', 'body', 'dyn', 'stop', 'checked'):
                return ('k', self.rt.op(name, s[1]))
        if name in ('fst', 'snd') and s[0] == 'p':
            return s[1] if name == 'fst' else s[2]
        if name == 'pairp' and s[0] == 'p':
            return ('k', 1)
        if name == 'dyn':
            return s
        if name in ('fst', 'snd', 'pairp') and s[0] == 'v' and (s[1] in self.pair_here or s[1] in self.whole):
            yes = self.pair_here.get(s[1], False) and s[1] not in self.whole
            if name == 'pairp' or not yes:
                return ('k', int(yes))
            return self.once(f'{s[1]}[{int(name == "snd")}]', [s])
        if name == 'ite':
            test, rest = self.prim('fst', s), self.prim('snd', s)
            x, y = self.prim('fst', rest), self.prim('snd', rest)
            if test[0] != 'v':
                return y if test == ('k', 0) else x
            return self.var(f'({self.name(x)} if {test[1]} != 0 else {self.name(y)})')
        if name in UNARY:
            if name in ('body', 'stop', 'checked'):
                return self.var(UNARY[name].format(self.name(s)))
            s = self.simple(s)
            r = self.once(UNARY[name].format(self.expr(s)), [s], name in ('pairp', 'symsize'))
            if name == 'pairp':
                self.asks[r[1]] = s[1]
            return r
        if name not in BINARY:
            return ('k', 0)
        if s[0] == 'p':
            a, b = s[1], s[2]
        else:
            a, b = self.prim('fst', s), self.prim('snd', s)
        if a[0] == b[0] == 'k' and name != 'run':
            return ('k', self.rt.op(name, (a[1], b[1])))
        if name == 'eq':
            # comparing with a number or symbol needs no structural walk
            for x, y in ((a, b), (b, a)):
                if x[0] == 'k' and type(x[1]) in (int, str):
                    if y[0] == 'p':
                        return ('k', 0)
                    return self.once(f'(1 if {self.expr(y)} == {self.expr(x)} else 0)', [y], True)
        if name == 'wrap' and a[0] == 'k' and type(a[1]) is int and 0 < a[1] <= 65536:
            half = 1 << a[1] - 1
            b = self.simple(b)
            return self.once(f'(((_num({self.expr(b)}) + {half}) & {2 * half - 1}) - {half})', [b], True)
        if name == 'run':
            return self.var(BINARY[name].format(self.name(a), self.name(b)))
        a, b = self.simple(a), self.simple(b)
        if name in ('div', 'mod') and b[0] == 'k' and type(b[1]) is int and b[1]:
            return self.once(f'(_num({self.expr(a)}) {"//" if name == "div" else "%"} {self.expr(b)})', [a, b], True)
        return self.once(BINARY[name].format(self.expr(a), self.expr(b)), [a, b], name not in ('assoc', 'pev', 'comp', 'poke'))

    # --- source bodies, as walk.py follows them
    def code(self, c: Any, s: Any, tail: bool) -> Any:
        """Emit code c on input s. In tail position, emit the return and give None."""
        return drive(self, c, s, tail)

    def inner(self, tail: bool) -> bool:
        return False

    def done(self, r: Any, tail: bool) -> Any:
        if not tail:
            return r
        self.put(f'return {self.expr(r)}')
        return None

    def const(self, k: Any) -> Any:
        return ('k', k)

    def pair(self, a: Any, b: Any) -> Any:
        return ('p', a, b)

    def truth(self, t: Any) -> bool | None:
        return None if t[0] == 'v' else t[0] == 'p' or not (type(t[1]) is int and t[1] == 0)

    def choose(self, t: Any, sides: Any, s: Any, tail: bool) -> Any:
        return self.choice(t, lambda tl: self.code(sides[0], s, tl), lambda tl: self.code(sides[1], s, tl), tail)

    def box(self, name: Any, s: Any, tail: bool) -> Any:
        return self.done(self.prim(name, s) if isinstance(name, str) else ('k', 0), tail)

    def enter(self, tag: str, name: Any, s: Any, tail: bool) -> Any:
        if not isinstance(name, Name):
            return self.done(('k', 0), tail)
        if name.name not in self.rt.codes:
            raise RunError(f'{name.name} has no definition')
        if tag == 'call' and len(self.lines) < INLINE_LINES and self.nest < MAX_NEST:
            if tail or s[0] != 'v' or s[1][0] == 'v':
                return self.code(self.rt.codes[name.name], s, tail)
            key = name.name, s[1]
            if key not in self.seen:
                start = len(self.lines)
                r = self.code(self.rt.codes[name.name], s, tail)
                if any(CALLS.search(line) for line in self.lines[start:]):
                    return r
                self.seen[key] = r
            return self.seen[key]
        if tail and name == self.self_key:
            self.put(f'x = {self.expr(s)}')
            self.put('continue')
            return None
        return self.call(self.rt.global_ref(name.name), [s], tail)

    def call(self, fn: str, args: list[Any], tail: bool) -> Any:
        text = f'{fn}({", ".join([self.expr(a) for a in args])})'
        if tail:
            self.put('return ' + text)
            return None
        return self.var(text)

    def choice(self, t: Any, yes: Callable[[bool], Any], no: Callable[[bool], Any], tail: bool) -> Any:
        self.put(f'if {t[1]}:' if t[1] in self.whole else f'if {t[1]} != 0:')
        since = len(self.seen)
        before, asked = self.pair_here, self.asks.get(t[1])
        said = [{**before, asked: answer} if asked else before for answer in (True, False)]
        if tail:
            self.nest += 1
            self.pair_here = said[0]
            yes(True)
            self.forget(since)
            self.nest -= 1
            self.pair_here = said[1]
            no(True)
            self.pair_here = before
            return None
        self.n += 1
        out = f't{self.n}'
        for i, side in enumerate((yes, no)):
            if i:
                self.put('else:')
            self.nest += 1
            self.pair_here = said[i]
            r = side(False)
            self.put(f'{out} = {self.expr(r)}')
            self.forget(since)
            self.nest -= 1
        self.pair_here = before
        return ('v', out)

    # --- residual blocks: ((k . rhs) ...) latest first, and a result shape
    def shape(self, s: Any) -> Any:
        tag, v = s
        if tag == 'S':
            return ('k', v)
        if tag == 'D':
            return ('v', f'v{v}')
        items = []
        while s[0] == 'P':
            items.append(self.shape(s[1][0]))
            s = s[1][1]
        r = self.shape(s)
        for a in reversed(items):
            r = ('p', a, r) if a[0] != 'k' or r[0] != 'k' else ('k', (a[1], r[1]))
        return r

    def block(self, blk: Any, tail: bool) -> Any:
        result = blk[1]
        kept, _ = worked_out(blk)
        for i, (k, (tag, arg), _) in enumerate(kept):
            last = tail and i == len(kept) - 1 and result == ('D', k)
            r: Any
            if tag == 'op':
                r = self.prim(arg[0], self.shape(arg[1]))
            elif tag == 'call':
                r = self.residual_call(arg[0], arg[1], last)
            else:
                test, (yes, (no, _)) = arg
                r = self.choice(self.shape(test), lambda tl: self.block(yes, tl),
                                lambda tl: self.block(no, tl), last)
            if r is None:
                return None
            self.put(f'v{k} = {self.expr(r)}')
            self.same(f'v{k}', r)
        r = self.shape(result)
        if tail:
            self.put(f'return {self.expr(r)}')
            return None
        return r

    def residual_call(self, name: Any, s: Any, tail: bool) -> Any:
        index, params = self.rt.current[name]
        args: list[Any] = []
        match_params(params, self.shape(s), args, self)
        if tail and name == self.self_key:
            values = [self.expr(a) for a in args]
            if values:
                mine = [f'v{k}' for k in param_vars(params)]
                self.put(f'{", ".join(mine)} = {", ".join(values)}')
            self.put('continue')
            return None
        return self.call(f'r{index}', args, tail)


def match_params(ps: Any, s: Any, out: list[Any], em: Emitter) -> None:
    while ps[0] == 'P':
        if s[0] == 'p':
            a, s = s[1], s[2]
        else:
            a, s = em.prim('fst', s), em.prim('snd', s)
        match_params(ps[1][0], a, out, em)
        ps = ps[1][1]
    if ps[0] == 'D':
        out.append(s)


def param_vars(ps: Any) -> list[int]:
    out: list[int] = []
    while ps[0] == 'P':
        out += param_vars(ps[1][0])
        ps = ps[1][1]
    if ps[0] == 'D':
        out.append(ps[1])
    return out


class Plain(Domain):
    """Values as they are: running a program."""

    def __init__(self, rt: 'Runtime') -> None:
        self.rt = rt

    def const(self, k: Any) -> Any:
        return k

    def pair(self, a: Any, b: Any) -> Any:
        return (a, b)

    def truth(self, t: Any) -> bool:
        return bool(t != 0)

    def box(self, name: Any, v: Any, ctx: Any) -> Any:
        return self.rt.op(name, v) if isinstance(name, str) else 0

    def enter(self, tag: str, name: Any, v: Any, ctx: Any) -> Any:
        if not isinstance(name, Name) or name.name not in self.rt.codes:
            return 0
        return self.rt.env[self.rt.global_ref(name.name)](v)

    def other(self, c: Any, v: Any, ctx: Any) -> Any:
        return self.rt.run_made(c, v) if type(c) is tuple and c[0] == 'rec' else 0


class Runtime:
    def __init__(self, prog: Loaded) -> None:
        self.prog = prog
        self.codes = prog.codes
        self.plain = Plain(self)
        if isinstance(prog, Kept):
            self.quotes = prog.quotes
        else:
            self.tr = Translator(prog)
            self.tr.kinds()
            self.quotes = {f: self.tr.quoted(f) for f in prog.codes}
        self.env: dict[str, Any] = {
            '_num': _num, '_div': _div, '_mod': _mod, '_eq': _eq, '_assoc': _assoc,
            '_shl': _shl, '_shr': _shr, '_wrap': _wrap, '_peek': _peek, '_poke': _poke, '_letters': _letters, '_symbyte': _symbyte,
            '_run': partial(drive, self.plain), '_body': self.body, '_stop': self.stop, '_checked': self.checked,
        }
        self.refs: dict[str, str] = {}
        self.consts: dict[Any, str] = {}
        self.programs: dict[int, tuple[Any, Callable[[Any], Any]]] = {}
        self.current: dict[Any, tuple[int, Any]] = {}

    # --- names in the generated code
    def const(self, v: Any) -> str:
        if isinstance(v, str):
            return repr(v)
        name = f'c{len(self.consts)}'
        self.consts[name] = name
        self.env[name] = v
        return name

    def global_ref(self, name: str) -> str:
        if name not in self.refs:
            ref = f'g{len(self.refs)}'
            self.refs[name] = ref

            def first_call(x: Any) -> Any:
                self.env[ref] = fn = self.compile_def(name)
                return fn(x)
            self.env[ref] = first_call
        return self.refs[name]

    def body(self, v: Any) -> Any:
        return self.codes.get(v.name, 0) if isinstance(v, Name) else 0

    def stop(self, trouble: Any) -> Any:
        raise Stopped(trouble)

    def checked(self, v: Any) -> Any:
        """(program . (input . world)) -> (trouble . (answer . world)); see process.chyp"""
        program, given = v if type(v) is tuple else (0, 0)
        try:
            return (0, self.run_code(program, given))
        except Stopped as e:
            return (e.args[0], (0, given[1] if type(given) is tuple else 0))

    def op(self, name: str, v: Any) -> Any:
        a, b = v if type(v) is tuple else (0, 0)
        if name == 'fst':
            return a
        if name == 'snd':
            return b
        if name == 'pairp':
            return 1 if type(v) is tuple else 0
        if name == 'symsize':
            return len(_letters(v))
        if name == 'dyn':
            return v
        if name == 'body':
            return self.body(v)
        if name == 'stop':
            return self.stop(v)
        if name == 'checked':
            return self.checked(v)
        if name == 'eq':
            return _eq(a, b) if type(v) is tuple else 1
        if name == 'lt':
            return 1 if _num(a) < _num(b) else 0
        if name == 'add':
            return _num(a) + _num(b)
        if name == 'sub':
            return _num(a) - _num(b)
        if name == 'mul':
            return _num(a) * _num(b)
        if name == 'div':
            return _div(a, b)
        if name == 'mod':
            return _mod(a, b)
        if name == 'assoc':
            return _assoc(a, b)
        if name in MORE:
            return MORE[name](a, b)
        if name == 'ite':
            x, y = b if type(b) is tuple else (0, 0)
            return y if type(a) is int and a == 0 else x
        if name == 'run':
            return self.run_code(a, b)
        if name == 'pev':
            return ('seq', (('fork', (('const', b), ('id', 0))), a))
        if name == 'comp':
            return ('seq', (a, b))
        return 0

    # --- compiling
    def compile_def(self, name: str) -> Callable[[Any], Any]:
        em = Emitter(self, Name(name))
        em.code(self.codes[name], ('v', 'x'), True)
        src = 'def _f(x):\n while True:\n' + '\n'.join(em.lines) + '\n'
        exec(compile(src, f'<chyp {name}>', 'exec'), self.env)
        fn: Callable[[Any], Any] = self.env.pop('_f')
        return fn

    def compile_program(self, prog: Any) -> Callable[[Any], Any]:
        """prog = (rec . (definitions . (parameters . block)))"""
        defs, entry = prog[1]
        table = []
        while type(defs) is tuple:
            table.append(defs[0])
            defs = defs[1]
        saved = self.current
        self.current = {name: (i, params) for i, (name, (params, _)) in enumerate(table)}
        parts = []
        try:
            for name, (params, blk) in table + [(None, entry)]:
                em = Emitter(self, name)
                em.block(blk, True)
                index = self.current[name][0] if name is not None else '_entry'
                args = ', '.join(f'v{k}' for k in param_vars(params))
                parts.append(f'def r{index}({args}):\n while True:\n' + '\n'.join(em.lines) + '\n')
        finally:
            self.current = saved
        scope = {k: v for k, v in self.env.items() if k[0] in '_c'}      # not a class of its own: Python looks up names in those much slower
        exec(compile('\n'.join(parts), '<specialized program>', 'exec'), scope)
        return scope['r_entry']  # type: ignore[no-any-return]

    # --- running programs held as data
    def run_code(self, c: Any, x: Any) -> Any:
        return drive(self.plain, c, x)

    def run_made(self, c: Any, x: Any) -> Any:
        """A program that the supercompiler made."""
        hit = self.programs.get(id(c))
        if hit is None or hit[0] is not c:
            try:
                hit = (c, self.compile_program(c))
            except (TypeError, ValueError, KeyError, IndexError):
                return 0   # not a program
            if len(self.programs) > 1000:
                self.programs.clear()
            self.programs[id(c)] = hit
        return hit[1](x)

    # --- entry points
    def call(self, name: str, args: list[Any]) -> Any:
        if name not in self.codes:
            raise RunError(f'{name} has no definition')
        want = len(self.prog.defs[name].inputs())
        if len(args) != want:
            raise RunError(f'{name} takes {want} input(s), got {len(args)}')
        x: Any = args[-1] if args else 0
        for a in reversed(args[:-1]):
            x = (a, x)
        return self.run_code(('call', Name(name)), x)


known_at_length: dict[Any, Any] = {}


def at_length(prog: Loaded, name: str, x: int) -> Any:
    """What a definition gives for one number, also after millions of steps. A `run` is a call of Python here, and not of C: Python has room for
    only a few thousand of those, one in another. It is a little slower. The compiler asks again each time that it starts over, so it is remembered,
    with the programs of all definitions that this one needs."""
    needs: dict[str, Any] = {}
    todo: list[Any] = [Name(name)]
    while todo:
        c = todo.pop()
        if type(c) is tuple:
            todo += c
        elif type(c) is Name and c.name in prog.codes and c.name not in needs:
            needs[c.name] = prog.codes[c.name]
            todo.append(needs[c.name])
    key = hashlib.sha256(repr((x, name, sorted(needs.items()))).encode()).digest()
    if key not in known_at_length:
        rt = Runtime(prog)
        rt.env['_run'] = lambda c, v: drive(rt.plain, c, v)
        known_at_length[key] = deeply(lambda: rt.call(name, [x]), depth=10_000_000)
    return known_at_length[key]


def deeply(fn: Callable[[], Any], stack_mb: int = 900, depth: int = 400_000) -> Any:
    """Run fn on a thread with room for deep recursion, turning overflow into RunError."""
    out: list[Any] = []

    def target() -> None:
        try:
            out.append((True, fn()))
        except RecursionError:
            out.append((False, RunError('the recursion is too deep; it probably never ends')))
        except BaseException as e:   # re-raised in the caller
            out.append((False, e))

    old_limit = sys.getrecursionlimit()
    old_size = threading.stack_size(stack_mb * 1024 * 1024)
    sys.setrecursionlimit(depth)
    try:
        t = threading.Thread(target=target, daemon=True)
        t.start()
        t.join()
    finally:
        threading.stack_size(old_size)
        sys.setrecursionlimit(old_limit)
    ok, value = out[0]
    if ok:
        return value
    raise value
