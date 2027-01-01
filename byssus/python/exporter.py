"""Draws the programs of the translator as Chyp diagrams, function by function.

byssus itself does this in byssus/written.py, for whole programs that its supercompiler made.
"""
from __future__ import annotations

import re
from typing import Any, Optional

from ..diagram import Diagram, Unsupported, is_quote
from ..export import Function, Module, part
from ..kernel.graph import Graph
from ..needed import worked_out
from ..runtime import param_vars
from ..values import Name
from .letters import text


def called(key: Any) -> str:
    """the name of the definition that a function comes from. A program that was made has none"""
    return key[0].name if isinstance(key[0], Name) else 'made'


class Exporter:
    def __init__(self, prog: Any, name: str, ends: Any = 0) -> None:
        """prog is a value (rec . (definitions . entry)), as smix returns it. `ends` has 1 for the numbers of
        those functions that are known to end."""
        self.ends = ends
        self.erases = False
        self.name = name
        defs, self.entry = prog[1]
        self.table: dict[Any, Any] = {}
        while type(defs) is tuple:
            self.table[defs[0][0]] = defs[0][1]
            defs = defs[1]
        self.names: dict[Any, str] = {}
        self.module = Module(name)
        self.fresh = 0

    def run(self, entry_origin: tuple[Any, ...]) -> Module:
        params, (binds, result) = self.entry
        main = None
        if type(binds) is tuple and binds[1] == 0 and result == ('D', binds[0][0]) and binds[0][1][0] == 'call':
            target, shape = binds[0][1][1]
            inside: list[int] = param_vars(shape)
            if inside == param_vars(params) and len(param_vars(self.table[target][0])) == len(inside):
                main = target      # the entry only calls this function: let it be the entry
        todo = []
        if main is not None:
            self.names[main] = self.name
            todo.append(main)
        else:
            self.function(self.name, params, self.entry[1], entry_origin)
            todo = self.pending()
        done: set[Any] = set()
        while todo:
            for key in todo:
                done.add(key)
                ps, blk = self.table[key]
                self.function(self.names[key], ps, blk, ('call', called(key), ps))
            todo = [k for k in self.pending() if k not in done]
        return self.module

    def pending(self) -> list[Any]:
        have = {f.name for f in self.module.functions}
        return [k for k, n in self.names.items() if n not in have]

    def ref(self, key: Any) -> str:
        if key not in self.names:
            self.names[key] = f'{self.name}_{called(key).replace(".", "_")}_{len(self.names)}'
        return self.names[key]

    def function(self, name: str, params: Any, blk: Any, origin: Optional[tuple[Any, ...]]) -> None:
        vs = param_vars(params)
        d = Diagram(len(vs))
        slot = len(self.module.functions)
        f = Function(name, len(vs), Graph(), origin)
        self.module.functions.insert(slot, f)
        f.body = d.graph([self.block(d, blk, dict(zip(vs, d.inputs)))])

    def shape(self, d: Diagram, s: Any, env: dict[int, int]) -> int:
        if s[0] == 'S':
            return d.value(s[1])
        if s[0] == 'D':
            return env[s[1]]
        a = self.shape(d, s[1][0], env)
        return d.box('cons', [a, self.shape(d, s[1][1], env)])[0]

    def pair(self, d: Diagram, s: Any, env: dict[int, int]) -> list[int]:
        if s[0] == 'P':
            return [self.shape(d, s[1][0], env), self.shape(d, s[1][1], env)]
        if s[0] == 'S':
            a, b = s[1] if type(s[1]) is tuple else (0, 0)
            return [d.value(a), d.value(b)]
        w = env[s[1]]
        return [d.box('fst', [w])[0], d.box('snd', [w])[0]]

    def block(self, d: Diagram, blk: Any, env: dict[int, int]) -> int:
        for k, (tag, arg), used in worked_out(blk, self.ends)[0]:
            if tag == 'op':
                op, s = arg
                if op in ('fst', 'snd', 'pairp', 'body', 'dyn', 'stop'):
                    if op == 'body':
                        raise Unsupported('the specialized program looks up definitions while it runs')
                    ins = [self.shape(d, s, env)]
                elif op == 'checked':
                    raise Unsupported('the specialized program would use `checked`, which is for the start of a program')
                elif op == 'ite':
                    if s[0] != 'P':
                        raise Unsupported('ite on an unknown triple')
                    ins = [self.shape(d, s[1][0], env)] + self.pair(d, s[1][1], env)
                else:
                    ins = self.pair(d, s, env)
                env[k] = d.box(op, ins)[0]
            elif tag == 'call':
                key, s = arg
                args: list[int] = []
                self.arguments(d, self.table[key][0], s, env, args)
                env[k] = d.box(self.ref(key), args)[0]
            else:
                env[k] = self.choice(d, arg, env)
            if not used:
                self.erases = True
                d.stay.add(env[k])
        return self.shape(d, blk[1], env)

    def arguments(self, d: Diagram, ps: Any, s: Any, env: dict[int, int], out: list[int]) -> None:
        if ps[0] == 'D':
            out.append(self.shape(d, s, env))
        elif ps[0] == 'P':
            if s[0] != 'P' and type(s[1]) is not tuple:
                raise Unsupported('a call does not fit its function, which is a mistake of the supercompiler')
            a, b = s[1] if s[0] == 'P' else (('S', v) for v in s[1])      # a known pair, for a function that takes any
            self.arguments(d, ps[1][0], a, env, out)
            self.arguments(d, ps[1][1], b, env, out)

    def choice(self, d: Diagram, arg: Any, env: dict[int, int]) -> int:
        test, (yes, (no, (codes, shape))) = arg
        source = branch_source(codes[0], shape), branch_source(codes[1], shape)
        free = {k for blk in (yes, no) for k in worked_out(blk, self.ends)[1]}
        order: list[int] = []
        if source[0] and source[1]:
            expr_vars(source[0][1], order)
        if not (source[0] and source[1] and free <= set(order) <= set(env)):      # with `whole` a branch also does what waits for its answer
            source, order = (None, None), sorted(free)
        self.fresh += 1
        names = (f'{self.name}_then{self.fresh}', f'{self.name}_else{self.fresh}')
        self.module.choices.append(names)
        for name, blk, src in zip(names, (yes, no), source):
            inner = Diagram(1)
            f = Function(name, 1, Graph(), ('branch', src[0], src[1], order) if src else None)
            self.module.functions.append(f)
            wires = inner.unpack(inner.inputs[0], len(order))
            f.body = inner.graph([self.block(inner, blk, dict(zip(order, wires)))])
        code = d.box('ite', [self.shape(d, test, env)] + [d.box('quote.' + n, [])[0] for n in names])[0]
        return d.box('run', [code, d.pack([env[k] for k in order])])[0]


def branch_source(code: Any, shape: Any) -> Optional[tuple[str, Any]]:
    """The definition a branch calls and the argument it gets, if it is that simple."""
    path: Any = ('id', 0)
    if code[0] == 'seq':
        path, code = code[1]
    if code[0] not in ('call', 'mcall') or not is_quote(code):
        return None
    e = walk(path, shape)
    return None if e is None else (code[1].name, e)


def walk(c: Any, s: Any) -> Any:
    tag, arg = c
    if tag == 'id':
        return s
    if tag == 'const':
        return ('S', arg)
    if tag == 'seq':
        first = walk(arg[0], s)
        return None if first is None else walk(arg[1], first)
    if tag == 'op' and arg in ('fst', 'snd'):
        return part(s, arg)
    return None


def expr_vars(e: Any, out: list[int]) -> None:
    if e[0] == 'D':
        if e[1] not in out:
            out.append(e[1])
    elif e[0] == 'P':
        expr_vars(e[1][0], out)
        expr_vars(e[1][1], out)
    elif e[0] in ('fst', 'snd'):
        expr_vars(e[1], out)


# ------------------------------------------------------------ whole programs, as the translator gives them
PRIMS = ('fst', 'snd')


def is_letters(v):
    n = 0
    while type(v) is tuple:
        if type(v[0]) is not int or not 0 < v[0] < 256:
            return False
        v, n = v[1], n + 1
    return v == 0 and n > 0


def spelled(v):
    return int.from_bytes(text(v).encode(), 'little')


def boxes(v):
    """fst and snd are boxes of Chyp already."""
    if type(v) is not tuple:
        return v
    if v[0] == 'call' and type(v[1]) is tuple and is_letters(v[1][0]) and text(v[1][0]) in PRIMS:
        return ('op', (text(v[1][0]), boxes(v[1][1])))
    if v[0] == 'if' and v[1][1][1][1] == 0:
        t, (a, (b, _)) = v[1]
        return ('if', (boxes(t), (boxes(a), (boxes(b), ((('id', 0), ('id', 0)), ('S', 0))))))
    return (boxes(v[0]), boxes(v[1]))


class Writer(Exporter):
    def __init__(self, functions, prefix):
        super().__init__(('rec', (functions, 0)), '')
        self.prefix, self.loops = prefix, {}
        for key in reversed(self.table):          # the first loop that is made is the inner one
            if type(key[0]) is int:
                self.names[key] = prefix + text(key)
            else:
                n = self.loops[key[0]] = self.loops.get(key[0], 0) + 1
                self.names[key] = f'{prefix}{text(key[0])}.loop{n if n > 1 else ""}'

    def shape(self, d, s, env):
        if s[0] == 'S' and is_letters(s[1]) and s[1][1] != 0:
            return d.box('spell', [d.box(f'n.{spelled(s[1])}', [])[0]])[0]
        return super().shape(d, s, env)

    def write(self, key):
        """The function and the sides of its choices, as Chyp definitions."""
        self.module, self.name, self.fresh = Module(''), self.names[key], 0
        self.function(self.name, *self.table[key], None)
        return self.module.functions


def rename(t):
    return re.sub(r'_(then|else)(\d+)\b', r'.\1\2', t)
