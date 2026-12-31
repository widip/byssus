"""Write a specialized program out as a chyp file."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Optional

from . import finish, written
from .backed import as_list, items
from .diagram import Diagram, Unsupported, atom, is_quote
from .kernel.graph import Graph
from .values import Name


@dataclass
class Function:
    """One definition of the specialized program."""
    name: str
    inputs: int
    body: Graph
    # where it comes from, for the proof:
    #   ('call', source name, parameters)        a specialized call
    #   ('branch', source name, argument, vars)  one side of an unknown test
    origin: Optional[tuple[Any, ...]]


@dataclass
class Module:
    name: str
    functions: list[Function] = field(default_factory=list)
    choices: list[tuple[str, str]] = field(default_factory=list)   # branch pairs
    found: Any = 0                                                 # the definitions as written.py gives them

    def boxes(self) -> int:
        return sum(f.body.num_edges() for f in self.functions)

    def text(self, header: str, source: str = '') -> str:
        lines = ['# ' + h if h else '#' for h in header.splitlines()]
        text = bytes(items(written.text(self.found, as_list(self.name.encode())))).decode()
        if source and re.search(rf'^gen quote\.(?!{re.escape(self.name)}[ _])', text, re.M):         # a known input was a program, and its def is in the source
            lines.append(f'import {source}')
        return ''.join(l + '\n' for l in lines) + text


def exported(prog: Any, name: str, origin: tuple[Any, ...], drop: bool = False) -> Module:
    """The definitions for a program that smix made. What it works out and erases is only left out if that is known to end.
    With `drop`, inputs and parts of a state that nobody reads are left out too, if that makes the program smaller: Prover can't
    follow it."""
    why, found = finish.definitions(told_program(prog), int(drop))
    if why:
        raise Unsupported(WHY[why])
    return read(found, name, origin)


# ------------------------------------------------ to written.py and back
WHY = {'constant': 'a program is kept as part of a value, which has no chyp constant', 'body': 'the specialized program looks up definitions while it runs',
       'checked': 'the specialized program would use `checked`, which is for the start of a program', 'triple': 'ite on an unknown triple',
       'fit': 'a call does not fit its function, which is a mistake of the supercompiler'}


def told_value(v: Any) -> Any:
    if isinstance(v, (bool, Name)):
        return 'bad', v.name if isinstance(v, Name) else 0
    if is_quote(v):
        return 'quote', (v[0], v[1].name)
    if isinstance(v, tuple):
        spine = []
        while isinstance(v, tuple) and not is_quote(v):
            spine.append(told_value(v[0]))
            v = v[1]
        out = told_value(v)
        for a in reversed(spine):
            out = 'pair', (a, out)
        return out
    return v if isinstance(v, int) else ('symbol', v)


def value_told(v: Any) -> Any:
    if isinstance(v, int):
        return v
    what, x = v
    return (value_told(x[0]), value_told(x[1])) if what == 'pair' else (x[0], Name(x[1])) if what == 'quote' else Name(x) if what == 'bad' else x


def told_shape(s: Any) -> Any:
    return ('S', told_value(s[1])) if s[0] == 'S' else ('P', (told_shape(s[1][0]), told_shape(s[1][1]))) if s[0] == 'P' else s


def shape_told(e: Any) -> Any:
    """A shape or an expression (see `draw`)."""
    if e[0] == 'S':
        return 'S', value_told(e[1])
    return e if e[0] == 'D' else ('P', (shape_told(e[1][0]), shape_told(e[1][1]))) if e[0] == 'P' else (e[0], shape_told(e[1]))


def told_code(c: Any) -> Any:
    tag, arg = c
    if is_quote(c):
        return 'calls', arg.name
    if tag == 'seq':
        return tag, (told_code(arg[0]), told_code(arg[1]))
    return (tag, told_value(arg)) if tag == 'const' else (c if tag in ('id', 'op') else ('other', 0))


def told_block(blk: Any) -> Any:
    def step(rhs: Any) -> Any:
        tag, arg = rhs
        if tag == 'if':
            test, (yes, (no, (codes, shape))) = arg
            return tag, (told_shape(test), (told_block(yes), (told_block(no), ((told_code(codes[0]), told_code(codes[1])), told_shape(shape)))))
        return tag, ((0, arg[0][1]) if tag == 'call' else arg[0], told_shape(arg[1]))
    return as_list((k, step(rhs)) for k, rhs in items(blk[0])), told_shape(blk[1])


def told_program(prog: Any) -> Any:
    """prog is a value (rec . (definitions . entry)), as smix returns it."""
    defs, entry = prog[1]
    return (as_list(((key[0].name if isinstance(key[0], Name) else 0, key[1]), (told_shape(ps), told_block(blk))) for key, (ps, blk) in items(defs)),
            (told_shape(entry[0]), told_block(entry[1])))


def read(found: Any, name: str, entry_origin: tuple[Any, ...]) -> Module:
    """The definitions as diagrams, from what written.py gives."""
    def text(label: Any) -> str:
        if not isinstance(label, tuple):
            return str(label)
        what, x = label
        if what == 'value':
            return atom(value_told(x))
        if what == 'quoted':
            return 'quote.' + text(x)
        return name + ('' if what == 'own' else f'_{(x[0] or "made").replace(".", "_")}_{x[1]}' if what == 'called' else f'_{what}{x}')
    module = Module(name, found=found)
    for label, (count, (boxes, (result, (stay, origin)))) in items(found):
        d = Diagram(0)
        d.inputs = list(range(1, count + 1))
        d.boxes = [(text(l), items(ins), items(outs)) for l, (ins, outs) in items(boxes)]
        d.stay = set(items(stay))
        source: Optional[tuple[Any, ...]] = None
        if origin and origin[0] == 'entry':
            source = entry_origin
        elif origin and origin[0] == 'call':
            source = 'call', origin[1][1][0] or 'made', shape_told(origin[1][1][1])
        elif origin:
            of, (e, order) = origin[1]
            source = 'branch', of, shape_told(e), items(order)
        module.functions.append(Function(text(label), count, d.graph([result]), source))
        if label[0] == 'then':
            module.choices.append((text(label), text(('else', label[1]))))
    return module


def giving(v: Any, name: str) -> Module:
    """A definition that gives this value for any input."""
    return exported(('rec', (0, (('D', 0), (0, ('S', v))))), name, ('answer',))



# ------------------------------------------------ what a branch was applied to
# Expressions: shapes, plus ('fst', e) and ('snd', e) on unknown parts.

def part(s: Any, which: str) -> Any:
    i = 0 if which == 'fst' else 1
    if s[0] == 'P':
        return s[1][i]
    if s[0] == 'S':
        return ('S', s[1][i] if type(s[1]) is tuple else 0)
    return (which, s)


def draw(d: Diagram, e: Any, env: dict[int, int]) -> int:
    if e[0] == 'S':
        return d.value(e[1])
    if e[0] == 'D':
        return env[e[1]]
    if e[0] == 'P':
        a = draw(d, e[1][0], env)
        return d.box('cons', [a, draw(d, e[1][1], env)])[0]
    return d.box(e[0], [draw(d, e[1], env)])[0]
