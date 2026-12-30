"""Inputs written as chyp diagrams.

An input is a diagram without input wires, in chyp's own syntax: `n.5`, `s.red`,
`quote.f`, `n.2 * n.3 ; cons`, or anything else that can be made of the boxes and
definitions of the program. Each of its output wires is one input. The constants
need no `gen` here, nor do the operations. `values.show_value` writes a value as
such a diagram.
"""
from __future__ import annotations

import re
from typing import Any

from lark import UnexpectedInput

from .kernel import parser as kparser
from .kernel.graph import gen
from .kernel.state import State
from .loader import PRIMS, ProgramError, constant
from .runtime import Runtime

IDENT = re.compile(r'[A-Za-z_][\w.]*', re.ASCII)
HERE = '(an input)'       # a name that no definition can have


class InputError(Exception):
    """What was given as an input is no diagram, or needs inputs itself."""


def hint(text: str) -> str:
    """What to write in place of a bare number, symbol or 'program."""
    t = text.strip()
    if re.fullmatch(r'-?[0-9]+', t):
        return f'the number {t} is written {"n.m" + t[1:] if t[0] == "-" else "n." + t}'
    if t[:1] == "'" and IDENT.fullmatch(t[1:]):
        return f'the program {t[1:]} is written quote.{t[1:]}'
    if IDENT.fullmatch(t):
        return f'the symbol {t} is written s.{t}'
    return 'inputs are chyp diagrams, such as n.5, s.red, quote.f, or n.2 * n.3 ; cons for a pair'


def short(text: str) -> str:
    return text if len(text) <= 80 else text[:80] + ' ...'


def read_inputs(rt: Runtime, text: str) -> list[Any]:
    """The values on the output wires of a diagram. Call it inside `deeply`, since it runs the diagram."""
    try:
        statements = kparser.GRAMMAR.parse('let x = ' + text).children
    except UnexpectedInput:
        statements = []
    if len(statements) != 1:
        raise InputError(f'cannot read {short(text)!r} as a chyp diagram: {hint(text)}')
    st = State()
    st.graphs = dict(rt.prog.state.graphs)
    for name in IDENT.findall(text):
        if name not in st.graphs and (name in PRIMS or constant(name) is not None):
            ins, outs = PRIMS.get(name, (0, 1))
            st.graphs[name] = gen(name, [(None, 1)] * ins, [(None, 1)] * outs)
    graph = st.transform(statements[0].children[1])       # type: ignore[union-attr]
    if st.errors or graph is None:
        why = st.errors[0][2] if st.errors else 'it is no diagram'
        raise InputError(f'{short(text)}: {why}' + (f' ({hint(text)})' if IDENT.fullmatch(text.strip()) else ''))
    if graph.inputs():
        raise InputError(f'{short(text)} takes {len(graph.inputs())} input(s) itself; an input is a diagram without input wires')
    rt.tr.comp_branch.setdefault(HERE, -1)                # it is in no recursion
    try:
        code = rt.tr.translate(HERE, graph)
    except ProgramError as e:
        raise InputError(f'{short(text)}: {e}') from None
    value, values = rt.run_code(code, 0), []
    for _ in graph.outputs()[1:]:
        first, value = value
        values.append(first)
    return [*values, value] if graph.outputs() else []


def read_all(rt: Runtime, texts: list[str]) -> list[Any]:
    """Several diagrams, beside each other."""
    return [v for t in texts for v in read_inputs(rt, t)]
