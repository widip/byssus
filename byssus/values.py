"""Values: integers, symbols (str), pairs (2-tuples) and names of definitions.

Programs are values too: `quote.f` is the pair ('mcall', Name f) or
('call', Name f), and specialized programs are larger trees of the same kind.
"""
from __future__ import annotations

from typing import Any


class Name:
    """The name of a definition. Never equal to the symbol of the same spelling."""
    __slots__ = ('name',)

    def __init__(self, name: str) -> None:
        self.name = name

    def __eq__(self, other: Any) -> bool:
        return isinstance(other, Name) and other.name == self.name

    def __hash__(self) -> int:
        return hash(('Name', self.name))

    def __repr__(self) -> str:
        return f'Name({self.name})'


def show_value(v: Any, limit: int = 4000) -> str:
    """Write a value as the chyp diagram that makes it: n.5, s.red, quote.f, or n.2 * n.3 ; cons
    for a pair. `inputs.read_inputs` reads it again, if every symbol in it is a name that chyp can read."""
    out: list[str] = []
    todo: list[Any] = [(v, False)]
    size = 0
    while todo:
        x, inside = todo.pop()
        if inside is None:
            text = x
        elif isinstance(x, tuple) and not (x[0] in ('call', 'mcall') and isinstance(x[1], Name)):
            open_, close = ('(', ')') if inside else ('', '')
            todo += [(' ; cons' + close, None), (x[1], True), (' * ', None), (x[0], True), (open_, None)]
            continue
        elif isinstance(x, tuple):
            text = 'quote.' + x[1].name
        elif isinstance(x, Name):                    # half of a quoted program
            text = f'(quote.{x.name} ; snd)' if inside else f'quote.{x.name} ; snd'
        elif isinstance(x, str):
            text = 's.' + x
        else:
            text = f'n.m{-x}' if x < 0 else f'n.{x}'
        out.append(text)
        size += len(text)
        if size > limit:
            return ''.join(out) + ' ...'
    return ''.join(out)


def show_inputs(values: list[Any], limit: int = 4000) -> str:
    """Several values as one diagram, beside each other."""
    shown = [show_value(v, limit) for v in values]
    return ' * '.join(f'({s})' if ' ' in s and len(shown) > 1 else s for s in shown)
