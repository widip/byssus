"""What a function is given, written as a chyp diagram in front of it.

`n.5 * id` is a known first argument and an unknown second one. `id * id * n.32 ; x86_places` are two pointers to 32 bytes
that have none in common, and `x86_apart` is a pointer that leads away from the function's own stack. Each output wire is
one argument, and arguments that are not mentioned at the end may be anything.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Union

from ..files import Problem
from ..kernel.graph import Graph
from ..kernel.state import State
from ..loader import constant
from ..prove import ProofFailed
from .said import Apart
from .wires import read

PLACES = {'x86_places': 2, 'x86_places3': 3}


@dataclass
class Given:
    known: list[Any] = field(default_factory=list)         # the first arguments
    pointers: list[int] = field(default_factory=list)      # these arguments, from 1, lead away from the stack
    apart: list[Apart] = field(default_factory=list)       # and these also away from each other


BOXES = {'x86_apart': (1, 1), **{b: (n + 1, n) for b, n in PLACES.items()}}


def read_given(texts: list[Union[str, int]]) -> Given:
    """These diagrams, beside each other. A bare number is a known argument too."""
    out = Given()
    count = 0
    for text in texts:
        if isinstance(text, int) or re.fullmatch(r'-?[0-9]+', text.strip()):
            values: list[Any] = [int(text)]
        else:
            values = arguments(text, count, out)
        for v in values:
            count += 1
            if v is None:
                continue
            if len(out.known) != count - 1:
                raise Problem(f'argument {count} is known, but one before it is not. Only the first arguments can be known')
            out.known.append(v)
    return out


def arguments(text: str, before: int, out: Given) -> list[Any]:
    """What each output wire is: a number, or None for something that is not known."""
    state = State()
    try:
        g = read(state, text, BOXES)
    except (ProofFailed, ValueError) as e:
        raise Problem(f'cannot read {text!r} as a chyp diagram of the arguments: {e}') from None
    found: list[Any] = []
    said: dict[int, list[int]] = {}
    for k, v in enumerate(g.outputs()):
        arg = before + k + 1
        e = next(iter(g.in_edges(v)), None)
        if e is None:
            straight(g, v, len([x for x in found if x is None]), text)
            found.append(None)
            continue
        box = str(g.edge_data(e).value)
        number = constant(box)
        if isinstance(number, int):
            found.append(number)
        elif box in BOXES and number is None:
            side = list(g.target(e)).index(v)
            straight(g, g.source(e)[side], len([x for x in found if x is None]), text)
            found.append(None)
            out.pointers.append(arg)
            if box in PLACES:
                said.setdefault(e, []).append(arg)
                if side == PLACES[box] - 1:
                    size = next((constant(str(g.edge_data(f).value)) for f in g.in_edges(g.source(e)[-1])), None)
                    if not isinstance(size, int) or not 0 < size < 2**60 or len(said[e]) != PLACES[box]:
                        raise Problem(f'{box} takes {PLACES[box]} arguments in their order and a known number of bytes: {text}')
                    out.apart.append(Apart(tuple(said[e]), size))
        else:
            raise Problem(f'{box} is not supported in front of a function yet. Write numbers, id, x86_apart, x86_places or x86_places3')
    return found


def straight(g: Graph, v: int, k: int, text: str) -> None:
    if v not in g.inputs() or g.inputs().index(v) != k:
        raise Problem(f'the arguments have to stay in their order: {text}')
