"""Rules for what is written with several steps in C and is one instruction: x & (x - 1), x | 1 << k, ...

They are tried after the rules of x86/optimize.chyp, so that known numbers have been worked out by then. In a
diagram the two ends of a copy box have an order, which means nothing. The longer rules have several of
these boxes, so here the ends are turned around until the rule fits.
"""
from __future__ import annotations

from itertools import product
from typing import TYPE_CHECKING, Iterator

from ..kernel.graph import Graph
from ..kernel.matcher import match_rule
from ..kernel.rule import Rule
from ..loader import topological
from .words import names

if TYPE_CHECKING:
    from ..rewriter import Try
    from .optimize import Optimizer


class Idioms:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.turned: list[tuple[Graph, list[int]]] = []            # a left side with some copy boxes turned, and which
        for name in optimizer.late:
            left = optimizer.rules[name].lhs
            copies = [e for e in topological(left) if str(left.edge_data(e).value) == 'copy']
            if len(copies) > 1:
                for way in product((False, True), repeat=len(copies)):
                    if any(way):
                        self.turned.append(turn(left, [e for e, t in zip(copies, way) if t]))

    def steps(self, g: Graph) -> Iterator[Try]:
        yield from self.o.late
        have = names(g)
        for left, copies in self.turned:
            if names(left) <= have:
                for m in match_rule(Rule(left, left), g):
                    yield 'copy_comm', (m.edge_map[copies[0]],)
                    return


def turn(g: Graph, which: list[int]) -> tuple[Graph, list[int]]:
    """The same with the ends of these copy boxes turned around."""
    h = g.copy()
    for e in which:
        h.edge_data(e).t.reverse()
    return h, which
