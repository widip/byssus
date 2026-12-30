"""Rules that are only true for numbers of 64 bits, for values that have 64 bits.

Such a rule asks for x86_low64, the cut that makes any value a number of 64 bits: and_same says
x & x = x of an x that was cut. The result of x86_add64 has 64 bits, so the cut after it was
dropped (low_add). Here it is put back in front of the rule, as a lemma of three or four steps.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Iterator, Optional

from ..diagram import Diagram
from ..kernel.graph import Graph
from ..kernel.matcher import match_rule
from ..kernel.rule import Rule
from ..loader import topological

if TYPE_CHECKING:
    from ..rewriter import Try
    from .optimize import Optimizer

LOW = 'x86_low64'
RULES = ('and_same', 'or_same', 'low64_sar64', 'wide_sign64', 'sign_top', 'or_zero_r', 'or_zero_l')
TWICE = {'blsr_sub': 'sub_low_l', 'blsr_add': 'add_low_l', 'blsi_sub': 'sub_low_r', 'blsi_mul': 'mul_low_l'}      # and the cut in front of this too


class Words:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.low: dict[str, str] = {}                    # box -> the rule that its result has 64 bits
        for name, rule in optimizer.rules.items():
            left = [str(rule.lhs.edge_data(e).value) for e in topological(rule.lhs)]
            right = [str(rule.rhs.edge_data(e).value) for e in rule.rhs.edges()]
            if len(left) == 2 and left[1] == LOW and right == left[:1]:
                self.low[left[0]] = name
        late = [n for n in optimizer.late if n[:-2] in TWICE]
        self.bare = {n: Rule(g, g) for n in (*RULES, *late) if n in optimizer.rules for g in [without_cut(optimizer.rules[n].lhs)]}

    def steps(self, g: Graph) -> Iterator[Try]:
        have = names(g)
        for name, bare in self.bare.items():
            if not names(bare.lhs) <= have:
                continue
            for m in match_rule(bare, g):
                e = next(iter(g.in_edges(m.vertex_map[bare.lhs.inputs()[0]])), None)
                if e is not None and (made := self.made(g, e)):
                    yield self.after(name, *made), (e, *m.edge_image)
                    return

    def made(self, g: Graph, e: int) -> Optional[tuple[str, list[str], list[str]]]:
        """If the result of this box has 64 bits: the box, its known inputs, and the rules that drop a cut after it."""
        box, inputs = str(g.edge_data(e).value), [self.o.label(g, v) for v in g.source(e)]
        if box in self.low:
            return box, [''] * len(inputs), [self.low[box]]
        if box == 'x86_and' and 'and_short' in self.o.rules:
            known, c = self.o.const_value(inputs[1])
            if known and isinstance(c, int) and 0 <= c < 2**32:
                return box, ['', inputs[1]], ['and_short', self.o.result_of('x86_zero32', [c])]
        return None

    def after(self, name: str, box: str, known: list[str], drop: list[str]) -> str:
        """The rule for what this box gives, without the cut."""
        lemma = '_'.join([name, box, *filter(None, known)])
        bare = self.bare[name].lhs
        free = known.count('')
        d = Diagram(free + len(bare.inputs()) - 1)
        wires = d.inputs[:free]
        made = d.box(box, [d.box(k, [])[0] if k else wires.pop(0) for k in known])[0]
        wire = dict(zip(bare.inputs(), [made, *d.inputs[free:]]))
        for e in topological(bare):
            label, src = str(bare.edge_data(e).value), [wire[v] for v in bare.source(e)]
            wire.update(zip(bare.target(e), src * 2 if label == 'copy' else d.box(label, src)))
        rule = self.o.rules[name]
        way = ['-' + r for r in reversed(drop)] + (['low_copy'] if 'copy' in names(rule.lhs) else []) + ([TWICE[name[:-2]]] if name[:-2] in TWICE else []) + [name]
        if LOW in names(rule.rhs):
            way += drop
        return self.o.add_lemma(lemma, d.graph([wire[v] for v in bare.outputs()]), way)


def names(g: Graph) -> set[str]:
    return {str(g.edge_data(e).value) for e in g.edges()}


def without_cut(g: Graph) -> Graph:
    """The same without the cuts of the first input."""
    d = Diagram(len(g.inputs()))
    wire = dict(zip(g.inputs(), d.inputs))
    first = d.inputs[0]
    for e in topological(g):
        box, src = str(g.edge_data(e).value), [wire[v] for v in g.source(e)]
        if box == 'copy' or box == LOW and src[0] == first:
            wire.update({v: src[0] for v in g.target(e)})
        else:
            wire.update(zip(g.target(e), d.box(box, src, len(g.target(e)))))
    return d.graph([wire[v] for v in g.outputs()])
