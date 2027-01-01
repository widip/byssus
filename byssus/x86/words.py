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
RULES = ('and_same', 'or_same', 'low64_sar64', 'wide_sign64', 'sign_top', 'or_zero_r', 'or_zero_l', 'xor_zero_low', 'sar_none')
FLAGS = ('x86_equal', 'x86_less', 'x86_below', 'x86_equal32', 'x86_less32', 'x86_below32')
TWICE = {'blsr_sub': 'sub_low_l', 'blsr_add': 'add_low_l', 'blsi_sub': 'sub_low_r', 'blsi_mul': 'mul_low_l'}      # and the cut in front of this too


class Words:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.low: dict[str, str] = {}                    # box -> the rule that its result has 64 bits
        self.flags: dict[str, str] = {}                  # a comparison -> the rule that its result has 8 bits
        for name, rule in optimizer.rules.items():
            left = [str(rule.lhs.edge_data(e).value) for e in topological(rule.lhs)]
            right = [str(rule.rhs.edge_data(e).value) for e in rule.rhs.edges()]
            if len(left) == 2 and left[1] == LOW and right == left[:1]:
                self.low[left[0]] = name
            if len(left) == 2 and left[1] == 'x86_zero8' and right == left[:1] and left[0] in FLAGS:
                self.flags[left[0]] = name
        late = [n for n in optimizer.late if n[:-2] in TWICE]
        self.bare = {n: Rule(g, g) for n in (*RULES, 'low_rem', *late) if n in optimizer.rules for g in [without_cut(optimizer.rules[n].lhs)]}

    def steps(self, g: Graph) -> Iterator[Try]:
        have = names(g)
        for name, bare in self.bare.items():
            if name == 'low_rem' or not names(bare.lhs) <= have:         # only where a remainder is compared with 0
                continue
            for m in match_rule(bare, g):
                e = next(iter(g.in_edges(m.vertex_map[bare.lhs.inputs()[0]])), None)
                if e is not None and (made := self.made(g, e)):
                    yield self.after(name, *made), (e, *m.edge_image)
                    return
                if up := self.o.copies(g, m.vertex_map[bare.lhs.inputs()[0]]):
                    e = next(iter(g.in_edges(g.source(up[0][0])[0])), None)
                    if e is not None and (box := str(g.edge_data(e).value)) in self.flags:
                        yield self.o.dup(box, len(g.source(e))), (up[0][0], e)       # `testq %rax, %rax` where %rax is used elsewhere too
                        return
        if {LOW, 'x86_high64'} <= have and 'low_high' in self.o.rules:
            yield from self.high(g)

        if 'x86_uhigh64' in have and 'uhigh_low_r' in self.o.rules:
            yield from self.signed(g)

        if LOW in have:
            yield from self.uncut(g)

    def uncut(self, g: Graph) -> Iterator[Try]:
        """Before a comparison, a cut of what has 64 bits already is dropped, also where the value is used elsewhere too.
        The other rules look for the cut."""
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != LOW or not any(str(g.edge_data(u).value) in FLAGS for u in g.out_edges(g.target(e)[0])):
                continue
            if place := self.above(g, g.source(e)[0]):
                made = self.made(g, place[0])
                assert made is not None
                yield self.drop_cut(*made, [int(g.target(c)[1] in g.source(d)) for c, d in zip(place[1:], (*place[2:], e))]), (*place, e)
                return

    def drop_cut(self, maker: str, known: list[str], drop: list[str], way: list[int]) -> str:
        """The rule for a cut after this box, where `way` says which output of each copy leads to it."""
        d = Diagram(known.count(''))
        wires = iter(d.inputs)
        v = d.box(maker, [d.box(k, [])[0] if k else next(wires) for k in known])[0]
        ends = []
        for side in way:
            pair = d.box('copy', [v], 2)
            ends.append(pair[1 - side])
            v = pair[side]
        dup = [self.o.dup(maker, len(known))] * len(way) if way else []
        return self.o.add_lemma('_'.join(['uncut', maker, *filter(None, known), *map(str, way)]), d.graph([*ends, *d.box(LOW, [v])]),
                                [*dup, *('-' + r for r in drop[1:]), *drop, *('-' + r for r in dup)])

    def signed(self, g: Graph) -> Iterator[Try]:
        """A known number of 64 bits is written with its sign, for a product that does not look at the sign too."""
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != 'x86_uhigh64':
                continue
            for i, v in enumerate(g.source(e)):
                label = self.o.label(g, v)
                known, c = self.o.const_value(label)
                if known and isinstance(c, int) and 2**63 <= c < 2**64:
                    d = Diagram(1)
                    ins = [d.inputs[0], d.box(label, [])[0]]
                    yield self.o.add_lemma(f'x86_uhigh64_{label}_{"lr"[i]}', d.graph(d.box('x86_uhigh64', ins if i else ins[::-1])),
                                           ['-uhigh_low_' + 'lr'[i], self.o.result_of(LOW, [c])]), (e, next(iter(g.in_edges(v))))
                    return

    def high(self, g: Graph) -> Iterator[Try]:
        """low_high where an input is a known number, or has 64 bits already."""
        for e in sorted(g.edges()):
            f = next(iter(g.in_edges(g.source(e)[0])), None) if str(g.edge_data(e).value) == LOW else None
            if f is None or str(g.edge_data(f).value) != 'x86_high64':
                continue
            wires: list[tuple[str, int]] = []                # what makes each input, and how many inputs it has
            cut: list[str] = []
            place = [e, f]
            for v in g.source(f):
                label = self.o.label(g, v)
                known, c = self.o.const_value(label)
                h = next(iter(g.in_edges(v)), None)
                if known and isinstance(c, int) and -2**63 <= c < 2**63:
                    cut.append(self.o.result_of(LOW, [c]))
                elif label in self.low:
                    cut.append(self.low[label])
                elif label != LOW:
                    break
                if h is None:
                    break
                wires.append((label, len(g.source(h))))
                place.append(h)
            if len(wires) == 2:
                d = Diagram(sum(n for _, n in wires))
                k = wires[0][1]
                ins = [d.box(b, ws)[0] for (b, _), ws in zip(wires, (d.inputs[:k], d.inputs[k:]))]
                yield self.o.add_lemma('_'.join(['low_high', *(b for b, _ in wires)]), d.graph(d.box(LOW, d.box('x86_high64', ins))),
                                       [*('-' + r for r in cut), 'low_high', *cut]), tuple(place)
                return

    def made(self, g: Graph, e: int) -> Optional[tuple[str, list[str], list[str]]]:
        """If the result of this box has 64 bits: the box, its known inputs, and the rules that drop a cut after it."""
        box, inputs = str(g.edge_data(e).value), [self.o.label(g, v) for v in g.source(e)]
        if box in self.low:
            return box, [''] * len(inputs), [self.low[box]]
        if box in self.flags and 'low64_zero8' in self.o.rules:
            d = Diagram(len(inputs))
            cut = self.o.add_lemma('low64_' + box, d.graph(d.box(LOW, d.box(box, d.inputs))), ['-' + self.flags[box], 'low64_zero8', self.flags[box]])
            return box, [''] * len(inputs), [cut]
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
        if name == 'wide_sign64':                        # only one of the two is cut
            way = ['-' + self.drop_cut(box, known, drop, [0]), name]
        if LOW in names(rule.rhs):
            way += drop
        return self.o.add_lemma(lemma, d.graph([wire[v] for v in bare.outputs()]), way)


    # --- a division of a value that has 64 bits already
    def above(self, g: Graph, v: int) -> Optional[tuple[int, ...]]:
        """The box that makes this value and the copy boxes on the way down, or None if it isn't known to have 64 bits."""
        copies = [c for c, _ in self.o.copies(g, v)]
        e = next(iter(g.in_edges(g.source(copies[0])[0] if copies else v)), None)
        made = None if e is None else self.made(g, e)
        if e is None or made is None or copies and any(made[1]):
            return None
        return e, *copies

    def divided(self, g: Graph, name: str, box: str, by: str, place: tuple[int, ...], is_0: bool = False) -> str:
        """The rule for a division, for what the box at place[0] gives. Where that is used elsewhere too, the box
        is written twice in between, and then once again."""
        made = self.made(g, place[0])
        assert made is not None
        maker, known, drop = made
        place = place[:-1] if is_0 else place
        way = [w for c, d in zip(place[1:], place[2:]) for w in [int(g.target(c)[1] in g.source(d))]]
        d = Diagram(known.count(''))
        wires = iter(d.inputs)
        v = d.box(maker, [d.box(k, [])[0] if k else next(wires) for k in known])[0]
        ends = []
        for side in way:
            pair = d.box('copy', [v], 2)
            ends.append(pair[1 - side])
            v = pair[side]
        dup = [self.o.dup(maker, len(known))] * len(way) if way else []
        lemma = '_'.join([name.removesuffix('_' + by), by, maker, *filter(None, known), *map(str, way)])
        last = d.box(box, [v, d.box(by, [])[0]])[0]
        if is_0:
            last = d.box('x86_equal', [last, d.box(self.o.const_label(0), [])[0]])[0]
        return self.o.add_lemma(lemma, d.graph([*ends, last]),
                                [*dup, *('-' + r for r in reversed(drop)), name, *drop, *('-' + r for r in dup)])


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
