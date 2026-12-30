"""Equal terms of an exclusive or, which cancel: x ^ (y ^ x) = y.

The rules are xor_same and those after it in x86/logical/optimize.chyp. They want the two terms next to each other, so
the steps here bring them together: first a box of its own for a result that is used elsewhere too, then another order.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Iterator, Optional

from ..diagram import Diagram
from ..kernel.graph import Graph
from ..loader import topological
from .alike import left_over
from .terms import join, pair

if TYPE_CHECKING:
    from .optimize import Optimizer
    from ..rewriter import Try

XOR, LOWS = 'x86_xor', {'x86_low64': '_low', 'x86_low32': '_low32'}
MOST = 64                       # terms of one exclusive or


class Xors:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.cuts: dict[tuple[str, int], tuple[str, str]] = {}      # an input that is cut anyway -> the rule that says so, and which cut
        for name, rule in optimizer.rules.items():
            left = [(str(rule.lhs.edge_data(e).value), e) for e in topological(rule.lhs)]
            if len(left) == 2 and left[0][0] in LOWS and [str(rule.rhs.edge_data(e).value) for e in rule.rhs.edges()] == [left[1][0]]:
                box, f = left[1]
                at = [i for i, v in enumerate(rule.lhs.source(f)) if v in rule.lhs.target(left[0][1])]
                if at and list(rule.lhs.inputs()) == [w for v in rule.lhs.source(f) for w in (rule.lhs.source(left[0][1]) if v in rule.lhs.target(left[0][1]) else [v])]:
                    self.cuts.setdefault((box, at[0]), (name, left[0][0]))

    def steps(self, g: Graph) -> Iterator[Try]:
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) == XOR and not self.inside(g, e) and (step := self.cancelled(g, e)):
                yield step
                return
        if self.o.widening:
            yield from self.zero(g)

    def zero(self, g: Graph) -> Iterator[Try]:
        """x ^ 0 = x is only true of an x that is cut, but it is enough if the box after it cuts it."""
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != XOR or self.o.label(g, g.source(e)[1]) != 'n.0':
                continue
            f = next(iter(g.out_edges(g.target(e)[0])), None)
            box = '' if f is None else str(g.edge_data(f).value)
            if f is None or box in LOWS or (at := (box, list(g.source(f)).index(g.target(e)[0]))) not in self.cuts:
                continue
            rule, low = self.cuts[at]
            d = Diagram(len(g.source(f)))
            ins = list(d.inputs)
            ins[at[1]] = d.box(XOR, [ins[at[1]], d.box('n.0', [])[0]])[0]
            bits = low.removeprefix('x86_low').removesuffix('64')
            yield (self.o.add_lemma(f'{box}_xor_zero_{at[1]}', d.graph(d.box(box, ins)),
                                    ['-' + rule, 'xor_low' + bits, self.o.result_of(low, [0]), 'xor_zero_low' + bits, rule]),
                   (e, f, next(iter(g.in_edges(g.source(e)[1])))))
            return

    def inside(self, g: Graph, e: int) -> bool:
        """Whether this is only a part of one other exclusive or."""
        f = next(iter(g.out_edges(g.target(e)[0])), None)
        return f is not None and str(g.edge_data(f).value) == XOR

    def key(self, g: Graph, v: int, cut: str = '') -> tuple[int, int | str]:
        """What the term is, as in alike.py, when the sum that it is in is cut to 64 bits or not."""
        known, c = self.o.const_value(self.o.choices.maker(g, v)[0])
        if known and isinstance(c, int):
            return 0, c
        box, f = self.o.choices.maker(g, v)
        if box in LOWS:
            cut, v = box, g.source(f)[0]
        return 1, f'{cut} {self.o.choices.origin(g, v)}'

    def cancelled(self, g: Graph, e: int) -> Optional[Try]:
        """The next step to make two terms cancel, or two numbers one."""
        nodes: list[int] = []
        shared: list[tuple[int, int]] = []           # a copy box, and the box that is used elsewhere too
        wires: list[int] = []
        cuts: list[str] = []                         # for a term of a result that is cut: which cut
        pushed: list[tuple[int, int]] = []           # a cut, and the box before it
        nested: list[tuple[int, int]] = []           # a box, and the one that makes its first input
        todo = [(e, '')]
        while todo:
            f, cut = todo.pop()
            nodes.append(f)
            if len(nodes) > MOST:
                return None
            below = []
            for i, v in enumerate(g.source(f)):
                box, h = self.o.choices.maker(g, v)
                w, inner = v, cut
                if box in LOWS and h is not None and cut in ('', box) and self.o.choices.maker(g, g.source(h)[0])[0] == XOR:
                    w, inner, low = g.source(h)[0], box, h               # xor_low moves the cut to the terms, once there is no copy in between
                    box, h = self.o.choices.maker(g, w)
                    if inner == 'x86_low32' and not self.o.copies(g, w):
                        pushed.append((low, h))
                if box != XOR or h is None:
                    wires.append(v)
                    cuts.append(cut)
                    continue
                if up := self.o.copies(g, w):
                    shared.append((up[0][0], h))
                elif i == 0:
                    nested.append((f, h))
                below.append((h, inner))
            todo += below[::-1]
        terms = [self.key(g, v, cut) for v, cut in zip(wires, cuts)]
        left = left_over(terms)
        if len(left) == len(terms):
            return None
        if shared:
            # what is used elsewhere stays, so the others have to be enough for what is left
            own = self.owned(g, e)
            if len(left) - 1 > own and not self.o.widening:
                return None
            copy, f = shared[0]
            return self.o.dup(XOR, 2), (copy, f)
        if pushed:
            return None if self.o.widening else ('xor_low32', pushed[0])
        if nested:
            return 'xor_assoc', nested[-1]
        first = [next(k for k, u in enumerate(terms) if u == t or not named and not u[0]) for t in terms for named in t[:1]]     # all numbers are alike
        two = pair(first)
        if not two:
            return None                              # only a 0, for xor_zero_low
        i, j = two
        how = join(len(terms) - 1, i, j, not terms[i][0])
        if how is None:
            return None                              # two numbers, which are worked out by themselves
        rule, places = how
        at = [nodes[k] for k in places]
        if rule != 'like':
            return '-' * (rule == 'sum64_assoc') + rule.replace('sum64', 'xor'), tuple(at)
        return self.same(g, wires[i], wires[j], at)

    def owned(self, g: Graph, e: int) -> int:
        """How many of the boxes are for this result alone."""
        count, todo = 0, [e]
        while todo:
            f = todo.pop()
            count += 1
            todo += [h for v in g.source(f) if (h := next(iter(g.in_edges(v)), None)) is not None and str(g.edge_data(h).value) == XOR]
        return count

    def same(self, g: Graph, a: int, b: int, at: list[int]) -> Try:
        """Two equal terms next to each other."""
        rest = '_r' if len(at) > 1 else ''
        cuts, kind = [], ''
        for v in (a, b):
            box, f = self.o.choices.maker(g, v)
            if box in LOWS:
                if up := self.o.copies(g, v):
                    return self.o.dup(box, 1), (up[0][0], f)
                cuts.append(f)
                kind = LOWS[box]
        if cuts:
            a, b = (g.source(f)[0] for f in cuts)
        if step := self.o.together(g, a, b):
            return step
        return f'xor_same{kind}{rest}', (*at, *cuts)
