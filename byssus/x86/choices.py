"""Choices that are made already, and choices that are the smaller or the larger of two numbers.

The rules are in x86/flags/choices.chyp. chyp's matcher sees two copies of a value as one only when they
come from one copy box, so the steps here first bring the copies together that a rule is about.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Iterator, Optional, Union

from ..diagram import Diagram
from ..kernel.graph import Graph
from .decide import CUTS, PICKS, picks, turns
from .sums import tree

if TYPE_CHECKING:
    from .optimize import Optimizer
    from ..rewriter import Try

CHOOSE = 'x86_choose'
TESTS = ('x86_equal', 'x86_less', 'x86_below', 'x86_equal32', 'x86_less32', 'x86_below32', 'x86_and', 'x86_not')
Wire = Union[int, str]          # a value before any copying, or a constant


class Choices:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer

    def maker(self, g: Graph, v: int) -> tuple[str, int]:
        """The box that makes a value, before any copying."""
        up = self.o.copies(g, v)
        e = next(iter(g.in_edges(g.source(up[0][0])[0] if up else v)), None)
        return ('', -1) if e is None else (str(g.edge_data(e).value), e)

    def origin(self, g: Graph, v: int) -> Wire:
        box, _ = self.maker(g, v)
        if self.o.const_value(box)[0]:
            return box
        up = self.o.copies(g, v)
        return g.source(up[0][0])[0] if up else v

    def steps(self, g: Graph) -> Iterator[Try]:
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if (box in (CHOOSE, 'ite') or box == 'x86_not' and self.o.widening) and (step := self.turned(g, e)):
                yield step
                return
            if box in ('x86_and', 'x86_or') and (step := self.itself(g, e)):
                yield step
                return
            if box == CHOOSE and (step := self.same(g, e) or self.again(g, e) or self.smaller(g, e)):
                yield step
                return

    def itself(self, g: Graph, e: int) -> Optional[Try]:
        """A value and itself, where ranges.py made it twice: make it once, for and_same."""
        one, two = [next(iter(g.in_edges(v)), None) for v in g.source(e)]
        if one is None or two is None or one == two or not g.source(one):
            return None
        boxes = {str(g.edge_data(f).value) for f in (one, two)}
        if len(boxes) > 1 or boxes & {'copy', 'x86_low64'}:           # low_copy moves a cut behind the copy
            return None
        return self.once(g, one, two)

    def turned(self, g: Graph, e: int) -> Optional[Try]:
        """5 < x is not x < 6, and `cmpq` wants the number last."""
        f = next(iter(g.in_edges(g.source(e)[0])), None)
        box = '' if f is None else str(g.edge_data(f).value)
        if f is None or box not in ('x86_less', 'x86_below'):
            return None
        c, other = [tree(g, v, self.o.number_in, 0) for v in g.source(f)]
        alike = {self.origin(g, v) for v in g.source(e)[1:]} == {self.origin(g, v) for v in g.source(f)}
        if not turns(box, c, other, alike):
            return None
        label = self.o.const_label(c)
        d = Diagram(1)
        start = d.graph(d.box(box, [d.box(label, [])[0], d.inputs[0]]))
        rule = box[len('x86_'):] + '_turn'
        return self.o.folded(f'{rule}_{label}', start, [rule], []), (f,)

    def same(self, g: Graph, e: int) -> Optional[Try]:
        """test ? a : a"""
        _, a, b = g.source(e)
        one = self.origin(g, a)
        if one != self.origin(g, b):
            return None
        if isinstance(one, str):
            d = Diagram(1)
            w = d.box(CHOOSE, [d.inputs[0], *(d.box(one, [])[0] for _ in range(2))])
            return self.o.add_lemma(f'choose_same_{one}', d.graph(w), ['-' + self.o.dup(one, 0), 'choose_same'])
        return self.o.together(g, a, b) or ('choose_same', (e, self.o.copies(g, a)[-1][0]))

    def again(self, g: Graph, e: int) -> Optional[Try]:
        """test ? (test ? a : b) : c"""
        for v, rule in zip(g.source(e)[1:], ('choose_then_then', 'choose_else_else')):
            box, f = self.maker(g, v)
            if box != CHOOSE:
                continue
            p, q = g.source(e)[0], g.source(f)[0]
            step: Optional[Try]
            if self.origin(g, p) == self.origin(g, q):
                step = None
            elif (test := self.maker(g, p))[0] in TESTS and test[0] == self.maker(g, q)[0]:
                step = self.once(g, test[1], self.maker(g, q)[1])
                if step is None:
                    continue                         # another test
                return step
            else:
                continue
            if up := self.o.copies(g, v):            # the inner choice is used elsewhere too
                return self.o.dup(CHOOSE, 3), (up[0][0], f)
            return self.o.together(g, p, q) or (rule, (e, f))
        return None

    def once(self, g: Graph, e: int, f: int) -> Optional[Try]:
        """The next step to do two tests of the same values in one box, or None if they are not the same.
        If the values are cuts of the same ones, those are made once first."""
        box = str(g.edge_data(e).value)
        pairs = list(zip(g.source(e), g.source(f)))
        origins = [self.origin(g, a) for a, _ in pairs]
        low = []                       # which of them are the low 64 bits of the same value: low_copy keeps those apart
        for i, ((a, b), o) in enumerate(zip(pairs, origins)):
            low.append(o != self.origin(g, b))
            if low[i]:
                (one, x), (two, y) = self.maker(g, a), self.maker(g, b)
                if one != two or one not in ('x86_low64', *CUTS):
                    return None
                if one != 'x86_low64':
                    return self.once(g, x, y)
                o = self.origin(g, g.source(x)[0])
                if not isinstance(o, int) or o != self.origin(g, g.source(y)[0]):
                    return None
                origins[i], pairs[i] = o, (g.source(x)[0], g.source(y)[0])
        for (a, b), o in zip(pairs, origins):
            if isinstance(o, int) and (step := self.o.together(g, a, b)):
                return step
        labels = [o if isinstance(o, str) else '' for o in origins]
        d = Diagram(labels.count(''))
        wires = list(d.inputs)
        args = [d.box(l, [])[0] if l else wires.pop(0) for l in labels]
        both = [d.box(box, [d.box(l, [])[0] if l else d.box('x86_low64', [w])[0] if cut else w for l, w, cut in zip(labels, args, low)])[0]
                for _ in range(2)]
        name = '_'.join(['once', box, *(l or ('low' if cut else 'x') for l, cut in zip(labels, low))])
        way = ['-' + self.o.dup(l, 0) for l in labels if l] + ['-low_copy'] * sum(low)
        return self.o.add_lemma(name, d.graph(both), [*way, '-' + self.o.dup(box, len(labels))]), (e, f)

    def smaller(self, g: Graph, e: int) -> Optional[Try]:
        """x < y ? x : y, and the like"""
        p, *arms = g.source(e)
        box, f = self.maker(g, p)
        if box not in PICKS:
            return None
        asked = [self.origin(g, v) for v in g.source(f)]
        given = [self.origin(g, v) for v in arms]
        found = picks(box, asked, given)
        if found is None:
            return None
        rule, turned = found
        if up := self.o.copies(g, p):                # make the test for this choice alone
            return self.o.dup(box, 2), (up[0][0], f)
        for v, o in zip(g.source(f), asked):
            if isinstance(o, int) and (step := self.o.together(g, v, arms[given.index(o)])):
                return step
        if box != 'x86_equal':
            rule = f'-{rule}_def'
        labels = [o if isinstance(o, str) else '' for o in asked]
        d = Diagram(labels.count(''))
        wires = list(d.inputs)
        args = [None if l else wires.pop(0) for l in labels]

        def put(k: int) -> int:
            w = args[k]
            return d.box(labels[k], [])[0] if w is None else w
        test = d.box(box, [put(0), put(1)])[0]
        ways = [1, 0] if turned else [0, 1]
        start = d.graph(d.box(CHOOSE, [test, *(put(k) for k in ways)]))
        name = '_'.join([rule.strip('-').removesuffix('_def'), 'of', *(l or 'x' for l in labels)])
        return self.o.add_lemma(name, start, [*('-' + self.o.dup(l, 0) for l in labels if l), rule]), (f, e)
