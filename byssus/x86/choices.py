"""Choices that are made already, and choices that are the smaller or the larger of two numbers.

The rules are in x86/flags/choices.chyp. chyp's matcher sees two copies of a value as one only when they
come from one copy box, so the steps here first bring the copies together that a rule is about.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Any, Iterator, Optional, Union

from ..backed import as_list, items
from ..diagram import Diagram
from ..kernel.graph import Graph
from . import walks

if TYPE_CHECKING:
    from .optimize import Optimizer
    from ..rewriter import Try

CHOOSE = 'x86_choose'
LOW = 'x86_low64'
LOOKED_AT = (CHOOSE, 'ite', 'x86_not', 'x86_and', 'x86_or')
PICKS = {'x86_less': ('x86_min64', 'x86_max64'), 'x86_below': ('x86_umin64', 'x86_umax64'), 'x86_equal': ('choose_equal_same', 'choose_equal_other')}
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
        """walks.py says what comes next. Here it gets its rule."""
        edges = as_list(e for e in sorted(g.edges()) if str(g.edge_data(e).value) in LOOKED_AT)
        found = walks.look(walks.choice, walks.next_choice, g, self.o.const_value, edges, int(self.o.widening))
        if found:
            yield self.rule(g, *found)
        else:
            yield from self.cut_picks(g)

    def cut_picks(self, g: Graph) -> Iterator[Try]:
        """x < y ? x : y where each x is cut to 64 bits by a box of its own (low_copy keeps them apart)."""
        def value(v: int) -> tuple[str, Wire]:
            box, e = self.maker(g, v)
            return ('low', self.origin(g, g.source(e)[0])) if box == LOW and v in g.target(e) else ('', self.origin(g, v))

        def before(v: int) -> int:
            e = next(iter(g.in_edges(v)), None)
            return g.source(e)[0] if e is not None and str(g.edge_data(e).value) == LOW else v

        def apart() -> Optional[Try]:
            """The next step to make the copies of each value come from one copy box, that for the test first."""
            for a, x in zip(g.source(f), two):
                for b, y in zip(g.source(e)[1:], ways):
                    if x == y and not isinstance(x[1], str) and before(a) != before(b) and (step := self.o.together(g, before(a), before(b))):
                        return step
            return None
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != CHOOSE:
                continue
            test, *ways = g.source(e)
            f = next(iter(g.in_edges(test)), None)
            if f is None or str(g.edge_data(f).value) not in PICKS:
                continue
            two, ways = [value(v) for v in g.source(f)], [value(v) for v in ways]
            turned = ways != two
            if 'low' in (k for k, _ in two) and two[0] != two[1] and ways in (two, two[::-1]):
                asked = [('known', o) if isinstance(o, str) else (k, o) for k, o in two]
                yield apart() or (self.pick(str(g.edge_data(f).value), int(turned), asked), (f, e))
                return
            box, last, c = str(g.edge_data(f).value), two[1][1], None
            if box != 'x86_equal' and two[0][0] == 'low' and isinstance(last, str):
                known, k = self.o.const_value(last)
                c = k - 1 if known and isinstance(k, int) else None
            if c is not None and sorted(ways, key=str) == sorted([two[0], ('', self.o.const_label(c))], key=str):
                yield apart() or (self.turned_pick(box, c, ways[0][0] == 'low'), (f, e))
                return

    def turned_pick(self, box: str, c: int, first: bool) -> str:
        """x < 101 ? x : 100 is the smaller of the two, where 100 < x was written as x < 101 and x is cut to 64 bits."""
        label, rule = self.o.const_label(c), PICKS[box][int(not first)]
        d = Diagram(1)
        x, y = (d.box(LOW, [d.inputs[0]])[0] for _ in range(2))
        test = d.box(box, [x, d.box(self.o.const_label(c + 1), [])[0]])[0]
        ways = [y, d.box(label, [])[0]]
        start = d.graph(d.box(CHOOSE, [test, *(ways if first else ways[::-1])]))
        return self.o.add_lemma(f'{rule}_turned_{label}_low', start,
                                ['-choose_not', '-' + self.turned(box, c), '-' + self.o.dup(label, 0), '-low_copy', f'-{rule}_def'])

    def rule(self, g: Graph, what: str, x: Any) -> Try:
        if what in ('step', 'dup'):
            return self.o.step(g, what, x)
        if what == 'turn':
            return self.turned(str(g.edge_data(x[0]).value), x[1]), (x[0],)
        if what == 'number':
            return self.same(x)
        if what == 'once':
            e, (f, asked) = x
            return self.once(str(g.edge_data(e).value), items(asked)), (e, f)
        if what == 'pick':
            f, (e, (turned, asked)) = x
            return self.pick(str(g.edge_data(f).value), turned, items(asked)), (f, e)
        return {'same': 'choose_same', 'then': 'choose_then_then', 'else': 'choose_else_else'}[what], tuple(items(x))

    def turned(self, box: str, c: int) -> str:
        """5 < x is not x < 6, and `cmpq` wants the number last."""
        label = self.o.const_label(c)
        d = Diagram(1)
        start = d.graph(d.box(box, [d.box(label, [])[0], d.inputs[0]]))
        rule = box[len('x86_'):] + '_turn'
        return self.o.folded(f'{rule}_{label}', start, [rule], [])

    def same(self, one: str) -> str:
        """test ? a : a, for a constant"""
        d = Diagram(1)
        w = d.box(CHOOSE, [d.inputs[0], *(d.box(one, [])[0] for _ in range(2))])
        return self.o.add_lemma(f'choose_same_{one}', d.graph(w), ['-' + self.o.dup(one, 0), 'choose_same'])

    def once(self, box: str, asked: list[tuple[tuple[str, Any], int]]) -> str:
        """Two tests of the same values in one box. For each value: what it is, and 1 if it is cut to 64 bits for each test."""
        low = [cut for _, cut in asked]              # low_copy keeps those apart
        labels = [o if kind == 'known' else '' for (kind, o), _ in asked]
        d = Diagram(labels.count(''))
        wires = list(d.inputs)
        args = [d.box(l, [])[0] if l else wires.pop(0) for l in labels]
        both = [d.box(box, [d.box(l, [])[0] if l else d.box('x86_low64', [w])[0] if cut else w for l, w, cut in zip(labels, args, low)])[0]
                for _ in range(2)]
        name = '_'.join(['once', box, *(l or ('low' if cut else 'x') for l, cut in zip(labels, low))])
        way = ['-' + self.o.dup(l, 0) for l in labels if l] + ['-low_copy'] * sum(low)
        return self.o.add_lemma(name, d.graph(both), [*way, '-' + self.o.dup(box, len(labels))])

    def pick(self, box: str, turned: int, asked: list[tuple[str, Any]]) -> str:
        """x < y ? x : y, and the like"""
        rule = PICKS[box][turned]
        if box != 'x86_equal':
            rule = f'-{rule}_def'
        labels = [o if kind == 'known' else '' for kind, o in asked]
        d = Diagram(labels.count(''))
        wires = list(d.inputs)
        args = [None if l else wires.pop(0) for l in labels]

        def put(k: int) -> int:
            w = args[k]
            return d.box(labels[k], [])[0] if w is None else d.box(LOW, [w])[0] if asked[k][0] == 'low' else w
        test = d.box(box, [put(0), put(1)])[0]
        ways = [1, 0] if turned else [0, 1]
        start = d.graph(d.box(CHOOSE, [test, *(put(k) for k in ways)]))
        name = '_'.join([rule.strip('-').removesuffix('_def'), 'of', *(l or ('low' if kind == 'low' else 'x') for l, (kind, _) in zip(labels, asked))])
        return self.o.add_lemma(name, start, [*('-' + self.o.dup(l, 0) for l in labels if l), *(['-low_copy'] * [k for k, _ in asked].count('low')), rule])
