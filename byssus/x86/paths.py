"""What a test has shown, given to the programs that run after it.

`run (ite (x < 17, A, B), (x, rest))` is cut into two new programs. The rules of x86/flags/paths.chyp allow the
one for yes to start with x86_when_less (x, 17) instead of x, from which ranges.py knows more.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Iterator, Optional

from ..diagram import Diagram
from ..kernel.graph import Graph

if TYPE_CHECKING:
    from ..rewriter import Try
    from .optimize import Optimizer

LOW = 'x86_low64'
FACTS = {'x86_less': ('less', 'not_less'), 'x86_below': ('below', ''), 'x86_equal': ('equal', '')}
AGAIN = {('x86_less', 'less', 1, 2): 'again_less', ('x86_less', 'not_less', 1, 2): 'again_not_less', ('x86_less', 'less', 2, 1): 'again_more',
         ('x86_equal', 'less', 1, 2): 'again_equal', ('x86_equal', 'less', 2, 1): 'again_equal_turned'}


@dataclass
class Shown:
    """A test of a value that the branches get: with a number, or with another such value."""
    box: str
    first: list[int]                     # the wires of the values
    number: str                          # the box of the number, or ''
    of: dict[str, str] = field(default_factory=dict)        # then, else -> the program that gives the branch what was shown


class Paths:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.on = 'path_less' in optimizer.rules and 'low_low' in optimizer.rules

    def whole(self, g: Graph, wire: dict[int, int]) -> set[int]:
        """The wires with a value that was just cut to 64 bits."""
        return {wire[v] for e in g.edges() if str(g.edge_data(e).value) == LOW for v in g.target(e)} if self.on else set()

    def shown(self, g: Graph, ite: int, wire: dict[int, int], found: list[int]) -> Optional[Shown]:
        test = next(iter(g.in_edges(g.source(ite)[0])), None)
        if not self.on or test is None or (box := str(g.edge_data(test).value)) not in FACTS:
            return None
        x, y = g.source(test)
        label = self.o.label(g, y)
        known, c = self.o.const_value(label)
        whole = self.whole(g, wire)
        good = [wire[v] in whole and wire[v] in found for v in (x, y)]
        if not good[0] or not (known and isinstance(c, int) and abs(c) < 2**63) and not (good[1] and box == 'x86_less' and wire[x] != wire[y]):
            return None
        first = [wire[x]] if known else [wire[x], wire[y]]
        last = len(set(found)) == len(first)
        end = ('' if known else '_two') + ('_last' if last else '')
        of = {way: f'x86_given_{n}{end}' if n else '' for way, n in zip(('then', 'else'), FACTS[box])}
        return Shown(box, first, label if known else '', of)

    def alone(self, d: Diagram, first: list[int]) -> None:
        """The tested values go to the test and to the branches. What else is made from one of them, such as
        `length ^ secret`, gets a cut of its own, or the rule for the test does not find it."""
        cut = {out[0]: ins[0] for box, ins, out in d.boxes if box == LOW}
        own: dict[int, int] = {}
        boxes = d.boxes
        d.boxes = []
        for box, ins, out in boxes:
            if box not in FACTS:
                for v in ins:
                    if v in first and v not in own:
                        own[v] = d.box(LOW, [cut[v]])[0]
                ins = [own.get(v, v) for v in ins]
            d.boxes.append((box, ins, out))

    def composed(self, shown: Shown, fact: str, pre: str, old: str) -> Graph:
        """First give what was shown, then go on as before."""
        d = Diagram(0)
        given = d.box('quote.' + fact, [])[0]
        if shown.number:
            given = d.box('pev', [given, d.box(shown.number, [])[0]])[0]
        rest = d.box('comp', [d.box('quote.' + n, [])[0] for n in (pre, old)])[0]
        return d.graph(d.box('comp', [given, rest]))

    def choose(self, shown: Shown, news: list[str], by: list[str], size: int) -> str:
        """The two new programs, chosen by this test, do what the old ones do."""
        two = not shown.number
        rest = size - len(shown.first)

        def draw(d: Diagram, arms: list[int], values: list[int]) -> Graph:
            wires = [d.box(LOW, [v])[0] for v in values[:len(shown.first)]] + values[len(shown.first):]
            y = wires[1] if two else d.box(shown.number, [])[0]
            test = d.box(shown.box, [wires[0], y])[0]
            return d.graph(d.box('run', [d.box('ite', [test, *arms])[0], d.pack(wires)]))
        inputs = len(shown.first) + (rest > 0)              # the rest is one value
        d = Diagram(2 + inputs)
        simple = draw(d, d.inputs[:2], d.inputs[2:])
        rule = 'path_' + shown.box[len('x86_'):] + '_two' * two + '_last' * (not rest)
        with_facts = self.o.folded(f'{rule}_{shown.number or "values"}', simple, [rule], [], spread=False)
        d = Diagram(inputs)
        start = draw(d, [d.box('quote.' + n, [])[0] for n in news], list(d.inputs))
        return self.o.add_lemma(f'choose_{news[0]}', start, [*by[:2], '-' + with_facts, *by[2:]])

    # --- in the new programs
    def steps(self, g: Graph) -> Iterator[Try]:
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box.startswith('x86_given_'):
                yield box + '_def'
                return
            if box in ('x86_less', 'x86_equal') and (step := self.again(g, e)):
                yield step
                return

    def again(self, g: Graph, e: int) -> Optional[Try]:
        """The test of two values that was made before."""
        found = []
        for v in g.source(e):
            way = [e]
            for want in (LOW, 'x86_when_'):
                if up := self.o.copies(g, v):
                    f = next(iter(g.in_edges(g.source(up[0][0])[0])), None)
                    if f is None or not str(g.edge_data(f).value).startswith(want):
                        return None
                    found.append((f, up[0][0], v))
                else:
                    f = next(iter(g.in_edges(v)), None)
                    if f is None or not str(g.edge_data(f).value).startswith(want):
                        return None
                    found.append((f, -1, v))
                way.append(f)
                v = g.source(f)[0]
        whens = [str(g.edge_data(f).value)[len('x86_when_'):] for f, _, _ in found[1::2]]
        names = [n.rpartition('_') for n in whens]
        if names[0][0] != names[1][0] or not all(n[2] in ('1', '2') for n in names):
            return None
        rule = AGAIN.get((str(g.edge_data(e).value), names[0][0], int(names[0][2]), int(names[1][2])))
        if rule is None:
            return None
        one, two = (found[1][0], found[3][0])
        # both look at the same two values, through a cut to 64 bits
        ends = []
        for f in (one, two):
            for v in g.source(f):
                box, low = self.o.choices.maker(g, v)
                if box != LOW:
                    return None
                ends.append((low, self.o.choices.origin(g, g.source(low)[0]), v))
        if [o for _, o, _ in ends[:2]] != [o for _, o, _ in ends[2:]]:
            return None
        for f, top, _ in found:                     # make each value for this test alone
            if top >= 0:
                return self.o.dup(str(g.edge_data(f).value), len(g.source(f))), (top, f)
        for low, _, v in ends:
            if up := self.o.copies(g, v):
                return self.o.dup(LOW, 1), (up[0][0], low)
        for (a, _, _), (b, _, _) in zip(ends[:2], ends[2:]):
            if step := self.o.together(g, g.source(a)[0], g.source(b)[0]):
                return step
        return rule, (e, *(f for f, _, _ in found), *(low for low, _, _ in ends))
