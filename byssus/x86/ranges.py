"""Which numbers a value can be, worked out from the boxes that make it, and what follows from that.

The range of a value is found here, by going through the boxes above it. That is only a suggestion:
for each use there is a lemma, `x86_between (the value, lo, hi) = 1`, proved with the rules of
x86/flags/ranges.chyp from the lemmas for the values it is made of.
"""
from __future__ import annotations

import hashlib
from typing import TYPE_CHECKING, Any, Iterator, Optional, Union

from ..diagram import Diagram
from ..kernel.graph import Graph
from .decide import ONLY, TESTS, USES, WIDE, decide, proof
from .spans import ALWAYS, BOTH, BY, FULL, OPEN, TOP, WHOLE, Span, Value, span

if TYPE_CHECKING:
    from .optimize import Optimizer
    from ..rewriter import Try

MAX_BOXES = 40                   # in one value that is looked at
Expr = Union[str, tuple[Any, ...]]       # OPEN, or a box and the expressions for its inputs


class Ranges:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.spans: dict[Expr, Optional[Span]] = {}

    # --- what a value is made of
    def expr(self, g: Graph, v: int) -> Expr:
        """The boxes above a wire, as far as they say something about its range."""
        left = MAX_BOXES

        def look(v: int) -> Expr:
            nonlocal left
            e = next(iter(g.in_edges(v)), None)
            while e is not None and str(g.edge_data(e).value) == 'copy':
                e = next(iter(g.in_edges(g.source(e)[0])), None)
            left -= 1
            if e is None or left < 0:
                return OPEN
            box, inputs = str(g.edge_data(e).value), g.source(e)
            if self.number(box) is not None:
                return (box,)
            if box == 'x86_low64' and isinstance(under := look(inputs[0]), tuple):
                return (box, under)
            if box in ALWAYS or box in WHOLE[:2]:
                return (box, *(OPEN for _ in inputs))
            if box == 'x86_choose':
                return (box, OPEN, look(inputs[1]), look(inputs[2]))
            if box in BOTH or box in BY:
                return (box, *(look(w) for w in inputs))
            return OPEN
        found = look(v)
        return found if left >= 0 else OPEN

    def number(self, box: str) -> Optional[int]:
        known, c = self.o.const_value(box)
        return c if known and isinstance(c, int) and -TOP <= c < TOP else None

    def span(self, x: Expr) -> Optional[Span]:
        """The smallest and the largest number it can be, if that is known."""
        if x not in self.spans:
            self.spans[x] = span(self.told(x))
        return self.spans[x]

    def told(self, x: Expr) -> Value:
        """The same with numbers in place of the boxes that give them."""
        if isinstance(x, str):
            return OPEN
        c = self.number(x[0])
        return (x[0], *map(self.told, x[1:])) if c is None else c

    # --- the proof
    def draw(self, d: Diagram, x: Expr, open_: Iterator[int]) -> int:
        return next(open_) if isinstance(x, str) else d.box(x[0], [self.draw(d, y, open_) for y in x[1:]])[0]

    def start(self, box: str, args: list[Expr]) -> Graph:
        d = Diagram(sum(count(x) for x in args))
        wires = iter(d.inputs)
        return d.graph(d.box(box, [self.draw(d, x, wires) for x in args]))

    def constant(self, n: int) -> Expr:
        return (self.o.const_label(n),)

    def fact(self, x: Expr, lo: int, hi: int) -> list[str]:
        """The lemma that x is between lo and hi. Not needed for a number."""
        if isinstance(x, str) or self.number(x[0]) is not None:
            return []
        box, name = x[0], digest('range', x, lo, hi)
        spans = [self.span(y) for y in x[1:]]
        way, count = proof(box, self.span(x), spans)
        rule = ('range_full_' if way == 'full' else 'range_') + box[len('x86_'):] + ('_x' if way == 'positive' else '')
        about = [(y, s or FULL) for y, s in zip(x[1:], spans)][:count]
        if way == 'choose':
            below = [*self.fact(x[2], lo, hi), *self.fact(x[3], lo, hi)]
        else:
            below = [f for y, s in about for f in self.fact(y, *s)]
        numbers = [n for _, s in about for n in s]
        return [self.lemma(name, self.start('x86_between', [x, self.constant(lo), self.constant(hi)]), rule, numbers, below)]

    def lemma(self, name: str, start: Graph, rule: str, numbers: list[int], facts: list[str]) -> str:
        o = self.o
        way = [rule]
        if numbers:
            labels = [o.const_label(n) for n in numbers]
            hint = f'x86_hint{len(labels)}'
            d = Diagram(0)
            d.box(hint, [d.box(l, [])[0] for l in labels], 0)
            way.insert(0, '-' + o.add_lemma(name + '_with', start * d.graph([]), [hint + '_def', *(o.drop(l, 0) for l in labels)]))
        return o.folded(name, start, way, facts)

    # --- the uses
    def steps(self, g: Graph) -> Iterator[Try]:
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box not in USES:
                continue
            args = [self.expr(g, v) for v in g.source(e)]
            found = self.use(box, args)
            if found is None:
                continue
            rule, numbers, facts = found
            # the lemma is about values that are made for this use alone
            if shared := self.shared(g, e, args):
                yield shared
            else:
                name = digest(rule, *args)
                yield self.lemma(name, self.start(box, args), rule, numbers, facts), tuple(self.inside(g, e, args))
            return

    def use(self, box: str, args: list[Expr]) -> Optional[tuple[str, list[int], list[str]]]:
        """The rule that applies to this box, the numbers it is given, and the lemmas it needs."""
        spans = [self.span(x) for x in args]
        short, wide = box[len('x86_'):], (WIDE.get(box, box), *args)
        sorts = ['open' if isinstance(x, str) else x[0] if self.number(x[0]) is None else 'number' for x in args]
        found = decide(box, list(zip(sorts, spans)), self.span(wide) if box in ONLY or box in WIDE else None)
        if found is None:
            return None
        what, (lo, hi) = found
        if what == 'only':
            return 'only_' + short, [lo], self.fact(wide, lo, hi)
        if what == 'mask':
            return 'mask_' + sorts[0][len('x86_'):], [], []
        if what == 'fits':
            about = [wide] if box in WIDE else args if box in TESTS else args[:1]
            return 'fits_' + short, [], [f for x in about for f in self.fact(x, lo, hi)]
        one, two = spans[0] or FULL, spans[1] or FULL                  # both are known here
        if what == 'turn':
            return f'{short[:3]}_turn', [*one, *two], self.fact(args[1], *two)
        return f'{short.removesuffix("64")}_{what}', [*one, *two], [*self.fact(args[0], *one), *self.fact(args[1], *two)]

    def inside(self, g: Graph, e: int, args: list[Expr]) -> Iterator[int]:
        """The boxes that the lemma for box e is about."""
        yield e
        for v, x in zip(g.source(e), args):
            if isinstance(x, tuple):
                yield from self.inside(g, next(iter(g.in_edges(v))), list(x[1:]))

    def shared(self, g: Graph, e: int, args: list[Expr]) -> Optional[Try]:
        """Make a value once more, if it is copied before it gets here."""
        for v, x in zip(g.source(e), args):
            if isinstance(x, str):
                continue
            if up := self.o.copies(g, v):
                top = up[0][0]
                f = next(iter(g.in_edges(g.source(top)[0])))
                return self.o.dup(x[0], len(g.source(f))), (top, f)
            if found := self.shared(g, next(iter(g.in_edges(v))), list(x[1:])):
                return found
        return None


def count(x: Expr) -> int:
    return 1 if isinstance(x, str) else sum(count(y) for y in x[1:])


def digest(rule: str, *what: Any) -> str:
    return f'{rule}_{hashlib.sha256(repr(what).encode()).hexdigest()[:10]}'
