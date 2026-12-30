"""x % d == 0 without a division, with the rules of x86/arithmetic/multiple.chyp.

gcc writes x % d as a product and shifts even with -O0, so the remainder is often not there any more as a box. What is
there is then compared with what the rules of division.chyp make of x % d, for the d that it multiplies by. If the two
are the same, that is a proof that it was x % d, read from right to left.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Iterator, Optional

from ..diagram import Diagram, term
from ..kernel.graph import Graph
from ..kernel.matcher import find_iso
from ..kernel.rule import Rule
from ..loader import topological
from ..numbers import power_of_two, signed
from ..prove import ProofFailed, Step, by_lines, until

if TYPE_CHECKING:
    from .optimize import Optimizer
    from ..rewriter import Try

LOW, EQUAL = 'x86_low64', 'x86_equal'
HIGH = {'x86_high64': 'x86_rem', 'x86_uhigh64': 'x86_urem64'}
PARTS = {*HIGH, LOW, 'x86_sub64', 'x86_add64', 'x86_mul64', 'x86_sar64', 'x86_shr64', 'x86_shl64'}
MOST = 40                       # boxes that are looked at for one remainder


class Multiples:
    def __init__(self, optimizer: Optimizer) -> None:
        self.o = optimizer
        self.seen: dict[str, Optional[str]] = {}       # what is compared with 0 -> the rule that it is a remainder
        self.busy = False                              # a remainder is being written out, so leave it

    def steps(self, g: Graph) -> Iterator[Try]:
        if self.busy:
            return
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != EQUAL or self.o.label(g, g.source(e)[1]) != 'n.0':
                continue
            f = next(iter(g.in_edges(g.source(e)[0])), None)
            box = '' if f is None else str(g.edge_data(f).value)
            if f is not None and box == LOW and (step := self.uncut(g, f)):
                yield step
                return
            if f is None or box not in ('x86_sub64', *HIGH.values()):         # or its result is used elsewhere too
                continue
            by = self.o.label(g, g.source(f)[1])
            step = self.written_out(g, f) if box == 'x86_sub64' else self.is_0(g, e, f, box, by)
            if step:
                yield step
                return

    def uncut(self, g: Graph, f: int) -> Optional[Try]:
        """A remainder has 64 bits if x has."""
        h = next(iter(g.in_edges(g.source(f)[0])), None)
        if h is None or str(g.edge_data(h).value) != 'x86_rem' or 'low_rem' not in self.o.rules:
            return None
        x = g.source(h)[0]
        if self.o.label(g, x) == LOW:
            return 'low_rem', (f, h)
        above = self.o.words.above(g, x)
        if above is None or len(above) > 1 or not (made := self.o.words.made(g, above[0])):
            return None
        return self.o.words.after('low_rem', *made), (*above, h, f)

    def is_0(self, g: Graph, e: int, f: int, box: str, by: str) -> Optional[Try]:
        """The rule for this divisor, with the numbers that fit it."""
        d, signs, x = self.o.number_in(by), box == 'x86_rem', g.source(f)[0]
        if d is None or not 2 <= d < 2**63:
            return None
        above = () if not signs or self.o.label(g, x) == LOW else self.o.words.above(g, x)
        if above is None or any(h != f and self.o.label(g, g.source(h)[1]) == by and self.o.origin(g, x) == self.o.origin(g, g.source(h)[0])
                                for h in g.edges() if str(g.edge_data(h).value) in ('x86_div', 'x86_udiv64')):
            return None                      # the quotient is needed too, and gives the remainder
        if (k := power_of_two(d)) >= 0:
            if not signs:
                return None                  # urem_by_mask does it
            rule, numbers = 'rem_is_0_mask', [k]
        else:
            rule, numbers = ('rem_is_0' if signs else 'urem_is_0'), that_fit(d, signs)
        name = self.o.divide(box, by, numbers, rule, is_0=True)
        place = (*above, f, e)
        return (self.o.words.divided(g, name, box, by, place, is_0=True) if above else name), place

    # --- a remainder that is written out
    def written_out(self, g: Graph, f: int) -> Optional[Try]:
        """x - (x / d) * d, with shifts and a product in place of the division."""
        h = next(iter(g.in_edges(g.source(f)[1])), None)
        if h is None or str(g.edge_data(h).value) != 'x86_mul64':
            return None
        d = next((c for v in g.source(h) if (c := self.o.number_in(self.o.label(g, v))) is not None), None)
        if d is None or not 2 < d < 2**63 or power_of_two(d) >= 0 or not (found := self.region(g, f)):
            return None
        place, top, high = found
        left, x_at = cut_out(g, place, top)
        name = f'{HIGH[high]}_written_{d}_'
        key = name + term(left)
        if key not in self.seen:
            self.seen[key] = self.prove(name + str(len(self.seen) + 1), left, x_at, HIGH[high], d, bool(top[1]))
        rule = self.seen[key]
        return (rule, tuple(place)) if rule else None

    def region(self, g: Graph, f: int) -> Optional[tuple[list[int], tuple[int, bool], str]]:
        """The boxes that make this value from one other, x. Gives them, the wire with x, whether the box that makes x
        is one of them, and which product there is."""
        x = self.o.copies(g, g.source(f)[0])
        start = g.source(x[0][0])[0] if x else g.source(f)[0]
        boxes, todo = {f}, list(g.source(f))
        while todo:
            v = todo.pop()
            if v == start:
                continue
            e = next(iter(g.in_edges(v)), None)
            if e is None or len(boxes) > MOST:
                return None
            box = str(g.edge_data(e).value)
            if e in boxes:
                continue
            if box not in PARTS and box != 'copy' and self.o.number_in(box) is None:
                return None
            boxes.add(e)
            todo += g.source(e)
        high = {str(g.edge_data(e).value) for e in boxes} & HIGH.keys()
        if len(high) != 1:
            return None
        # what is used elsewhere too may only be x
        inside = {v for e in boxes for v in g.source(e)}
        for e in boxes - {f}:
            for v in g.target(e):
                up = self.o.copies(g, v)
                if v not in inside and (not up or g.source(up[0][0])[0] != start):
                    return None
        made = next(iter(g.in_edges(start)), None)
        own = made is not None and (m := self.o.words.made(g, made)) is not None and not any(m[1])
        if own and made is not None:
            boxes.add(made)
        order = [e for e in topological(g) if e in boxes]
        return [f, *(e for e in order if e != f)], (start, own), high.pop()

    def prove(self, name: str, left: Graph, x_at: list[bool], box: str, d: int, own: bool) -> Optional[str]:
        """left = the remainder: both sides end up alike when the rules for divisions are used on the right."""
        o = self.o
        right = Diagram(len(left.inputs()))
        if own:
            maker = next(e for e in topological(left) if set(left.source(e)) & set(left.inputs()))
            x = right.box(str(left.edge_data(maker).value), right.inputs)[0]
        else:
            x = right.inputs[0]
        rest = right.box(box, [x if own or box != 'x86_rem' else right.box(LOW, [x])[0], right.value(d)])[0]
        end = right.graph([x if is_x else rest for is_x in x_at])
        o.need_gens(left)
        o.need_gens(end)
        was = self.busy, o.ordered
        self.busy = o.ordered = True
        sides = []
        try:
            for g in (left, end):
                steps: list[Step] = [(g.copy(), '')]
                o.settle(steps)
                o.arrange_operands(steps)
                o.tidy(steps[-1][0], steps)
                sides.append(steps[1:])
        except ProofFailed:
            return None
        finally:
            self.busy, o.ordered = was
        last = [(steps or [(g, '')])[-1][0] for steps, g in zip(sides, (left, end))]
        if not find_iso(*last):
            return None
        others = until(sides[1], last[0]) if sides[1] else []
        steps = list(sides[0])
        for (_, r), h in zip(others[::-1], [*(h for h, _ in others[-2::-1]), end]):
            steps.append((h, r[1:] if r.startswith('-') else '-' + r))
        for h, _ in steps:
            o.need_gens(h)
        o.rules[name] = Rule(left.copy(), end.copy(), name)
        o.lemma_steps += len(steps)
        o.support.append(f'rewrite {name} :\n  {term(left)}' + by_lines(steps, together=o.erase_together))
        return name


def that_fit(d: int, signs: bool) -> list[int]:
    """The numbers that x86_fits_multiple and x86_fits_umultiple ask for."""
    k = (d & -d).bit_length() - 1
    undo = signed(pow(d >> k, -1, 2**64), 64)
    most = (2**63 - 1) // d if signs else (2**64 - 1) // d
    return [undo, k, most << k, 2 * most + 1] if signs else [undo, k, most + 1]


def cut_out(g: Graph, place: list[int], top: tuple[int, bool]) -> tuple[Graph, list[bool]]:
    """These boxes as a diagram of their own, and which of its outputs are x. The first box gives the other one."""
    start, own = top
    order = [e for e in topological(g) if e in set(place)]
    maker = next((e for e in order if start in g.target(e)), None)
    d = Diagram(len(g.source(maker)) if maker is not None else 1)
    wire = dict(zip(g.source(maker), d.inputs)) if maker is not None else {start: d.inputs[0]}
    inside = {v for e in order for v in g.source(e)}
    ends = []
    for e in order:
        out = list(g.target(e))
        wire.update(zip(out, d.box(str(g.edge_data(e).value), [wire[v] for v in g.source(e)], len(out))))
        ends += [(v, e == place[0]) for v in out if v not in inside]
    return d.graph([wire[v] for v, _ in ends]), [not last for _, last in ends]
