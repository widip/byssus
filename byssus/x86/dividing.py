"""Dividing by a number that is known while compiling, with a product and shifts in place of idivq.

`byssus optimize` does this with the rules of x86/arithmetic/division.chyp, and this does it for `byssus compile` with those of
x86/arithmetic/floor.chyp, where div rounds down. For each divisor there is one theorem, such as

    rewrite known.floor_10 : x86_low64 * n.10 ; div = ...

in which chyp works out that the numbers fit the divisor. select.py uses it as a rule, and it is written before the proofs that need it.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterator, Optional

from ..diagram import Diagram, term
from ..kernel.graph import Graph
from ..kernel.matcher import find_iso
from ..kernel.rule import Rule
from ..loader import Loaded, constant
from ..numbers import magic, power_of_two
from ..prove import ProofFailed, Step, by_lines
from ..rewriter import names
from .optimize import Optimizer

NEEDS = ('floor_by_magic', 'floor_by_shift', 'left_by_mask', 'left_by_div')          # the rules of floor.chyp
LEAST, MOST = 2, 2**63 - 1                       # the divisors


@dataclass
class Lemma:
    """A theorem that is made for one divisor, with all that it needs."""
    rule: Rule
    text: list[str]                              # statements, some of which another theorem may need too
    gens: dict[str, tuple[int, int]] = field(default_factory=dict)


class Dividing:
    """The theorems about the divisors of one program."""

    def __init__(self, prog: Loaded) -> None:
        self.prog = prog
        self.works = all(n in prog.state.rules for n in NEEDS)        # not in a lib/ from an older version
        self.made: dict[str, Optional[Lemma]] = {}

    def knows(self, box: str, d: int) -> bool:
        return self.works and box in ('div', 'mod') and LEAST <= d <= MOST and (power_of_two(d) > 0 or bool(magic(d, True)))

    def rules(self, g: Graph) -> Iterator[Lemma]:
        """The theorems that this diagram may need: first those that divide once for the quotient and for what is left."""
        have = names(g)
        if not have['div'] and not have['mod']:
            return
        found = sorted({(str(g.edge_data(e).value), c) for e in g.edges() if str(g.edge_data(e).value) in ('div', 'mod')
                        for v in g.source(e)[1:] for i in g.in_edges(v) if isinstance(c := constant(str(g.edge_data(i).value)), int)})
        for kind, wanted in (('both', 'mod'), ('both_turned', 'mod'), ('left', 'mod'), ('floor', 'div')):
            for box, d in found:
                if box == wanted and self.knows(box, d) and (not kind.startswith('both') or power_of_two(d) < 0 and ('div', d) in found):
                    lemma = self.lemma(kind, d)
                    if lemma is not None:
                        yield lemma

    def lemma(self, kind: str, d: int) -> Optional[Lemma]:
        name = f'known.{kind}_{d}'                # no file of the library has such names
        if name not in self.made:
            p = Proving(self.prog, name)
            self.made[name] = p.both(d) if kind == 'both' else p.turned(d) if kind == 'both_turned' else p.once(kind, d)
        return self.made[name]


class Proving(Optimizer):
    """Finds one of these theorems, with what `optimize` has for working out numbers."""

    def __init__(self, prog: Loaded, name: str) -> None:
        super().__init__(prog, 'x86_by_floor', [], name)
        self.name = name

    def written(self, steps: list[Step]) -> Lemma:
        start, end = steps[0][0], steps[-1][0]
        for h, _ in steps:
            self.need_gens(h)
        self.support.append(f'rewrite {self.name} :\n  {term(start)}' + by_lines(steps[1:], together=self.erase_together))
        return Lemma(Rule(start.copy(), end.copy(), self.name), list(self.support), dict(self.gens))

    def worked_out(self, steps: list[Step], *names_of: str) -> None:
        """Open these boxes, and work out what is known."""
        facts = [n + '_def' for n in names_of] + ['shr_none']
        while step := self.fold(steps[-1][0], facts, False):
            steps.append(step)

    def once(self, kind: str, d: int) -> Lemma:
        box, by, power = 'div' if kind == 'floor' else 'mod', self.const_label(d), power_of_two(d)
        g = Diagram(1)
        start = g.graph(g.box(box, [g.box('x86_low64', [g.inputs[0]])[0], g.box(by, [])[0]]))
        if kind == 'left' and power < 0:
            rule = 'left_by_div'
        else:
            rule = 'floor_by_magic' if power < 0 else 'floor_by_shift' if kind == 'floor' else 'left_by_mask'
            rule = self.divide(box, by, magic(d, True) if power < 0 else [power], rule)
        steps: list[Step] = [(start, '')]
        steps.append((self.apply(start, rule, None), rule))
        self.worked_out(steps, *(n for n in ('x86_by_floor', 'x86_by_left') if n in self.defs))
        if names(steps[-1][0])['ite']:
            raise ProofFailed(f'{self.name}: the test of {rule} is not decided')
        return self.written(self.said_twice(steps) if rule == 'left_by_div' else steps)

    def pair(self, by: str, first: str) -> Graph:
        """x -> x / d, and what is left over. The one that is first gets the first copy of x."""
        g = Diagram(1)
        x = g.box('x86_low64', [g.inputs[0]])[0]
        made = {box: g.box(box, [x, g.box(by, [])[0]])[0] for box in (first, *{'div', 'mod'} - {first})}
        return g.graph([made['div'], made['mod']])

    def turned(self, d: int) -> Lemma:
        """The same as `both`, with the copies of x the other way around."""
        start = self.pair(self.const_label(d), 'mod')
        both = self.add(Proving(self.prog, f'known.both_{d}').both(d))
        steps: list[Step] = [(start, '')]
        for rule in ('copy_comm', both):
            steps.append((self.apply(steps[-1][0], rule, None), rule))
        return self.written(steps)

    def both(self, d: int) -> Lemma:
        """Divide once."""
        by = self.const_label(d)
        start = self.pair(by, 'div')
        steps: list[Step] = [(start, '')]

        def follow(steps: list[Step], *rules: str) -> None:
            for rule in rules:
                steps.append((self.apply(steps[-1][0], rule, None), rule))
        left = self.add(Proving(self.prog, f'known.left_{d}').once('left', d))
        follow(steps, self.dup('x86_low64', 1), left, *['-' + self.dup('x86_low64', 1)] * 2)
        self.tidy(steps[-1][0], steps)
        # the same from the other end, where there is one division
        g = Diagram(1)
        x = g.box('x86_low64', [g.inputs[0]])[0]
        q = g.box('div', [x, g.box(by, [])[0]])[0]
        back: list[Step] = [(g.graph([q, g.box('x86_sub64', [x, g.box('x86_mul64', [q, g.box(by, [])[0]])[0]])[0]]), '')]
        follow(back, self.dup('div', 2), self.dup(by, 0))
        self.tidy(back[-1][0], back)
        if not find_iso(steps[-1][0], back[-1][0]):
            raise ProofFailed(f'{self.name}: the two sides do not meet')
        for (h, _), (_, rule) in zip(back[-2::-1], back[:0:-1]):
            steps.append((h, rule[1:] if rule[0] == '-' else '-' + rule))
        return self.written(self.said_twice(steps))

    def said_twice(self, steps: list[Step]) -> list[Step]:
        """Say that x has 64 bits right in front of the division, where its own theorem asks for it."""
        rule = self.dup('x86_low64', 1)
        return [*steps, (self.apply(steps[-1][0], rule, None), rule)]

    def add(self, lemma: Lemma) -> str:
        """Use a theorem that was made before."""
        self.support += lemma.text
        self.gens.update(lemma.gens)
        self.rules[lemma.rule.name] = lemma.rule
        return lemma.rule.name
