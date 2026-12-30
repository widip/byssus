"""Find new rewrite rules by combining known ones.

Where the left sides of two rules can share a box, a diagram with both on it can
be rewritten in two ways. When the two results stay different however far they
are simplified, they are a new equation, and the way from one to the other is
its proof. (This is a step of Knuth-Bendix completion, on diagrams.)
"""
from __future__ import annotations

from collections import Counter
from typing import Iterator, Optional

from ..diagram import Diagram, term
from ..kernel.graph import Graph
from ..kernel.matcher import find_iso, match_rule
from ..kernel.rewrite import dpo
from ..kernel.rule import Rule
from ..loader import topological
from ..prove import ProofFailed
from ..rewriter import names
from .optimize import cost

Step = tuple[Graph, str]
MAX_STEPS = 1000               # when simplifying one diagram


def shared(first: Graph, second: Graph) -> Iterator[Graph]:
    """Both left sides in one diagram, where the last box of one is a first box of the other."""
    for e in first.edges():
        box = str(first.edge_data(e).value)
        if not first.source(e) or list(first.target(e)) != list(first.outputs()):
            continue
        for f in second.edges():
            if str(second.edge_data(f).value) != box or not set(second.source(f)) <= set(second.inputs()):
                continue
            if 1 in (first.num_edges(), second.num_edges()):
                continue               # one is inside the other: nothing new
            rest = [v for v in second.inputs() if v not in second.source(f)]
            d = Diagram(len(first.inputs()) + len(rest))
            wire = dict(zip(first.inputs(), d.inputs))
            for k in topological(first):
                wire.update(zip(first.target(k), d.box(str(first.edge_data(k).value), [wire[v] for v in first.source(k)],
                                                       len(first.target(k)))))
            other = dict(zip(rest, d.inputs[len(first.inputs()):]))
            other.update(zip(second.target(f), [wire[v] for v in first.target(e)]))
            for k in topological(second):
                if k != f:
                    other.update(zip(second.target(k), d.box(str(second.edge_data(k).value),
                                                             [other[v] for v in second.source(k)], len(second.target(k)))))
            yield d.graph([other[v] for v in second.outputs()])


class Discover:
    def __init__(self, rules: dict[str, Rule]) -> None:
        # copies are left to the optimizer, which has its own order for them
        self.rules = {n: r for n, r in rules.items() if not {'copy', 'del'} & (set(names(r.lhs)) | set(names(r.rhs)))}
        self.needs = {n: names(r.lhs) for n, r in self.rules.items()}
        self.found: dict[str, tuple[Rule, list[Step]]] = {}

    def once(self, g: Graph, have: Counter[str], name: str) -> Optional[Graph]:
        if self.needs[name] - have:
            return None
        for m in match_rule(self.rules[name], g):
            for h in dpo(self.rules[name], m):
                return h.codomain.copy()
        return None

    def simplify(self, steps: list[Step]) -> None:
        while True:
            have = names(steps[-1][0])
            nxt = next(((h, n) for n in self.rules if (h := self.once(steps[-1][0], have, n))), None)
            if nxt is None:
                return
            steps.append(nxt)
            if len(steps) > MAX_STEPS:
                raise ProofFailed('these rules can be applied forever, such as rules that swap inputs')

    def both(self, a: str, b: str, g: Graph) -> list[list[Step]]:
        """The diagram simplified as far as it goes, with rule a first and with rule b first."""
        ways: list[list[Step]] = []
        for name in (a, b):
            h = self.once(g, names(g), name)
            assert h is not None
            ways.append([(g, ''), (h, name)])
            self.simplify(ways[-1])
        return ways

    def orders(self) -> tuple[int, list[tuple[str, str, Graph, Graph, Graph]]]:
        """Where it matters which of two rules goes first. Gives how many overlaps there are, and for
        those that end differently both rules, the diagram, and the two ends."""
        count, differ = 0, []
        for a, first in self.rules.items():
            for b, second in self.rules.items():
                for g in shared(first.lhs, second.lhs):
                    count += 1
                    one, two = (w[-1][0] for w in self.both(a, b, g))
                    if not find_iso(one, two):
                        differ.append((a, b, g, one, two))
        return count, differ

    def round(self) -> int:
        """Combine every two rules. Gives how many new ones that made."""
        new: list[tuple[Rule, list[Step]]] = []
        for a, first in list(self.rules.items()):
            for b, second in list(self.rules.items()):
                for g in shared(first.lhs, second.lhs):
                    ways = self.both(a, b, g)
                    ways.sort(key=lambda w: -cost(w[-1][0]))
                    long, short = ways[0][-1][0], ways[1][-1][0]
                    if cost(long) == cost(short) or any(find_iso(long, r.lhs) for r, _ in new):
                        continue
                    # from the long result back to where both began, and on to the short one
                    back = [(ways[0][i - 1][0], '-' + ways[0][i][1]) for i in range(len(ways[0]) - 1, 0, -1)]
                    new.append((Rule(long.copy(), short.copy(), f'{a}__{b}'), back + ways[1][1:]))
        for rule, proof in new:
            name, n = rule.name, 2
            while name in self.rules:
                name, n = f'{rule.name}_{n}', n + 1
            self.rules[name], self.needs[name] = rule, names(rule.lhs)
            self.found[name] = (rule, proof)
        return len(new)

    def file(self, imports: list[str], header: str) -> str:
        gens: dict[str, tuple[int, int]] = {}
        out = []
        for name, (rule, proof) in self.found.items():
            out.append(f'\nrewrite {name} :\n  {term(rule.lhs)}' + ''.join(f'\n  = {term(g)} by {r}' for g, r in proof))
            for g in (rule.lhs, *(g for g, _ in proof)):
                for e in g.edges():
                    label = str(g.edge_data(e).value)
                    if label.startswith('n.'):
                        gens[label] = (len(g.source(e)), len(g.target(e)))
        lines = [*('# ' + h for h in header.splitlines()), *(f'import {i}' for i in imports), '',
                 *(f'gen {n} : {a} -> {b}' for n, (a, b) in sorted(gens.items())), *out]
        return '\n'.join(lines) + '\n'
