"""Rewrite a diagram with chyp rules, one step at a time, and keep the steps as a proof.

Every step rewrites the diagram with one named rule, at a place that the chyp
kernel's own matcher found. For constants and definitions there are too many rules to list,
so this file writes the instances a diagram calls for (`drop_x86_mul64`, `dup_n.5`, ...) and hands
them to the same matcher. Nothing here is about a processor: `byssus loop` uses it as it is, and
x86/optimize.py adds what it takes for diagrams of assembly.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Any, Callable, Iterator, Optional, Union

from .diagram import Diagram, box_graph, term
from .kernel.graph import Graph
from .kernel.matcher import match_rule
from .kernel.rewrite import dpo
from .kernel.rule import Rule
from .local import shorten
from .loader import BITS, Loaded, prim_name, topological
from .prove import ProofFailed, Prover, Step, by_lines, until
from .runtime import Runtime

Try = Union[str, tuple[str, tuple[int, ...]]]       # a rule, or a rule and the boxes it has to use
LAWS = ['dyn_id', 'copy_del_l', 'copy_del_r', 'fst_cons', 'snd_cons', 'ite_0', 'ite_1']
MAX_STEPS, MAX_BOXES = 20000, 5000
STAGE = 100                     # steps of one lemma in a long proof


@dataclass
class Part:
    """One new definition: start = body, by steps from the left and back from the right."""
    name: str
    start: Graph
    steps: list[Step]
    back: list[Step]
    body: Graph


def names(g: Graph) -> Counter[str]:
    return Counter(str(g.edge_data(e).value) for e in g.edges())


def links(g: Graph) -> Counter[tuple[str, int, str, int]]:
    """The wires from one box to another: which box, and which of its ends, at both sides."""
    start = {v: (str(g.edge_data(e).value), i) for e in g.edges() for i, v in enumerate(g.target(e))}
    return Counter((*start[v], str(g.edge_data(e).value), i)
                   for e in g.edges() for i, v in enumerate(g.source(e)) if v in start)


class Rewriter(Prover):
    """Rewrites the definition `source` of a program, and the definitions that it leads to."""
    imports: tuple[str, ...] = ('lib.laws', 'lib.run')           # what the proof and the new program need

    def __init__(self, prog: Loaded, source: str, out: str) -> None:
        super().__init__(prog, Runtime(prog))
        self.out, self.source = out, source
        self.order = LAWS                 # the rules to try, in this order
        self.needs: dict[str, Counter[Any]] = {}
        self.first_rules = dict(self.rules)
        self.loop_starts: set[str] = set()
        self.loops: dict[str, tuple[str, Any]] = {}      # start of a loop -> (its new name, its input)
        self.parts: list[Part] = []
        self.whole = Graph()               # the program that is asked for
        self.inside = False                # a block, rather than the whole program
        self.lemma_steps = 0

    def settle(self, steps: list[Step]) -> None:
        g = steps[-1][0]
        while found := self.advance(g):
            g, rule = found
            steps.append((g, rule))
            if len(steps) > MAX_STEPS or g.num_edges() > MAX_BOXES:
                raise ProofFailed('this does not end, or grows too large')

    def advance(self, g: Graph, tidy_only: bool = False) -> Optional[Step]:
        have: Counter[Any] = Counter(names(g))
        have.update(links(g))
        for rule in self.candidates(g, have, tidy_only):
            if isinstance(rule, tuple):
                name, edges = rule
                return self.apply(g, name, edges[0], edges[1:]), name
            if h := self.match(g, rule, have):
                return h, rule
        return None

    def match(self, g: Graph, expr: str, have: Counter[Any]) -> Optional[Graph]:
        """Rewrite at the first place the kernel finds for this rule."""
        rule = self.rules[expr.lstrip('-')]
        if expr[0] == '-':
            rule = rule.converse()
        if expr not in self.needs:
            self.needs[expr] = names(rule.lhs)
            self.needs[expr].update(links(rule.lhs))
        if any(have[x] < k for x, k in self.needs[expr].items()):
            return None                      # a box, or a wire between two boxes, is missing
        for m in match_rule(rule, g):
            for h in dpo(rule, m):
                return h.codomain.copy()
        return None

    def in_parts(self, name: str, start: Graph, steps: list[Step]) -> list[Step]:
        """The same way with fewer steps, and a lemma for each of those that stay in one part of the diagram."""
        count = iter(range(1, len(steps) + 1))

        def rule_of(expr: str) -> Optional[Rule]:
            rule = self.rules.get(expr.lstrip('-'))
            return rule.converse() if rule is not None and expr[0] == '-' else rule
        steps, lemmas = shorten(start, steps, rule_of, lambda: f'{name}_{next(count)}')
        for lemma, rule, text in lemmas:
            self.rules[lemma] = rule
            self.support.append(text)
        return steps

    # --- which rules to try, best first
    def candidates(self, g: Graph, have: Counter[Any], tidy_only: bool) -> Iterator[Try]:
        yield from LAWS if tidy_only else self.order
        yield from self.instances(g, tidy_only)
        if tidy_only:
            return
        yield from self.more(g)
        # only when nothing else applies: open up the next definition
        for e in sorted(g.edges()):
            name = str(g.edge_data(e).value)
            if name not in self.defs or not self.opens(name) or name in self.loop_starts:
                continue
            if not self.is_block(name):
                yield name + '_def'
            elif not self.inside:
                yield self.block(name)

    def more(self, g: Graph) -> Iterator[Try]:
        """Other steps, after the rules in `order`."""
        return iter(())

    def opens(self, name: str) -> bool:
        """Whether the definition of this box may be opened."""
        return True

    def works_out(self, box: str) -> bool:
        """Whether this box is replaced by its answer when its inputs are known."""
        return prim_name(box) in ('eq', 'lt')

    def is_block(self, name: str) -> bool:
        g = self.defs[name]
        return len(g.inputs()) == len(g.outputs()) == 1

    def block(self, name: str) -> str:
        """A block of code, with the boxes of its instructions opened and rewritten.
        That is done once, as a lemma, however often the block is used."""
        rule = name + '_block'
        if rule not in self.rules:
            g = self.defs[name].copy()
            steps = [(g, name + '_def')]
            self.inside = True
            self.settle(steps)
            self.inside = False
            g = steps[-1][0]
            left = box_graph(name, 1, 1)
            self.rules[rule] = Rule(left, g.copy(), rule)
            for h, _ in steps:
                self.need_gens(h)
            if not self.erase_together:
                steps = self.in_parts(rule, left, steps)
            self.support.append(f'rewrite {rule} :\n  {term(left)}' + by_lines(steps, together=self.erase_together))
            self.lemma_steps += len(steps)
        return rule

    def instances(self, g: Graph, tidy_only: bool) -> Iterator[str]:
        """Rules about the constants, programs and discarded boxes in this diagram."""
        def label(v: int) -> tuple[str, int]:
            e = next(iter(g.in_edges(v)), None)
            return ('', 0) if e is None or len(g.target(e)) > 1 else (str(g.edge_data(e).value), len(g.source(e)))

        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            before = [label(v) for v in g.source(e)]
            if box.startswith(self.out + '_arg'):
                yield box + '_def'
            if not before:
                continue
            first, ins = before[0]
            if box == 'del' and first and first != 'copy':
                yield self.drop(first, ins)
            elif box == 'copy' and (first == 'cons' or first and self.const_value(first)[0] or first.startswith('quote.')):
                yield self.dup(first, ins)
            elif tidy_only:
                continue
            elif box == 'run' and first.startswith('quote.'):
                yield self.run_quote(first[len('quote.'):])
            elif box == 'ite' and self.const_value(first)[0]:
                yield self.truth(self.const_value(first)[1])
            elif self.works_out(box):
                known = [self.const_value(l) for l, _ in before]
                if all(k for k, _ in known):
                    yield self.result_of(box, [v for _, v in known])

    # --- the files
    def constants(self, labels: Counter[str]) -> list[str]:
        """The lines that say what the boxes without inputs are."""
        return [f'gen {l} : 0 -> 1' for l in sorted(labels) if l.startswith(('n.', 'quote.'))]

    def program(self, header: str) -> str:
        labels: Counter[str] = Counter()
        for p in self.parts:
            labels += names(p.body)
        imports = [self.imports[1], *self.modules(labels)]
        if imports[0] == 'lib.run' and labels.keys() & BITS:
            imports.append('lib.bits')
        lines = ['# ' + h for h in header.splitlines()] + [f'import {i}' for i in imports] + ['']
        lines += self.constants(labels)
        if len(self.parts) > 1:
            lines += [f'gen {p.name} : {len(p.start.inputs())} -> 1' for p in self.parts]
        lines += ['', *(f'def {p.name} = {term(p.body)}' for p in self.parts)]
        return '\n'.join(lines) + '\n'

    def modules(self, labels: Counter[str]) -> list[str]:
        """Other files that a program with these boxes needs."""
        return []

    def proof(self, header: str, source_module: str) -> str:
        theorems = []
        for p in self.parts:
            lines = [f'theorem {p.name}_def : {term(p.start)} = {term(p.body)}', 'proof']
            # the kernel closes the goal as soon as the two sides meet
            back = until(p.back, p.steps[-1][0]) if p.back else []
            for side, steps in (('LHS', p.steps), ('RHS', back)):
                if steps:
                    lines.append(f'  rewrite {side}' + by_lines(steps, '    '))
            theorems.append('\n'.join([*lines, 'qed', '']))
        theorems.append(f'theorem {self.out}_meaning : {term(self.parts[0].start)} = {term(self.whole)}\nproof\n'
                        f'  rewrite LHS\n    = {term(self.whole)} by {self.out}_spec\nqed\n')
        for p in self.parts:
            self.need_gens(p.body)
        out = ['# ' + h for h in header.splitlines()] + [f'import {source_module}', f'import {self.imports[0]}', '']
        out += [f'gen {n} : {a} -> {b}' for n, (a, b) in self.gens.items()]
        out += ['', *self.support, '', *theorems]
        return '\n'.join(out)

    @property
    def count(self) -> int:
        return self.lemma_steps + sum(len(p.steps) + len(p.back) for p in self.parts)


def stages(name: str, start: Graph, steps: list[Step], lines: list[str]) -> list[Step]:
    """A long way in lemmas of at most STAGE steps, which are added to the lines. What is
    left are the steps from one lemma to the next."""
    if len(steps) <= STAGE:
        return steps
    out: list[Step] = []
    for k in range(0, len(steps), STAGE):
        part, lemma = steps[k:k + STAGE], f'{name}{k // STAGE + 1}'
        lines += [f'rewrite {lemma} :', f'  {term(start)}' + by_lines(part), '']
        start = part[-1][0]
        out.append((start, lemma))
    return out


def pieces(g: Graph) -> int:
    """How many parts of a diagram are not connected to each other."""
    root = {v: v for v in g.vertices()}

    def top(v: int) -> int:
        while root[v] != v:
            v = root[v]
        return v
    for e in g.edges():
        ends = [*g.source(e), *g.target(e)]
        for v in ends[1:]:
            root[top(v)] = top(ends[0])
    return len({top(v) for v in root})


def redraw(g: Graph, once: str = '', without: str = '', keep: Callable[[str], bool] = lambda box: False) -> tuple[Diagram, dict[int, int]]:
    """The graph as a Diagram, in which copies are not boxes, and its wires. Of the box `once`,
    there is only one for each input, and the boxes `without`, which change nothing, are left out.
    The boxes in `keep` stay also if nobody uses what they give, because they may stop the program or never end."""
    made: dict[int, int] = {}
    d = Diagram(len(g.inputs()))
    wire = dict(zip(g.inputs(), d.inputs))
    for e in topological(g):
        box, src = str(g.edge_data(e).value), [wire[v] for v in g.source(e)]
        if box in ('copy', without):
            wire.update({v: src[0] for v in g.target(e)})
        elif box == once and src[0] in made:
            wire[g.target(e)[0]] = made[src[0]]
        elif box != 'del':
            wire.update(zip(g.target(e), d.box(box, src, len(g.target(e)))))
            if keep(box):
                d.stay.update(wire[v] for v in g.target(e))
            if box == once:
                made[src[0]] = wire[g.target(e)[0]]
    return d, wire


def build(d: Diagram, shape: Any, leaves: list[int]) -> int:
    """Draw a shape around the given values, which are used up in order."""
    if shape == '?':
        return leaves.pop(0)
    return d.box(shape[0], [build(d, s, leaves) for s in shape[1:]])[0]
