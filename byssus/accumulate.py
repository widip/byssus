"""Turn a recursion into a loop, with chyp rules.

    f(n) = n * f(n - 1)

leaves a multiplication to do after the call. The loop does it before:
loop(r, n) = r * f(n), so loop(r, n) = (r * n) * f(n - 1) = loop(r * n, n - 1).
The regrouping is a rule of loops.chyp; the steps, kept, are the proof.
"""
from __future__ import annotations

import os
import re
from typing import Optional

from .check import check_file, quick
from .diagram import Diagram, Unsupported, box_graph, term
from .files import Rejected, load_with_rules, ours, rejected
from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .kernel.rule import Rule
from .loader import Loaded, load
from .rewriter import LAWS, Part, Rewriter, names, redraw
from .prove import ProofFailed, Step, by_lines
from .runtime import deeply

MADE = '# Made by byssus loop.'
START = {'mul': 1, 'add': 0}          # the value to start with, which changes nothing


class Accumulator(Rewriter):
    imports = ('lib.loops', 'lib.run')

    def __init__(self, prog: Loaded, source: str, out: str) -> None:
        super().__init__(prog, source, out)
        g = prog.defs[source]
        if len(g.outputs()) != 1:
            raise Unsupported(f'{source} must have one output')
        self.inputs = len(g.inputs())
        self.loop_starts = {source}
        self.order = LAWS

    def run_rules(self) -> None:
        """Try the operations that can be regrouped; keep the one that leaves a loop."""
        why = ''
        for op in START:
            self.op = op
            self.order = [*LAWS, 'regroup_' + op]
            try:
                self.attempt()
                return
            except Unsupported as e:
                why = why or str(e)
        raise Unsupported(why)

    def attempt(self) -> None:
        self.parts, self.support, self.gens = [], [], {}
        self.rules = dict(self.first_rules)
        self.values, self.meaning, self.needs = {}, {}, {}
        self.lemma_steps, self.inside = 0, False
        self.pending: dict[str, str] = {}             # program of the source -> its new version
        self.loop, self.carry = self.out + '_loop', self.out + '_carry'
        n = self.inputs

        d = Diagram(n + 1)
        self.gen(self.loop, n + 1, 1)
        self.add_rule(self.loop + '_spec', box_graph(self.loop, n + 1, 1),
                      d.graph(d.box(self.op, [d.inputs[0], d.box(self.source, d.inputs[1:])[0]])))
        # carry(program, (r, input)) = r * program(input)
        d = Diagram(1)
        program, r, given = d.unpack(d.inputs[0], 3)
        self.gen(self.carry, 1, 1)
        self.add_rule(self.carry + '_def', box_graph(self.carry, 1, 1),
                      d.graph(d.box(self.op, [r, d.box('run', [program, given])[0]])))

        # the function itself: a loop that starts with 1, or with 0 for sums
        d, e = Diagram(n), Diagram(n)
        whole = d.graph(d.box(self.op, [d.value(START[self.op]), d.box(self.source, d.inputs)[0]]))
        body = e.graph(e.box(self.loop, [e.value(START[self.op]), *e.inputs]))
        self.whole = whole
        self.gen(self.out, n, 1)
        self.add_rule(self.out + '_spec', box_graph(self.out, n, 1), whole)
        self.parts.append(Part(self.out, box_graph(self.out, n, 1), [(whole.copy(), self.out + '_spec')],
                               [(self.apply(body, self.loop + '_spec', None), self.loop + '_spec')], body))

        self.todo = [(self.loop, n + 1)]
        self.looped = False
        while self.todo:
            self.define(*self.todo.pop())
        if not self.looped:
            raise Unsupported(f'{self.source} does not call itself in a way that regrouping turns into a loop')
        self.result = self.parts[0].body

    def define(self, name: str, inputs: int) -> None:
        start = box_graph(name, inputs, 1)
        spec = name + '_spec'
        steps: list[Step] = [(self.rules[spec].rhs.copy(), spec)]
        if name == self.loop:
            rule = self.source + '_def'
            steps.append((self.apply(steps[-1][0], rule, None), rule))
        self.settle(steps)
        g = self.tidy(steps[-1][0], steps)
        back: list[Step] = []
        goal, rules = self.cut(g)
        if rules:
            end = goal
            for r in rules:
                end = self.apply(end, r, None)
                back.append((end, r))
            while found := self.advance(end, tidy_only=True):
                end, rule = found
                back.append((end, rule))
            end = self.tidy(end, back)
            if not find_iso(end, g):
                raise ProofFailed(f'{name}: the two sides end up different:\n  {term(g)}\n  {term(end)}')
        self.parts.append(Part(name, start, steps, back, goal))

    def advance(self, g: Graph, tidy_only: bool = False) -> Optional[Step]:
        found = super().advance(g, tidy_only)
        if found or tidy_only:
            return found
        # f(n - 1) * n: the call has to be on the right for the regrouping
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) == self.op:
                left, right = [None if (p := next(iter(g.in_edges(v)), None)) is None else str(g.edge_data(p).value)
                               for v in g.source(e)]
                if left == self.source != right:
                    return self.apply(g, 'turn_' + self.op, e), 'turn_' + self.op
        return None

    def cut(self, g: Graph) -> tuple[Graph, list[str]]:
        """The new body, and the rules that lead back from it."""
        def producer(v: int) -> Optional[int]:
            return next(iter(g.in_edges(v)), None)
        have = names(g)
        if not have[self.source] and not have['run']:
            return g, []                                     # the recursion ends here
        last = producer(g.outputs()[0])
        after = None if last is None or str(g.edge_data(last).value) != self.op else producer(g.source(last)[1])
        box = '' if after is None else str(g.edge_data(after).value)
        if last is None or after is None or have[self.source] + have['run'] > 1 or box not in (self.source, 'run'):
            raise Unsupported(f'{self.source} does more after its call than one {self.op} can hold back')
        d, wire = redraw(g)
        r = wire[g.source(last)[0]]
        if box == self.source:
            self.looped = True
            return d.graph(d.box(self.loop, [r, *(wire[v] for v in g.source(after))])), [self.loop + '_spec']
        chosen, given = g.source(after)
        test = producer(chosen)
        ways = [] if test is None or str(g.edge_data(test).value) != 'ite' else [
            '' if (q := producer(v)) is None else str(g.edge_data(q).value) for v in g.source(test)[1:]]
        if test is None or len(ways) != 2 or not all(w.startswith('quote.') for w in ways):
            raise Unsupported(f'{self.source} runs a program that is not known')
        new = [self.version(w[len('quote.'):]) for w in ways]
        code = d.box('ite', [wire[g.source(test)[0]], *(d.box('quote.' + n, [])[0] for n in new)])[0]
        goal = d.graph(d.box('run', [code, d.box('cons', [r, wire[given]])[0]]))
        return goal, [self.choose_program(new), 'run_pev', self.run_quote(self.carry), self.carry + '_def']

    def version(self, old: str) -> str:
        """The program that does `old` and then the pending operation."""
        if old not in self.pending:
            new = f'{self.loop}_{old.split(".")[-1].split("_")[-1]}'
            if new in self.pending.values():                  # as for f.then and f.else.then
                new = self.loop + '_' + re.sub(r'\W', '_', old)
            self.pending[old] = new
            self.gen(new, 1, 1)
            q = Diagram(0)
            made = q.graph(q.box('pev', [q.box('quote.' + self.carry, [])[0], q.box('quote.' + old, [])[0]]))
            self.add_rule(f'quote_{new}_spec', box_graph('quote.' + new, 0, 1), made)
            g = left = box_graph(new, 1, 1)
            steps: list[Step] = []
            for r in ('-' + self.run_quote(new), f'quote_{new}_spec', 'run_pev', self.run_quote(self.carry),
                      self.carry + '_def'):
                g = self.apply(g, r, None)
                steps.append((g, r))
            self.rules[new + '_spec'] = Rule(left.copy(), g.copy(), new + '_spec')
            self.support.append(f'rewrite {new}_spec :\n  {term(left)}' + by_lines(steps, together=self.erase_together))
            self.todo.append((new, 1))
        return self.pending[old]

    def run_quote(self, target: str) -> str:
        if target in self.defs and len(self.defs[target].inputs()) != 1:
            raise Unsupported(f'{self.source} runs {target}, which takes several inputs')
        return super().run_quote(target)

    def choose_program(self, new: list[str]) -> str:
        """Choosing between two new programs is choosing first, and then holding back."""
        c = Diagram(1)
        w = c.box('ite', [c.inputs[0], *(c.box('quote.' + n, [])[0] for n in new)])
        self.dup('quote.' + self.carry, 0)
        return self.add_lemma(f'choose_{new[0]}', c.graph(w), [
            *(f'quote_{n}_spec' for n in dict.fromkeys(new)), f'-dup_quote.{self.carry}', '-pev_ite'])


def write_loop(source: str, name: str, out: str, folder: str) -> tuple[Accumulator, dict[str, str], str]:
    """Make a loop of the definition `name` in the file `source`, and write it to `folder` with its proof.
    Gives the loop, the two files, and what was proved."""
    paths = {k: os.path.join(folder, out + k) for k in ('.chyp', '_proof.chyp')}
    for p in paths.values():
        ours(p, MADE)

    def rewrite() -> Accumulator:
        o = Accumulator(load_with_rules(source, 'lib.loops'), name, out)
        o.run_rules()
        return o
    o: Accumulator = deeply(rewrite)
    about = f'{MADE[2:]}\n{name} of {os.path.basename(source)}, with nothing left to do after its calls.'
    with open(paths['.chyp'], 'w') as f:
        f.write(o.program(about))
    with open(paths['_proof.chyp'], 'w') as f:
        f.write(o.proof(about, os.path.splitext(os.path.basename(source))[0]))
    if errors := load(paths['.chyp']).errors:
        raise Unsupported(f'a loop made of {name} cannot stand alone: {errors[0][2]}')
    r = quick(lambda: check_file(paths['_proof.chyp']))
    if r.errors and all('not known to end' in msg for _, _, msg in r.errors):          # a simpler choice left out a program that it was given
        raise Unsupported(f'the loop would leave out a program that {name} runs, and that one may never end')
    if not r.ok:
        raise Rejected(rejected(r, 'the proof of a loop'))
    return o, paths, r.meaning
