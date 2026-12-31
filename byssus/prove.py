"""Prove, in chyp, that a specialized program equals the program it came from.

Each function F of the specialized program stands for a call to a source
definition f with part of the input filled in. The proof file introduces F by
exactly that equation (F_spec), and proves that F's body follows from it, from
f's own definition and from the laws in laws.chyp. The search below is not
trusted: it writes down steps, and the chyp kernel checks every one of them.
"""
from __future__ import annotations

import os
import re
from typing import Any, Iterator, Optional
from zlib import crc32

from .diagram import Diagram, Unsupported, atom, box_graph, is_quote, term
from .ends import erasable
from .export import Function, Module, draw, part
from .kernel.graph import Graph
from .kernel.matcher import find_iso, match_rule
from .kernel.rewrite import dpo
from .kernel.rule import Rule
from .loader import PRIMS, Loaded, constant, parse_file, prim_name, topological
from .runtime import Runtime, param_vars
from .values import Name

MAX_BOXES = 1500
MAX_STEPS = 4000


class ProofFailed(Exception):
    pass


Step = tuple[Graph, str]


def until(steps: list[Step], goal: Graph) -> list[Step]:
    for i, (g, _) in enumerate(steps):
        if find_iso(g, goal):
            return steps[:i + 1]
    return steps


ERASING = re.compile(r'copy_del_[lr]|drop_.*|del_.*')
AT_ONCE = 250               # `simp` stops after 255 rewrites, and does not say so


def erased(g: Graph) -> int:
    """How many rewrites it takes at most to erase everything that nobody uses."""
    todo = [g.source(e)[0] for e in g.edges() if str(g.edge_data(e).value) == 'del']
    dead, touched = set(todo), set()
    while todo:
        for e in g.in_edges(todo.pop()):
            touched.add(e)
            if dead.issuperset(g.target(e)):
                todo += [v for v in g.source(e) if v not in dead]
                dead.update(g.source(e))
    return len(touched)


def joined(steps: list[Step]) -> list[Step]:
    """Boxes that are erased one right after the other, erased in one step by chyp's own `simp`."""
    out: list[Step] = []
    run: list[Step] = []
    for g, rule in [*steps, (Graph(), '')]:
        if ERASING.fullmatch(rule):
            run.append((g, rule))
            continue
        while len(run) > 1 and erased(run[0][0]) + 1 > AT_ONCE:
            out.append(run.pop(0))
        if len(run) > 1:
            names = ', '.join(dict.fromkeys(r for _, r in run))
            run = [(run[-1][0], f'simp(+nodefs, +nobound, {names})')]
        out += run
        run = []
        if rule:
            out.append((g, rule))
    return out


def by_lines(steps: list[Step], indent: str = '  ', together: bool = True) -> str:
    """The steps of a proof, as lines of a chyp file."""
    return ''.join(f'\n{indent}= {term(h)} by {r}' for h, r in (joined(steps) if together else steps))


class NamedDiagram(Diagram):
    """Writes known pairs by their names in the proof file."""

    def __init__(self, prover: 'Prover', inputs: int) -> None:
        super().__init__(inputs)
        self.prover = prover

    def value(self, v: Any) -> int:
        return self.box(self.prover.const_label(v), [])[0]


class Prover:
    erase_together = True            # erase boxes together in the lemmas, see `joined`

    def __init__(self, prog: Loaded, rt: Runtime, module: Module) -> None:
        self.prog = prog
        self.rt = rt
        self.module = module
        self.defs = prog.defs
        laws = parse_file(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prelude', 'laws.chyp'))
        self.rules: dict[str, Rule] = {**laws.rules, **prog.state.rules}
        self.gens: dict[str, tuple[int, int]] = {}
        self.support: list[str] = []       # rules and lemmas, in the order they are needed
        self.values: dict[Any, str] = {}   # known pairs that have a name
        self.value_names = 'val'
        self.meaning: dict[str, Any] = {}  # constant generator -> value
        self.lemmas: dict[tuple[str, str], str] = {}
        self.functions = {f.name: f for f in module.functions}
        self.endings: Optional[tuple[dict[str, str], dict[str, set[tuple[int, ...]]]]] = None

    # --- the proof file
    def run(self, header: str, source_module: str, source: str, known: list[Any]) -> str:
        theorems = []
        for f in self.module.functions:
            self.introduce(f)
        for yes, no in self.module.choices:
            self.choice_lemma(yes, no)
        for f in self.module.functions:
            theorems.append(self.theorem(f))
        theorems.append(self.meaning_theorem(source, known))
        out = ['# ' + h if h else '#' for h in header.splitlines()]
        out.append(f'import {source_module}')
        if 'run_pev' not in self.prog.state.rules:
            out.append('import lib.laws')
        elif 'ite_0' not in self.prog.state.rules:       # a program that only knows lib/pure
            out.append('import lib.machine.laws')
        out.append('')
        out += [f'gen {n} : {a} -> {b}' for n, (a, b) in self.gens.items()]
        out += ['', *self.support, '', *theorems]
        return '\n'.join(out) + '\n'

    def gen(self, name: str, ins: int, outs: int) -> None:
        if name not in self.prog.state.graphs and name not in PRIMS:
            self.gens.setdefault(name, (ins, outs))

    def need_gens(self, g: Graph) -> None:
        for e in g.edges():
            ed = g.edge_data(e)
            self.gen(str(ed.value), len(ed.s), len(ed.t))

    def add_rule(self, name: str, lhs: Graph, rhs: Graph) -> str:
        if name not in self.rules:
            self.need_gens(lhs)
            self.need_gens(rhs)
            self.rules[name] = Rule(lhs, rhs, name)
            self.support.append(f'rule {name} : {term(lhs)} = {term(rhs)}')
        return name

    def add_lemma(self, name: str, start: Graph, by: list[str]) -> str:
        """Prove a lemma by applying the given rules once each, at any places that work."""
        if name in self.rules:
            return name
        self.need_gens(start)
        steps = self.chain(start, by)
        if steps is None:
            raise ProofFailed(f'{name}: no way to apply {", ".join(by)} to {term(start)}')
        g = steps[-1][0]
        self.rules[name] = Rule(start.copy(), g.copy(), name)
        body = by_lines(steps, together=self.erase_together)
        self.support.append(f'rewrite {name} :\n  {term(start)}{body}')
        return name

    def may_not_end(self, label: str) -> bool:
        if label not in self.defs:
            return prim_name(label) in ('run', 'stop')
        if self.endings is None:
            self.endings = erasable(self.rt.prog.codes, {})
        bad, needs = self.endings
        return label in bad or bool(needs.get(label))

    # --- rules about particular constants and definitions, made when needed
    def const_value(self, label: str) -> tuple[bool, Any]:
        if label in self.meaning:
            return True, self.meaning[label]
        if label in self.defs or label in self.functions:
            return False, None
        c = constant(label)
        if c is None:
            return False, None
        if isinstance(c, Name):
            if c.name not in self.rt.quotes:
                return False, None      # quotes of the new functions are not data here
            c = self.rt.quotes[c.name]
        return True, c

    def const_label(self, v: Any) -> str:
        """The generator for a value. Pairs get a definition of their own."""
        if not isinstance(v, tuple) or is_quote(v):
            label = atom(v)
            self.gen(label, 0, 1)
            return label
        if v not in self.values:
            parts = [self.const_label(v[0]), self.const_label(v[1])]
            label = f'{self.value_names}{len(self.values) + 1}'
            self.values[v] = label
            self.meaning[label] = v
            d = Diagram(0)
            w = d.box('cons', [d.box(parts[0], [])[0], d.box(parts[1], [])[0]])
            g = d.graph(w)
            self.rules[label + '_def'] = Rule(box_graph(label, 0, 1), g, label + '_def')
            self.support.append(f'def {label} = {term(g)}')
        return self.values[v]

    def dup(self, label: str, ins: int) -> str:
        name = 'copy_assoc_op' if label == 'assoc' else 'copy_' + label
        if label in PRIMS and name in self.rules:
            return name
        return self.natural('dup_' + label, label, ins, 'copy')

    def drop(self, label: str, ins: int) -> str:
        name = 'del_assoc_op' if label == 'assoc' else 'del_' + label
        if label in PRIMS and name in self.rules:
            return name
        name = 'drop_' + label
        if name not in self.rules and label in self.defs and label not in self.rt.tr.cyclic:
            self.prove_drop(name, label)
        return self.natural(name, label, ins, 'del')

    def prove_drop(self, name: str, label: str) -> None:
        """Erasing a definition is erasing its inputs, because all that it is made of can be erased.
        Where that is not seen, such as for a program that is only known while running, nothing is added."""
        d = Diagram(len(self.defs[label].inputs()))
        for w in d.box(label, d.inputs, len(self.defs[label].outputs())):
            d.box('del', [w], 0)
        g = start = d.graph([])
        steps: list[Step] = []
        rule = label + '_def'
        while rule:
            g = self.apply(g, rule, None)
            steps.append((g, rule))
            rule = self.unused(g)
        if any(str(g.edge_data(e).value) != 'del' for e in g.edges()):
            return
        self.need_gens(start)
        for h, _ in steps:
            self.need_gens(h)
        self.rules[name] = Rule(start.copy(), g.copy(), name)
        self.support.append(f'rewrite {name} :\n  {term(start)}' + by_lines(steps, together=self.erase_together))

    def unused(self, g: Graph) -> str:
        """The rule that erases some box that nobody uses, or ''."""
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) == 'del' and (f := next(iter(g.in_edges(g.source(e)[0])), None)) is not None:
                box = str(g.edge_data(f).value)
                if box == 'copy':
                    return 'copy_del_l' if g.target(f)[0] == g.source(e)[0] else 'copy_del_r'
                if len(g.target(f)) == 1 and prim_name(box) != 'run':
                    return self.drop(box, len(g.source(f)))
        return ''

    def natural(self, name: str, label: str, ins: int, what: str) -> str:
        if name in self.rules:
            return name
        left, right = Diagram(ins), Diagram(ins)
        w = left.box(label, left.inputs)[0]
        if what == 'copy':
            return self.add_rule(name, left.graph([w, w]),
                                 right.graph([right.box(label, right.inputs)[0] for _ in range(2)]))
        left.box('del', [w], 0)
        return self.add_rule(name, left.graph([]), right.graph([]))

    def run_quote(self, target: str) -> str:
        left = Diagram(1)
        w = left.box('run', [left.box('quote.' + target, [])[0], left.inputs[0]])
        return self.add_rule('run_quote_' + target, left.graph(w), box_graph(target, 1, 1))

    # --- the new functions
    def introduce(self, f: Function) -> None:
        if f.origin is None:
            raise Unsupported(f'{f.name} does not come from a single call')
        self.gen(f.name, f.inputs, 1)
        left = box_graph(f.name, f.inputs, 1)
        if f.origin[0] == 'call':
            _, source, params = f.origin
            d = NamedDiagram(self, f.inputs)
            env = dict(zip(param_vars(params), d.inputs))
            self.add_rule(f.name + '_spec', left, d.graph([self.source_call(d, source, params, env)]))
            return
        # a branch: "first g, then the source branch", as a program and as a function
        _, source, arg, order = f.origin
        pre = self.argument_box(f)
        self.add_rule(f'quote_{f.name}_spec', box_graph('quote.' + f.name, 0, 1), self.composed(pre, source))
        rq = self.run_quote(f.name)
        name = f.name + '_spec'
        g = left
        steps: list[Step] = []
        for r in ('-' + rq, f'quote_{f.name}_spec', 'run_comp', self.run_quote(pre), self.run_quote(source)):
            g = self.apply(g, r, None)
            steps.append((g, r))
        self.rules[name] = Rule(left.copy(), g.copy(), name)
        self.support.append(f'rewrite {name} :\n  {term(left)}' + by_lines(steps, together=self.erase_together))

    def composed(self, first: str, second: str) -> Graph:
        d = Diagram(0)
        return d.graph(d.box('comp', [d.box('quote.' + first, [])[0], d.box('quote.' + second, [])[0]]))

    def argument_box(self, f: Function) -> str:
        """The program that builds a branch's argument from the wires it was given."""
        assert f.origin is not None
        _, _, arg, order = f.origin
        base = f.name.replace('_else', '_then')
        name = base.replace('_then', '_arg')
        if name + '_def' not in self.rules:
            self.gen(name, 1, 1)
            d = NamedDiagram(self, 1)
            wires = d.unpack(d.inputs[0], len(order))
            g = d.graph([draw(d, arg, dict(zip(order, wires)))])
            self.add_rule(name + '_def', box_graph(name, 1, 1), g)
        return name

    def source_call(self, d: Diagram, source: str, params: Any, env: dict[int, int]) -> int:
        n, m = len(self.defs[source].inputs()), len(self.defs[source].outputs())
        args = []
        s = params
        for i in range(n):
            if i == n - 1:
                args.append(draw(d, s, env))
            else:
                args.append(draw(d, part(s, 'fst'), env))
                s = part(s, 'snd')
        return d.pack(d.box(source, args, m))

    def choice_lemma(self, yes: str, no: str) -> None:
        """Choosing between two new branches is choosing between the source branches."""
        d = Diagram(1)
        w = d.box('ite', [d.inputs[0], d.box('quote.' + yes, [])[0], d.box('quote.' + no, [])[0]])
        pre = self.argument_box(self.functions[yes])
        if self.argument_box(self.functions[no]) != pre:
            raise Unsupported('the two branches get different arguments')
        self.dup('quote.' + pre, 0)
        self.lemmas[(yes, no)] = self.add_lemma(
            f'choose_{yes}', d.graph(w),
            [f'quote_{yes}_spec', f'quote_{no}_spec', f'-dup_quote.{pre}', '-comp_ite'])

    # --- one theorem per function
    def theorem(self, f: Function) -> str:
        assert f.origin is not None
        start = box_graph(f.name, f.inputs, 1)
        g = self.apply(start, f.name + '_spec', None)
        left: list[Step] = [(g, f.name + '_spec')]
        if f.origin[0] == 'branch':
            src = f.origin[1]
            g = self.apply(g, src + '_def', None)
            left.append((g, src + '_def'))
            left_end = self.normalize(g, left, unfold_all=False)
        else:
            src = f.origin[1]
            g = self.apply(g, src + '_def', None)
            left.append((g, src + '_def'))
            # The entry itself is driven like a branch: see smix.
            left_end = self.normalize(g, left, unfold_all=src in self.rt.tr.cyclic)
        return self.write_theorem(f'{f.name}_def', start, left_end, left, f.body)

    def meaning_theorem(self, source: str, known: list[Any]) -> str:
        """The whole program is the source definition with the known inputs filled in."""
        f = self.functions[self.module.name]
        n = len(self.defs[source].inputs())
        d = NamedDiagram(self, 1)
        if n == 1:
            args = [d.box('cons', [d.value(known[0]), d.inputs[0]])[0]]
        else:
            args = [d.value(v) for v in known] + d.unpack(d.inputs[0], n - len(known))
        whole = d.graph([d.pack(d.box(source, args, len(self.defs[source].outputs())))])
        start = box_graph(f.name, f.inputs, 1)
        g = self.apply(start, f.name + '_spec', None)
        left: list[Step] = [(g, f.name + '_spec')]
        left_end = self.normalize(g, left, unfold_all=False)
        return self.write_theorem(f'{f.name}_meaning', start, left_end, left, whole)

    def write_theorem(self, name: str, start: Graph, left_end: Graph, left: list[Step], goal: Graph) -> str:
        """start = goal, given the steps from start and searching for those from goal."""
        self.need_gens(goal)
        right: list[Step] = []
        right_end = self.normalize(goal.copy(), right, unfold_all=False)
        if not find_iso(left_end, right_end):
            raise ProofFailed(f'{name}: the two sides end up different:\n  {term(left_end)}\n  {term(right_end)}')
        # the kernel closes the goal as soon as the two sides meet
        left = until(left, goal)
        if find_iso(left[-1][0], goal):
            right = []
        right = until(right, left[-1][0])
        lines = [f'theorem {name} : {term(start)} = {term(goal)}', 'proof']
        for side, steps in (('LHS', left), ('RHS', right)):
            if steps:
                lines.append(f'  rewrite {side}' + by_lines(steps, '    '))
        lines += ['qed', '']
        return '\n'.join(lines)

    # --- rewriting
    def chain(self, g: Graph, by: list[str]) -> Optional[list[Step]]:
        if not by:
            return []
        for h in self.results(g, by[0]):
            rest = self.chain(h, by[1:])
            if rest is not None:
                return [(h, by[0]), *rest]
        return None

    def apply(self, g: Graph, expr: str, edge: Optional[int], also: tuple[int, ...] = ()) -> Graph:
        """Rewrite g by a rule, at the place that uses the given boxes."""
        want = set(also) | ({edge} if edge is not None else set())
        for h in self.results(g, expr, want):
            return h
        raise ProofFailed(f'{expr} does not apply to {term(g)}')

    def results(self, g: Graph, expr: str, want: Optional[set[int]] = None) -> Iterator[Graph]:
        rule = self.rules[expr.lstrip('-')]
        if expr[0] == '-':
            rule = rule.converse()
        for m in match_rule(rule, g):
            # a box of `g` may have other wires than the box of the rule with its name: here, a program that `run` gives one pair has one input
            if any((len(m.domain.source(e)), len(m.domain.target(e))) != (len(g.source(f)), len(g.target(f))) for e, f in m.edge_map.items()):
                continue
            if not want or want <= m.edge_image:
                for h in dpo(rule, m):
                    yield h.codomain.copy()

    def normalize(self, g: Graph, steps: list[Step], unfold_all: bool) -> Graph:
        chosen: set[int] = set()   # `run` boxes whose program was picked by a known test
        while True:
            found = self.next_step(g, unfold_all, chosen)
            if found is None:
                break
            rule, edge, also = found
            g = self.apply(g, rule, edge, also)
            steps.append((g, rule))
            if len(steps) > MAX_STEPS or g.num_edges() > MAX_BOXES:
                raise ProofFailed('the proof grows too large')
        return self.sort_copies(g, steps)

    def next_step(self, g: Graph, unfold_all: bool, chosen: set[int]) -> Optional[tuple[str, int, tuple[int, ...]]]:
        later: Optional[tuple[str, int, tuple[int, ...]]] = None   # unfoldings
        last: Optional[tuple[str, int, tuple[int, ...]]] = None    # duplication

        def producer(v: int) -> Optional[int]:
            return next(iter(g.in_edges(v)), None)

        def consumer(v: int) -> Optional[int]:
            return next(iter(g.out_edges(v)), None)

        def label(e: Optional[int]) -> str:
            return '' if e is None else str(g.edge_data(e).value)

        for e in sorted(g.edges()):
            name = label(e)
            src = [producer(v) for v in g.source(e)]
            if name in self.functions:
                return name + '_spec', e, ()
            if name + '_def' in self.rules and name not in self.defs and name not in self.meaning:
                return name + '_def', e, ()        # argument boxes
            if name in self.defs:
                if unfold_all or name not in self.rt.tr.cyclic:
                    later = later or (name + '_def', e, ())
                continue
            is_const, _ = self.const_value(name)
            if is_const:
                continue
            prim = prim_name(name)
            if prim is not None and name != prim:
                raise Unsupported(f'{name}: import lib.run without "as" in files you want proofs about')
            if prim == 'dyn':
                return 'dyn_id', e, ()
            if prim == 'copy':
                for i, v in enumerate(g.target(e)):
                    c = consumer(v)
                    if label(c) == 'del':
                        return ('copy_del_l' if i == 0 else 'copy_del_r'), e, (c,) if c is not None else ()
            if prim in ('copy', 'del'):
                p = src[0]
                if p is None or label(p) == 'copy':
                    continue
                if len(g.target(p)) != 1:
                    continue
                pl = label(p)
                if pl in self.functions or (pl in self.defs and (unfold_all or pl not in self.rt.tr.cyclic)):
                    continue      # unfold it first
                if prim == 'del' and self.may_not_end(pl):
                    continue      # it stays, and is erased on both sides
                r = (self.dup if prim == 'copy' else self.drop)(pl, len(g.source(p)))
                if prim == 'del':
                    return r, e, (p,)
                if self.const_value(pl)[0]:
                    return r, e, (p,)
                last = last or (r, e, (p,))
                continue
            known = [self.const_value(label(p)) if p is not None else (False, None) for p in src]
            deps = tuple(p for p in src if p is not None)
            if prim in ('fst', 'snd', 'pairp'):
                p = src[0]
                if label(p) == 'cons':
                    return prim + '_cons', e, deps
                if known[0][0]:
                    return self.fact(prim, [known[0][1]]), e, deps
            elif prim == 'cons':
                if all(k for k, _ in known):
                    both = (known[0][1], known[1][1])
                    if is_quote(both):
                        raise Unsupported('the program takes a quoted program apart')
                    return f'-{self.const_label(both)}_def', e, deps
            elif prim == 'run':
                pl = label(src[0])
                if pl in ('pev', 'comp'):
                    assert src[0] is not None
                    return 'run_' + pl, e, (src[0],)
                if pl.startswith('quote.') and src[0] is not None:
                    target = pl[len('quote.'):]
                    if e in chosen and target not in self.rt.tr.branch_cyclic and target in self.defs:
                        # The choice was known, so the branch itself is driven.
                        return self.unfolded_quote(target), e, (src[0],)
                    return self.run_quote(target), e, (src[0],)
            elif prim == 'ite':
                pair = (label(src[1])[6:], label(src[2])[6:])
                if pair in self.lemmas:
                    return self.lemmas[pair], e, tuple(p for p in src[1:] if p is not None)
                if known[0][0]:
                    c = consumer(g.target(e)[0])
                    if label(c) == 'run' and c is not None and g.source(c)[0] == g.target(e)[0]:
                        chosen.add(c)
                    assert src[0] is not None
                    return self.truth(known[0][1]), e, (src[0],)
            elif prim is not None and all(k for k, _ in known):
                if prim in ('pev', 'comp', 'stop', 'checked'):
                    continue
                return self.fact(prim, [v for _, v in known]), e, deps
        return later or last

    def unfolded_quote(self, target: str) -> str:
        name = f'run_quote_{target}_def'
        if name not in self.rules:
            self.run_quote(target)
            d = Diagram(1)
            w = d.box('run', [d.box('quote.' + target, [])[0], d.inputs[0]])
            self.add_lemma(name, d.graph(w), ['run_quote_' + target, target + '_def'])
        return name

    def truth(self, v: Any) -> str:
        label = self.const_label(v)
        if v == 0 and not isinstance(v, tuple):
            return 'ite_0'
        if v == 1 and not isinstance(v, tuple):
            return 'ite_1'
        left, right = Diagram(2), Diagram(2)
        w = left.box('ite', [left.box(label, [])[0], *left.inputs])
        return self.add_rule('true_' + label, left.graph(w), right.graph([right.inputs[0]]))

    def fact(self, op: str, args: list[Any]) -> str:
        """What an operation gives on known values. On a named pair this is a
        lemma; arithmetic and comparison are rules, which `byssus check`
        confirms by running them."""
        labels = [self.const_label(a) for a in args]
        name = f'{op}_{"_".join(labels)}'
        if name in self.rules:
            return name
        d = Diagram(0)
        w = d.box(op, [d.box(l, [])[0] for l in labels])
        left = d.graph(w)
        x = args[0] if len(args) == 1 else (args[0], args[1])
        if op in ('fst', 'snd', 'pairp') and isinstance(x, tuple) and not is_quote(x):
            a, b = self.const_label(x[0]), self.const_label(x[1])
            drops = {'fst': [b], 'snd': [a], 'pairp': [a, b]}[op]
            return self.add_lemma(name, left, [labels[0] + '_def', op + '_cons', *[self.drop(l, 0) for l in drops]])
        if op in ('fst', 'snd') and is_quote(x):
            raise Unsupported('the program takes a quoted program apart')
        result = self.rt.op(op, x)
        r = Diagram(0)
        return self.add_rule(name, left, r.graph(r.box(self.const_label(result), [])))

    def result_of(self, box: str, args: list[Any]) -> str:
        """What a definition or an operation gives on known values: a rule, confirmed by running it."""
        labels = [self.const_label(a) for a in args]
        name = f'{box}_{"_".join(labels)}'
        if name not in self.rules:
            left, right = Diagram(0), Diagram(0)
            w = left.box(box, [left.box(l, [])[0] for l in labels])
            v = self.rt.call(box, args) if box in self.rt.codes else self.rt.op(prim_name(box) or box, tuple(args))
            self.add_rule(name, left.graph(w), right.graph(right.box(self.const_label(v), [])))
        return name

    # --- looking around in a diagram
    def label(self, g: Graph, v: int) -> str:
        e = next(iter(g.in_edges(v)), None)
        return '' if e is None else str(g.edge_data(e).value)

    def copies(self, g: Graph, v: int) -> list[tuple[int, int]]:
        """The copy boxes above a wire, from the top, and which way they go to it."""
        up: list[tuple[int, int]] = []
        while (e := next(iter(g.in_edges(v)), None)) is not None and str(g.edge_data(e).value) == 'copy':
            up.append((e, list(g.target(e)).index(v)))
            v = g.source(e)[0]
        return up[::-1]

    def tidy(self, g: Graph, steps: list[Step]) -> Graph:
        """Draw the copies of each value in one fixed way, so that diagrams can be compared."""
        while True:
            found = self.untidy(g)
            if found is None:
                return g
            rule, edges = found
            g = self.apply(g, rule, edges[0], edges[1:])
            steps.append((g, rule))

    def untidy(self, g: Graph) -> Optional[tuple[str, tuple[int, ...]]]:
        def copy_at(v: int) -> Optional[int]:
            e = next(iter(g.out_edges(v)), None)
            return e if e is not None and str(g.edge_data(e).value) == 'copy' else None
        rank = self.ranks(g)
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != 'copy':
                continue
            a, b = g.target(e)
            inner = copy_at(a)
            if inner is not None:
                return 'copy_assoc', (e, inner)
            after = copy_at(b)
            if after is None:
                if rank[a] > rank[b]:
                    return '-copy_comm', (e,)
            elif copy_at(g.target(after)[0]) is None and rank[a] > rank[g.target(after)[0]]:
                return 'copy_swap', (e, after)
        return None

    # --- after normalizing, copies sit only on inputs; put their ends in a fixed order
    def sort_copies(self, g: Graph, steps: list[Step]) -> Graph:
        def step(rule: str, edge: int, also: tuple[int, ...]) -> None:
            nonlocal g
            g = self.apply(g, rule, edge, also)
            steps.append((g, rule))

        def out_copy(v: int) -> Optional[int]:
            e = next(iter(g.out_edges(v)), None)
            return e if e is not None and str(g.edge_data(e).value) == 'copy' else None

        for i in range(len(g.inputs())):
            while True:
                chain: list[int] = []
                e = out_copy(g.inputs()[i])
                bad = None
                while e is not None:
                    chain.append(e)
                    a, b = g.target(e)
                    inner = out_copy(a)
                    if inner is not None:
                        bad = (e, inner)
                        break
                    e = out_copy(b)
                if bad:
                    step('copy_assoc', bad[0], (bad[1],))
                    continue
                if not chain:
                    break
                rank = self.ranks(g)
                ends = [g.target(c)[0] for c in chain] + [g.target(chain[-1])[1]]
                k = next((j for j in range(len(ends) - 1) if rank[ends[j]] > rank[ends[j + 1]]), None)
                if k is None:
                    break
                if k == len(chain) - 1:
                    step('-copy_comm', chain[k], ())
                else:
                    step('copy_swap', chain[k], (chain[k + 1],))
        return g

    def sums(self, g: Graph) -> dict[int, int]:
        """A number for each wire, the same for wires that are made in the same way."""
        out = {v: crc32(f'in {i}'.encode()) for i, v in enumerate(g.inputs())}
        for e in topological(g):
            label = str(g.edge_data(e).value)
            for i, v in enumerate(g.target(e)):
                out[v] = out[g.source(e)[0]] if label == 'copy' else crc32(repr((label, i, [out[w] for w in g.source(e)])).encode())
        return out

    def ranks(self, g: Graph) -> dict[int, int]:
        rank: dict[int, int] = {}
        # programs whose result is erased come after the outputs, in an order that depends only on what they are
        gone = [g.source(e)[0] for e in g.edges() if str(g.edge_data(e).value) == 'del']
        if len(gone) > 1:
            sums = self.sums(g)
            gone.sort(key=lambda v: sums[v])
        todo = list(reversed([*g.outputs(), *gone]))
        while todo:
            v = todo.pop()
            if v in rank:
                continue
            rank[v] = len(rank)
            for e in g.in_edges(v):
                todo.extend(reversed(g.source(e)))
        # wires that lead to no output (discarded) come last
        for v in sorted(g.vertices()):
            rank.setdefault(v, len(rank))
        return rank
