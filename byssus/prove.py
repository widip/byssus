"""Proofs in chyp: rules and lemmas that are made when a proof needs them, and the steps that use them (`Prover`, which rewriter.py and
x86/memory.py build on), and the proof that a specialized program equals the program it came from (`proof_text`, whose search is in proving.py).

Nothing here is trusted: it writes down steps, and the chyp kernel checks every one of them.
"""
from __future__ import annotations

import os
import re
from typing import Any, Iterator, Optional
from zlib import crc32

from . import proving
from .backed import as_list, items
from .diagram import Diagram, Unsupported, atom, box_graph, is_quote, term
from .ends import erasable
from .export import Module, told_value
from .kernel.graph import Graph
from .kernel.matcher import find_iso, match_rule
from .kernel.rewrite import dpo
from .kernel.rule import Rule
from .loader import PRIMS, Loaded, constant, parse_file, prim_name, topological
from .runtime import Runtime
from .values import Name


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


class Prover:
    erase_together = True            # erase boxes together in the lemmas, see `joined`

    def __init__(self, prog: Loaded, rt: Runtime) -> None:
        self.prog = prog
        self.rt = rt
        self.defs = prog.defs
        laws = parse_file(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prelude', 'laws.chyp'))
        self.rules: dict[str, Rule] = {**laws.rules, **prog.state.rules}
        self.gens: dict[str, tuple[int, int]] = {}
        self.support: list[str] = []       # rules and lemmas, in the order they are needed
        self.values: dict[Any, str] = {}   # known pairs that have a name
        self.value_names = 'val'
        self.meaning: dict[str, Any] = {}  # constant generator -> value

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

    # --- rules about particular constants and definitions, made when needed
    def const_value(self, label: str) -> tuple[bool, Any]:
        if label in self.meaning:
            return True, self.meaning[label]
        if label in self.defs:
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

    def composed(self, first: str, second: str) -> Graph:
        d = Diagram(0)
        return d.graph(d.box('comp', [d.box('quote.' + first, [])[0], d.box('quote.' + second, [])[0]]))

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


# ------------------------------------------------ the same search in proving.py, for `byssus specialize`
WHY = {'constant': 'a program that is not one of the source\'s is kept as data', 'origin': 'a function does not come from a single call',
       'apart': 'the program takes a quoted program apart', 'large': 'the proof grows too large', 'different': 'the two sides end up different'}
MADE_NAMES = ('val', 'dup_', 'drop_', 'true_', 'run_quote_', *(op + '_' for op in PRIMS))


def told_definitions(prog: Loaded, rt: Runtime, names: list[str]) -> Any:
    """What these definitions use, as proving.py wants them."""
    order: dict[str, int] = {}
    todo = list(reversed(names))
    while todo:
        n = todo.pop()
        if n in order or n not in prog.defs:
            continue
        order[n] = len(order) + 1
        g = prog.defs[n]
        todo += [str(g.edge_data(e).value).removeprefix('quote.') for e in sorted(g.edges(), reverse=True)]
    bad, needs = erasable({n: rt.prog.codes[n] for n in order}, {})

    def label(x: str) -> Any:
        if x in order:
            return 'def', (order[x], x)
        c = constant(x)
        if c is None:
            if prim_name(x) != x:
                raise Unsupported(f'{x}: import lib.run without "as" in files you want proofs about')
            return x
        if isinstance(c, Name):
            return 'quoted', (('def', (order[c.name], c.name)) if c.name in order else c.name)
        return 'value', told_value(c)

    def told(n: str) -> Any:
        g = prog.defs[n]
        boxes = as_list((label(str(d.value)), (as_list(d.s), as_list(d.t))) for d in map(g.edge_data, sorted(g.edges())))
        flags = int(n in rt.tr.cyclic), (int(n in rt.tr.branch_cyclic), int(n in bad or bool(needs.get(n))))
        return n, (flags, (as_list(g.inputs()), (as_list(g.outputs()), boxes)))
    return as_list(map(told, order))


def proof_text(prog: Loaded, rt: Runtime, module: Module, header: str, source_module: str, source: str, known: list[Any]) -> str:
    """The proof file for a specialized program."""
    laws = parse_file(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prelude', 'laws.chyp'))
    rules = {**laws.rules, **prog.state.rules}
    called = [f.origin[1] for f in module.functions if f.origin]
    values: list[Any] = list(known)
    while values:
        v = values.pop()
        if isinstance(v, tuple):
            values += [] if is_quote(v) else [v[0], v[1]]
            called += [v[1].name] if is_quote(v) else []
    there = as_list(as_list(r.encode()) for r in rules if r.startswith(MADE_NAMES))
    can = [as_list(p for p in PRIMS if f'{what}_{"assoc_op" if p == "assoc" else p}' in rules) for what in ('copy', 'del')]
    why, text = proving.proof(told_definitions(prog, rt, [source, *called]), (there, (can[0], can[1])), (source, as_list(map(told_value, known))),
                              module.found, as_list(module.name.encode()))
    if why:
        raise ProofFailed(WHY[why])
    out = ['# ' + h if h else '#' for h in header.splitlines()] + [f'import {source_module}']
    if 'run_pev' not in prog.state.rules:
        out.append('import lib.laws')
    elif 'ite_0' not in prog.state.rules:       # a program that only knows lib/pure
        out.append('import lib.machine.laws')
    return '\n'.join(out) + '\n' + bytes(items(text)).decode()
