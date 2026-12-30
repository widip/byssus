"""Turn a proof about unknown constants into one about inputs.

It is easier to find a proof about pointers when each is a box without inputs: p.1 can be copied, moved and named
like a number. Nothing is known about the constant a.1 that p.1 is made of, so what is proved holds for every
number. This module says that in Chyp. Every a.k becomes a wire, the k-th pointer, which is copied to all the boxes
that need it, and each step of the proof is written out again for diagrams with these wires.

A diagram here is a graph, and for each wire the list of places it goes to. The copies are always drawn as a comb,
copy ; id * copy ; ..., and a rule that needs several places gets the last ones, which are a comb of their own. So
between two steps the places are moved with the laws of `copy`, and the kernel checks that like the rest.
"""
from __future__ import annotations

import re
from typing import Callable, Iterator, Optional, Protocol

from lark import UnexpectedInput

from ..diagram import term
from ..kernel import parser as kparser
from ..kernel.graph import Graph, gen
from ..kernel.matcher import find_iso
from ..kernel.rule import Rule
from ..kernel.state import State
from ..loader import PRIMS
from ..local import leading, shorten
from ..prove import ProofFailed, Step

Leaf = tuple[int, int]                    # a box, and which of its new inputs
Places = dict[int, list[Leaf]]
Side = tuple[Graph, Places]
Extra = tuple[int, ...]                   # the wires that this side of a rule does not need: it erases them
FREE = re.compile(r'a\.(\d+)')


class Found(Protocol):
    """What a prover found out."""
    rules: dict[str, Rule]                    # what it proved and assumed
    gens: dict[str, tuple[int, int]]          # boxes that nothing is known about

    @property
    def boxes(self) -> dict[str, Graph]: ...  # all others


def read(state: State, text: str, boxes: dict[str, tuple[int, int]]) -> Graph:
    """The graph of a term. A box that is not in the state is one of these, or else a constant."""
    for name in re.findall(r'[A-Za-z_][\w.]*', text):
        if name not in state.graphs and name not in ('id', 'id0', 'sw'):
            ins, outs = PRIMS.get(name) or boxes.get(name) or (0, 1)
            state.graphs[name] = gen(name, [(None, 1)] * ins, [(None, 1)] * outs)
    try:
        g = state.transform(kparser.GRAMMAR.parse('let x = ' + text).children[0].children[1])       # type: ignore[union-attr]
    except UnexpectedInput:
        g = None
    if g is None or state.errors:
        raise ProofFailed(state.errors[0][2] if state.errors else f'{text[:80]} is no term')
    return g.copy()


class Wires:
    def __init__(self, prover: Found, order: list[int]) -> None:
        self.p = prover
        self.order = order                           # the wires, in the order in which every box gets them
        self.needs: dict[str, tuple[int, ...]] = {f'a.{k}': (k,) for k in order}         # box -> the wires it gets
        self.rules: dict[str, tuple[Side, Side]] = {}
        self.extra: dict[str, tuple[Extra, Extra]] = {}
        self.at: dict[str, list[int]] = {}           # box -> where its new inputs go among all its inputs, if not last
        self.state: Optional[State] = None
        self.combs: dict[str, str] = {}              # lemmas that bring copies in another order, in one step
        self.drawn: dict[str, Rule] = {}             # rules as they are written, with an input for each wire
        self.locals: list[str] = []                  # lemmas about a part of a diagram, for the next proof to be written
        self.count = 0

    # --- which boxes get wires
    def of(self, g: Graph) -> tuple[int, ...]:
        found = {k for e in g.edges() for k in self.needs.get(str(g.edge_data(e).value), ())}
        return tuple(k for k in self.order if k in found)

    def places(self, g: Graph) -> Places:
        """Where each wire goes, in the order of the boxes."""
        out: Places = {k: [] for k in self.order}
        for e in g.edges():
            for i, k in enumerate(self.needs.get(str(g.edge_data(e).value), ())):
                out[k].append((e, i))
        return out

    # --- drawing it
    def draw(self, g: Graph, places: Places, wires: tuple[int, ...], at: Optional[list[int]] = None) -> Graph:
        """The graph with an input for each of these wires, last or at the given places among all inputs."""
        h = g.copy()
        ends: dict[Leaf, int] = {}
        tops = []

        def comb(leaves: list[Leaf]) -> int:
            v = top = h.add_vertex()
            for leaf in leaves[:-1]:
                a, b = h.add_vertex(), h.add_vertex()
                h.add_edge([v], [a, b], 'copy')
                ends[leaf], v = a, b
            if leaves:
                ends[leaves[-1]] = v
            else:
                h.add_edge([v], [], 'del')
            return top
        for k in wires:
            tops.append(comb(places[k]))
        merge: list[tuple[int, int]] = []
        for e in list(h.edges()):
            box = str(h.edge_data(e).value)
            if box not in self.needs:
                continue
            src, tgt = list(h.source(e)), list(h.target(e))
            new = [ends[e, i] for i in range(len(self.needs[box]))]
            h.remove_edge(e)
            if FREE.fullmatch(box):
                merge.append((new[0], tgt[0]))        # the constant is the wire itself
                continue
            h.add_edge(self.mixed(src, new, self.at.get(box)), tgt, box)
        h.set_inputs(self.mixed(h.inputs(), tops, at))
        for v, w in merge:
            h.merge_vertices(v, w)
        return h

    @staticmethod
    def mixed(old: list[int], new: list[int], at: Optional[list[int]]) -> list[int]:
        if at is None:
            return [*old, *new]
        rest = iter(old)
        there = dict(zip(at, new))
        return [there[i] if i in there else next(rest) for i in range(len(old) + len(new))]

    def unused(self, side: Side, k: int) -> Leaf:
        """Add a constant that is erased at once: a wire that nothing needs is one, too."""
        g, places = side
        v = g.add_vertex()
        e = g.add_edge([], [v], f'a.{k}')
        g.add_edge([v], [], 'del')
        places[k].append((e, 0))
        return e, 0

    # --- the steps
    def walk(self, start: Side, steps: list[Step], wires: tuple[int, ...], at: Optional[list[int]] = None,
             exact: bool = False) -> tuple[list[tuple[str, str]], Side]:
        """These steps again, as terms and rules, and where they end."""
        g, places = start[0].copy(), {k: list(v) for k, v in start[1].items()}
        drawn = self.draw(g, places, wires, at)
        out: list[Step] = []
        first = drawn

        def say(rule: str) -> None:
            nonlocal drawn
            new = self.draw(g, places, wires, at)
            if not find_iso(new, drawn):             # copying a.k has become copying a wire, which is there already
                out.append((new, rule))
                drawn = new
        for goal, name in steps:
            (left, before), (right, after), more, less = self.sides(name)
            for k in [k for k in wires if k in more]:
                self.unused((g, places), k)
                say('-copy_del_r')
            found = next(self.matches(Rule(left, right, name), g, goal, less, exact), None)
            if found is None and not exact:
                return self.walk(start, steps, wires, at, True)
            if found is None:
                raise ProofFailed(f'{name} does not lead to {term(goal)}')
            one, two = found
            for k in before:
                self.gather(places[k], [(one[e], i) for e, i in before[k]], say)
            g = self.after
            for k in before:
                del places[k][len(places[k]) - len(before[k]):]
                places[k] += [(two[e], i) for e, i in after[k]]
            say(name)
            for k in [k for k in wires if k in less]:
                e = places[k].pop()[0]
                v = g.target(e)[0]
                g.remove_edge(next(iter(g.out_edges(v))))
                g.remove_edge(e)
                g.remove_vertex(v)
                say('copy_del_r')
        if steps and not exact and not find_iso(g, steps[-1][0]):
            return self.walk(start, steps, wires, at, True)
        out, lemmas = shorten(first, out, self.written, self.label)
        for name, rule, text in lemmas:
            self.drawn[name] = rule
            self.locals.append(text)
        return [(term(h), r) for h, r in out], (g, places)

    def label(self) -> str:
        self.count += 1
        return f'part_{self.count}'

    def written(self, expr: str) -> Optional[Rule]:
        """A rule as the proof file has it."""
        name = expr.lstrip('-')
        rule = self.drawn.get(name) or (self.p.rules.get(name) if name not in self.rules else None)
        return rule.converse() if rule is not None and expr[0] == '-' else rule

    def lemmas(self) -> list[str]:
        """What the proofs since the last time need, to be written before them."""
        out, self.locals = self.locals, []
        return out

    def matches(self, rule: Rule, g: Graph, goal: Graph, less: Extra, exact: bool) -> Iterator[tuple[dict[int, int], dict[int, int]]]:
        """Where the boxes of the rule are, before and after the step that leads to this graph."""
        goal = goal.copy()
        for k in less:
            self.unused((goal, {k: []}), k)
        for m, h in leading(rule, g, goal, exact):
            self.after = h.codomain
            yield m.edge_map, h.edge_map

    def sides(self, expr: str) -> tuple[Side, Side, Extra, Extra]:
        """The two sides of a rule, with the places of the wires that it needs."""
        name = expr.lstrip('-')
        if name in self.rules:
            one, two = self.rules[name]
        else:
            rule = self.p.rules[name]
            one, two = (rule.lhs, {}), (rule.rhs, {})
        more, less = self.extra.get(name, ((), ()))
        return (two, one, less, more) if expr[0] == '-' else (one, two, more, less)

    def gather(self, comb: list[Leaf], last: list[Leaf], say: Callable[[str], None]) -> None:
        """Bring these places to the end, in this order."""
        if not last or comb[-len(last):] == last:
            return
        first = min(comb.index(leaf) for leaf in last)
        tail = comb[first:]
        new = [*(leaf for leaf in tail if leaf not in last), *last]
        comb[first:] = new
        say(self.turned(tuple(tail.index(leaf) for leaf in new)))

    def turned(self, order: tuple[int, ...]) -> str:
        """One input copied, with the copies in this order: the rule that gives that, two neighbours at a time."""
        def drawn(now: list[int]) -> Graph:
            g = Graph()
            v = top = g.add_vertex()
            ends = {}
            for i in now[:-1]:
                x, y = g.add_vertex(), g.add_vertex()
                g.add_edge([v], [x, y], 'copy')
                ends[i], v = x, y
            ends[now[-1]] = v
            g.set_inputs([top])
            g.set_outputs([ends[i] for i in range(len(now))])
            return g
        now, steps = list(range(len(order))), []
        for k, i in enumerate(order):
            for at in range(now.index(i), k, -1):
                now[at - 1], now[at] = now[at], now[at - 1]
                steps.append((term(drawn(now)), '-copy_comm' if at == len(now) - 1 else 'copy_swap'))
        if len(steps) == 1:
            return steps[0][1]
        name = 'copies_' + '_'.join(map(str, order))
        if name not in self.combs:
            self.combs[name] = f'rewrite {name} :\n  {term(drawn(list(range(len(order)))))}' + ''.join(f'\n  = {h} by {r}' for h, r in steps)
            self.drawn[name] = Rule(drawn(list(range(len(order)))), drawn(now), name)
        return name

    def keep(self, name: str, one: Side, two: Side) -> tuple[int, ...]:
        """Remember a rule, with a place on both sides for every wire that it needs."""
        one, two = [(g.copy(), {k: list(v) for k, v in places.items()}) for g, places in (one, two)]
        wires = tuple(k for k in self.order if one[1][k] or two[1][k])
        self.extra[name] = tuple(tuple(k for k in wires if not side[1][k]) for side in (one, two))      # type: ignore[assignment]
        for side, extra in zip((one, two), self.extra[name]):
            for k in extra:
                self.unused(side, k)
        self.rules[name] = tuple((g, {k: places[k] for k in wires}) for g, places in (one, two))      # type: ignore[assignment]
        return wires

    # --- the proof file
    def read(self, text: str) -> Graph:
        """The graph of a term that the prover wrote."""
        if self.state is None:
            self.state = State()
            self.state.graphs = dict(self.p.boxes)
        return read(self.state, text, self.p.gens)

    def concerns(self, text: str) -> bool:
        return any(w in self.needs for w in re.findall(r'[A-Za-z_][\w.]*', text))

    def say(self, text: str) -> str:
        """A rule, a definition or a lemma of the prover, for diagrams with wires."""
        if not self.concerns(text):
            return text
        kind, name = re.match(r'(rule|rewrite|def) (\S+)', text).groups()        # type: ignore[union-attr]
        if kind == 'def':
            g = self.read(text.split(' = ', 1)[1])
            wires = self.needs[name] = self.of(g)
            box = gen(name, [], [(None, 1)])
            self.keep(name + '_def', (box, self.places(box)), (g, self.places(g)))
            body = self.draw(g, self.places(g), wires)
            self.drawn[name + '_def'] = Rule(self.draw(box, self.places(box), wires), body, name + '_def')
            return f'def {name} = {term(body)}'
        if kind == 'rule':
            one, two = [(g, self.places(g)) for g in map(self.read, text.split(' : ', 1)[1].split(' = '))]
            wires = self.keep(name, one, two)
            (a, p), (b, q) = self.rules[name]
            at = self.at.get(name.removesuffix('_spec'))
            left, right = self.draw(a, self.all(p), wires, at), self.draw(b, self.all(q), wires, at)
            self.drawn[name] = Rule(left, right, name)
            return f'rule {name} : {term(left)} = {term(right)}'
        first, *rest = text.split('\n')[1:]
        steps = [(self.read(h.strip()[2:]), r) for h, r in (l.rsplit(' by ', 1) for l in rest)]
        g = self.read(first.strip())
        wires = tuple(k for k in self.order if any(k in self.of(h) for h in (g, *(h for h, _ in steps))))
        start: Side = (g, self.places(g))
        before = len(self.locals)
        for _ in range(2):
            del self.locals[before:]
            lines, end = self.walk(start, steps, wires)
            wide = self.keep(name, start, end)
            if wide == wires:
                break
            wires = wide                            # a wire that is only used on the way is none of the lemma's
        left = self.draw(*start, wires)
        self.drawn[name] = Rule(left, self.draw(*end, wires), name)
        return '\n'.join([*self.lemmas(), f'rewrite {name} :\n  {term(left)}' + ''.join(f'\n  = {h} by {r}' for h, r in lines)])

    def all(self, places: Places) -> Places:
        return {k: places.get(k, []) for k in self.order}
