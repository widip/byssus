"""A shorter proof of how the instructions of a piece were picked.

A piece with many boxes is rewritten in many steps, and a step touches a few boxes. If every step were written with the whole diagram, the proofs
of a large program would be hundreds of megabytes, and most of the time would go to reading them. So the diagram is cut in regions, along the
way that numbers flow. Steps that touch the same boxes are in the same region. Each region gets a theorem of its own, with only its boxes:

    rewrite part1 : ... = ... by RULE          one step at a time
    rewrite picked : (all of it) = (all of it, with instructions) by simp(part1, part2)

Sometimes a small region is found inside another one too, and `simp` ends somewhere else. Then each region is a line, with names for the others:

    let before2 = ...                          a region, as it was drawn
    let after1 = ...                           and with its instructions
    rewrite picked : (all of it) = ... by part1 = (all of it, with instructions) by part2

The theorem of the piece says the same as before, and the kernel checks each line. If anything here were wrong, it would not pass.
`shorter` gives None where it would not help, and the steps are written one by one.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from math import isqrt
from typing import Iterable, Optional

from ..diagram import term
from ..kernel.graph import Graph
from ..kernel.matcher import Match, find_iso, match_rule
from ..kernel.rewrite import dpo
from ..kernel.rule import Rule

BOXES, STEPS = 40, 8                             # a piece with fewer of them is not cut
OWN = '@'                                        # stands for the name of the theorem, which is not known yet


@dataclass
class Move:
    """One step of picking: the rule, the boxes that it took out, and those that it put there, in the order of its two sides."""
    rule: Rule
    taken: list[int]
    made: list[int]
    wires: dict[int, int]                        # wire of the rule's left side -> wire of the diagram

    def on(self, g: Graph) -> Graph:
        """Do it once more, on the same diagram."""
        m = Match(self.rule.lhs, g)
        m.vertex_map, m.vertex_image = dict(self.wires), set(self.wires.values())
        m.edge_map, m.edge_image = dict(zip(self.rule.lhs.edges(), self.taken)), set(self.taken)
        return next(iter(dpo(self.rule, m))).codomain


@dataclass
class Region:
    edges: list[int]
    moves: list[Move] = field(default_factory=list)
    inputs: list[int] = field(default_factory=list)
    outputs: list[int] = field(default_factory=list)
    steps: list[Graph] = field(default_factory=list)


class Groups:
    """Which things belong together."""

    def __init__(self) -> None:
        self.up: dict[int, int] = {}

    def of(self, x: int) -> int:
        while (y := self.up.get(x, x)) != x:
            self.up[x] = self.up.get(y, y)
            x = y
        return x

    def join(self, x: int, y: int) -> None:
        self.up[self.of(x)] = self.of(y)


def in_order(nodes: list[int], after: dict[int, set[int]]) -> list[list[int]]:
    """The nodes, each before those that need it. Nodes that need each other are together."""
    before: dict[int, set[int]] = {n: set() for n in nodes}
    for a, bs in after.items():
        for b in bs:
            before[b].add(a)

    def walk(first: int, to: dict[int, set[int]], seen: set[int]) -> list[int]:
        out, stack = [], [(first, iter(sorted(to.get(first, ()))))]
        seen.add(first)
        while stack:
            n, rest = stack[-1]
            if (m := next((x for x in rest if x not in seen), None)) is None:
                out.append(n)
                stack.pop()
            else:
                seen.add(m)
                stack.append((m, iter(sorted(to.get(m, ())))))
        return out
    seen: set[int] = set()
    left = [n for first in reversed(nodes) if first not in seen for n in walk(first, after, seen)]
    seen = set()
    return [walk(first, before, seen) for first in reversed(left) if first not in seen]


def cut(g: Graph, moves: list[Move]) -> Optional[list[Region]]:
    """The regions with steps. None of them is left and entered again, so that a rule can match it."""
    edges = list(g.edges())
    here = set(edges)
    maker = {v: e for e in edges for v in g.target(e)}
    user = {v: e for e in edges for v in g.source(e)}
    same, steps = Groups(), Groups()
    made: dict[int, int] = {}                    # box -> the step that put it there
    for i, m in enumerate(moves):
        for e in m.taken:
            if e in made:
                steps.join(i, made[e])
        made.update(dict.fromkeys(m.made, i))
    of_step: dict[int, int] = {}
    for i, m in enumerate(moves):
        for e in m.taken:
            if e in here:
                same.join(e, of_step.setdefault(steps.of(i), e))
    if any(steps.of(i) not in of_step for i in range(len(moves))):
        return None                              # it took nothing that was there from the start
    for e in edges:                              # a constant goes with what uses it
        if not g.source(e):
            for v in g.target(e):
                if v in user:
                    same.join(e, user[v])
    nodes = list(dict.fromkeys(same.of(e) for e in edges))
    size = Counter(same.of(e) for e in edges)
    after: dict[int, set[int]] = {n: set() for n in nodes}
    for v, e in maker.items():
        if v in user and same.of(e) != same.of(user[v]):
            after[same.of(e)].add(same.of(user[v]))
    most = max(len(edges) // max(isqrt(len(moves)), 2), 8)
    slice_of: dict[int, int] = {}
    now = room = 0
    for together in in_order(nodes, after):
        many = sum(size[n] for n in together)
        if room and room + many > most:
            now, room = now + 1, 0
        room += many
        slice_of.update(dict.fromkeys(together, now))
    near = Groups()
    for v, e in maker.items():
        if v in user and slice_of[same.of(e)] == slice_of[same.of(user[v])]:
            near.join(e, user[v])
    for e in edges:
        near.join(e, same.of(e))
    regions: dict[int, Region] = {}
    for e in edges:
        regions.setdefault(near.of(e), Region([])).edges.append(e)
    for i, m in enumerate(moves):
        regions[near.of(of_step[steps.of(i)])].moves.append(m)
    return [r for r in regions.values() if r.moves]


def alone(g: Graph, r: Region) -> tuple[Graph, dict[int, int]]:
    """The region as a diagram, and its boxes there."""
    mine = set(r.edges)
    out, wire, box = Graph(), dict[int, int](), dict[int, int]()
    for e in r.edges:
        for v in (*g.source(e), *g.target(e)):
            if v not in wire:
                wire[v] = out.add_vertex()
    for e in r.edges:
        box[e] = out.add_edge([wire[v] for v in g.source(e)], [wire[v] for v in g.target(e)], g.edge_data(e).value)
    made, used = {v for e in r.edges for v in g.target(e)}, {v for e in mine for v in g.source(e)}
    r.inputs = [v for v in dict.fromkeys(v for e in r.edges for v in g.source(e)) if v not in made]
    r.outputs = [v for v in dict.fromkeys(v for e in r.edges for v in g.target(e)) if v not in used]
    out.add_inputs([wire[v] for v in r.inputs])
    out.add_outputs([wire[v] for v in r.outputs])
    return out, box


def again(g: Graph, r: Region) -> bool:
    """Do the steps of the region in the region alone."""
    h, box = alone(g, r)
    r.steps = [h]
    for move in r.moves:
        left, right = list(move.rule.lhs.edges()), list(move.rule.rhs.edges())
        want = [box[e] for e in move.taken]
        done = next((n for m in match_rule(move.rule, h) if [m.edge_map[e] for e in left] == want for n in dpo(move.rule, m)), None)
        if done is None:
            return False
        h = done.codomain
        box.update(zip(move.made, (done.edge_map[e] for e in right)))
        r.steps.append(h)
    return True


def whole(g: Graph, regions: list[Region], put: Iterable[str | Graph]) -> Graph:
    """The diagram with something else in the place of each region: a box with this name, or a diagram."""
    out, wire = Graph(), dict[int, int]()
    gone = {e for r in regions for e in r.edges}

    def at(v: int) -> int:
        if v not in wire:
            wire[v] = out.add_vertex()
        return wire[v]
    ends = [at(v) for v in g.inputs()]
    for e in g.edges():
        if e not in gone:
            out.add_edge([at(v) for v in g.source(e)], [at(v) for v in g.target(e)], g.edge_data(e).value)
    for r, what in zip(regions, put):
        if isinstance(what, str):
            out.add_edge([at(v) for v in r.inputs], [at(v) for v in r.outputs], what)
            continue
        inner = {a: at(v) for a, v in (*zip(what.inputs(), r.inputs), *zip(what.outputs(), r.outputs))}
        for e in what.edges():
            for v in (*what.source(e), *what.target(e)):
                if v not in inner:
                    inner[v] = out.add_vertex()
            out.add_edge([inner[v] for v in what.source(e)], [inner[v] for v in what.target(e)], what.edge_data(e).value)
    out.add_inputs(ends)
    out.add_outputs([at(v) for v in g.outputs()])
    return out


def shorter(g: Graph, moves: list[Move], last: Graph) -> Optional[tuple[str, list[tuple[str, str]]]]:
    """What comes before the theorem, and its lines after the first: the diagram, and the theorem that gives it."""
    if g.num_edges() < BOXES or len(moves) < STEPS:
        return None
    regions = cut(g, moves)
    if not regions or 2 * len(regions) > len(moves):
        return None
    if not all(again(g, r) for r in regions) or any(set(r.steps[-1].inputs()) & set(r.steps[-1].outputs()) for r in regions):
        return None
    if find_iso(whole(g, regions, [r.steps[-1] for r in regions]), last) is None:
        return None
    regions.sort(key=lambda r: -len(r.edges))    # a small one may also be there inside a larger one
    at_once = simplified(g, regions, last)
    names = [(f'before{i}.{OWN}', f'after{i}.{OWN}', f'part{i}.{OWN}') for i in range(1, len(regions) + 1)]
    head = ''
    for r, (old, new, part) in zip(regions, names):
        texts = [term(s) for s in r.steps]
        if not at_once:
            head += f'let {old} = {texts[0]}\n' * (part != names[0][2]) + f'let {new} = {texts[-1]}\n' * (part != names[-1][2])
        head += f'rewrite {part} :\n  {texts[0]}\n' + ''.join(f'  = {t} by {m.rule.name}\n' for t, m in zip(texts[1:], r.moves)) + '\n'
    if at_once:
        return head, [(term(last), f'simp({", ".join(part for _, _, part in names)}, +nodefs, +nobound)')]
    put, lines = [old for old, _, _ in names], []
    for i, (_, new, part) in enumerate(names):
        put[i] = new
        lines.append((term(whole(g, regions, put) if i < len(names) - 1 else last), part))
    return head, lines


def simplified(g: Graph, regions: list[Region], last: Graph) -> bool:
    """Whether the kernel's `simp` gets there with the theorems of the regions: it takes the first place that it finds, and goes on until none fits."""
    rules = [Rule(r.steps[0], r.steps[-1]) for r in regions]
    left, found = 2 * len(rules), True
    while found:
        found = False
        for rule in rules:
            while m := next(iter(match_rule(rule, g)), None):
                if not left:                     # it may go on without end
                    return False
                g, left, found = next(iter(dpo(rule, m))).codomain, left - 1, True
    return find_iso(g, last) is not None
