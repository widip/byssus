"""Prove what happens in one part of a large diagram as a lemma about that part.

A step of a proof is written as the whole diagram after it, so many small steps in a large diagram make a long file that takes
long to check. Steps that follow each other often stay in one part. `shorten` looks for such runs, and turns each into a lemma
that only draws the part, and one step of the whole. Nothing here has to be trusted: the lemmas are checked like the rest.
"""
from __future__ import annotations

from typing import Callable, Iterator, Optional

from .diagram import term
from .kernel.graph import Graph
from .kernel.matcher import Match, find_iso, match_rule
from .kernel.rewrite import dpo
from .kernel.rule import Rule

LARGE = 30                        # boxes; in smaller diagrams, and shorter proofs, there is little to gain
MANY = 8
LONGEST = 80                      # steps in one lemma
EACH = 8                          # what a line costs besides its boxes

# boxes that a step takes away, boxes that it makes, what comes out, and boxes at the wires that it works on
Move = tuple[set[int], set[int], Graph, set[int]]
End = tuple[Optional[int], int]                  # a box outside (or the diagram's own end), and which of its wires


class Lines:
    """Where the wires of one diagram come from and go to, and what comes before and after each box."""

    def __init__(self, g: Graph) -> None:
        self.g = g
        self.source = {e: list(g.source(e)) for e in g.edges()}
        self.target = {e: list(g.target(e)) for e in g.edges()}
        self.maker = {v: (e, i) for e, vs in self.target.items() for i, v in enumerate(vs)}
        self.user = {v: (e, i) for e, vs in self.source.items() for i, v in enumerate(vs)}
        self.place = {e: 1 << i for i, e in enumerate(self.source)}
        self.before = self.reach(self.source, self.maker)
        self.after = self.reach(self.target, self.user)

    def reach(self, ends: dict[int, list[int]], other: dict[int, tuple[int, int]]) -> dict[int, int]:
        out: dict[int, int] = {}
        for first in ends:
            todo = [first]
            while todo:
                e = todo[-1]
                near = [other[v][0] for v in ends[e] if v in other]
                if missing := [f for f in near if f not in out]:
                    todo += missing
                    continue
                todo.pop()
                bits = self.place[e]
                for f in near:
                    bits |= out[f]
                out[e] = bits
        return out

    def between(self, some: set[int]) -> list[int]:
        """These boxes, and all that are on a way from one of them to another."""
        up = down = 0
        for e in some:
            up |= self.before[e]
            down |= self.after[e]
        both = up & down
        return [e for e, bit in self.place.items() if both & bit]

    def in_one_piece(self, some: list[int]) -> bool:
        left, todo = set(some[1:]), some[:1]
        while todo:
            e = todo.pop()
            for v in (*self.source[e], *self.target[e]):
                for at in (self.maker.get(v), self.user.get(v)):
                    if at is not None and at[0] in left:
                        left.remove(at[0])
                        todo.append(at[0])
        return not left


def moves(start: Graph, steps: list[tuple[Graph, str]], rule_of: Callable[[str], Optional[Rule]],
          exact: bool = False) -> list[Optional[Move]]:
    """The same steps again, on one diagram whose boxes keep their numbers. None starts anew from the diagram that is written."""
    out: list[Optional[Move]] = []
    g = start
    for goal, name in steps:
        rule = rule_of(name)
        move = None if rule is None else again(rule, g, goal, exact)
        out.append(move)
        g = goal if move is None else move[2]
    return out if exact or not steps or find_iso(g, steps[-1][0]) else moves(start, steps, rule_of, True)


def outline(g: Graph) -> tuple[list[int], list[int]]:
    """The same for two diagrams that are the same, and hardly ever for others: what each box is made of."""
    source = {e: g.source(e) for e in g.edges()}
    target = {e: g.target(e) for e in source}
    maker = {v: e for e, vs in target.items() for v in vs}
    made = {v: i for i, v in enumerate(g.inputs())}
    boxes: dict[int, int] = {}
    for first in source:
        todo = [first]
        while todo:
            e = todo[-1]
            if e in boxes:
                todo.pop()
                continue
            if missing := [maker[v] for v in source[e] if v not in made and v in maker]:
                todo += missing
                continue
            todo.pop()
            boxes[e] = code = hash((str(g.edge_data(e).value), *(made.get(v, -1) for v in source[e])))
            for i, v in enumerate(target[e]):
                made[v] = hash((code, i))
    return sorted(boxes.values()), [made.get(v, -1) for v in g.outputs()]


def leading(rule: Rule, g: Graph, goal: Graph, exact: bool = True) -> Iterator[tuple[Match, Match]]:
    """Where this rule leads to that diagram: where its left side is, and where its right side is afterwards.
    If not `exact`, outlines are enough. That is a lot faster in a large diagram, and whoever asks has to compare in the end."""
    wanted = outline(goal)
    for m in match_rule(rule, g):
        for h in dpo(rule, m):
            if outline(h.codomain) == wanted and (not exact or find_iso(h.codomain, goal)):
                yield m, h


def again(rule: Rule, g: Graph, goal: Graph, exact: bool) -> Optional[Move]:
    size, ends = goal.num_edges(), (len(goal.inputs()), len(goal.outputs()))
    if g.num_edges() - rule.lhs.num_edges() + rule.rhs.num_edges() != size or (len(g.inputs()), len(g.outputs())) != ends:
        return None
    for m, h in leading(rule, g, goal, exact):
        taken = set(m.edge_map.values())
        beside: set[int] = set()
        for v in rule.lhs.vertices():            # a wire alone: take a box at one of its ends
            if not rule.lhs.in_edges(v) and not rule.lhs.out_edges(v):
                w = m.vertex_map[v]
                near = [*g.in_edges(w), *g.out_edges(w)]
                if not near:
                    return None
                if not taken.intersection(near):
                    beside.add(near[0])
        return taken, set(h.edge_map.values()), h.codomain, beside
    return None


def part(at: Lines, inside: set[int], ins: list[End], outs: list[End]) -> Graph:
    """This part of the diagram, with these ends."""
    g, new = at.g, Graph()
    wires: dict[int, int] = {}

    def wire(v: int) -> int:
        if v not in wires:
            d = g.vertex_data(v)
            wires[v] = new.add_vertex(vtype=d.vtype, size=d.size)
        return wires[v]
    for e in g.edges():
        if e in inside:
            new.add_edge([wire(v) for v in at.source[e]], [wire(v) for v in at.target[e]], g.edge_data(e).value)
    new.set_inputs([wire(g.inputs()[i] if e is None else at.target[e][i]) for e, i in ins])
    new.set_outputs([wire(g.outputs()[i] if e is None else at.source[e][i]) for e, i in outs])
    return new


def ends_of(at: Lines, inside: set[int]) -> tuple[list[End], list[End]]:
    ins: list[End] = []
    outs: list[End] = []
    first = {v: i for i, v in enumerate(at.g.inputs())}
    last = {v: i for i, v in enumerate(at.g.outputs())}
    for e in (e for e in at.source if e in inside):
        for v in at.source[e]:
            f, i = at.maker.get(v, (None, first.get(v, 0)))
            if f not in inside:
                ins.append((f, i))
        for v in at.target[e]:
            f, i = at.user.get(v, (None, last.get(v, 0)))
            if f not in inside:
                outs.append((f, i))
    return ins, outs


def shorten(start: Graph, steps: list[tuple[Graph, str]], rule_of: Callable[[str], Optional[Rule]],
            name: Callable[[], str]) -> tuple[list[tuple[Graph, str]], list[tuple[str, Rule, str]]]:
    """Fewer steps to the same diagram, and the lemmas they need: name, rule, text."""
    if len(steps) < MANY or max(g.num_edges() for g, _ in steps) < LARGE:
        return steps, []
    found = moves(start, steps, rule_of)
    graphs = [start]
    for (goal, _), move in zip(steps, found):
        graphs.append(goal if move is None else move[2])
    sizes = [g.num_edges() + EACH for g in graphs]
    # cheapest way to write the first i steps, and where its last run starts
    none: set[int] = set()
    best = [(0.0, 0, none)] + [(float('inf'), 0, none)] * len(steps)
    views = [Lines(g) for g in graphs]
    for i in range(len(steps)):
        cost = best[i][0]
        if cost + sizes[i + 1] < best[i + 1][0]:
            best[i + 1] = cost + sizes[i + 1], i, none
        taken: set[int] = set()
        made: set[int] = set()
        now = inner = 0                           # boxes that were made and are still there, and what the lines of the lemma cost
        for j in range(i, min(i + LONGEST, len(steps))):
            move = found[j]
            if move is None:
                break
            taken |= (move[0] | move[3]) - made
            made |= move[1]
            if len(taken) + 2 > sizes[i] // 2:
                break
            if j == i:
                inner = 2 * len(taken) + EACH
            now = len(taken) + graphs[j + 1].num_edges() - graphs[i].num_edges()
            inner += now + EACH
            total = cost + inner + sizes[j + 1]
            if j == i or total >= best[j + 1][0]:
                continue
            all_of = views[i].between(taken)
            if 3 * len(all_of) > 2 * graphs[i].num_edges():
                continue
            total += (len(all_of) - len(taken)) * (j - i + 2)
            if total < best[j + 1][0] and views[i].in_one_piece(all_of):
                best[j + 1] = total, i, set(all_of)
    runs: list[tuple[int, int, set[int]]] = []
    j = len(steps)
    while j:
        _, i, inside = best[j]
        runs.append((i, j, inside))
        j = i
    out: list[tuple[Graph, str]] = []
    lemmas: list[tuple[str, Rule, str]] = []
    for i, j, inside in reversed(runs):
        if not inside:
            out.append(steps[i])
            continue
        ins, outs = ends_of(views[i], inside)
        parts = [part(views[i], inside, ins, outs)]
        for k in range(i, j):
            gone, new, *_ = found[k]              # type: ignore[misc]
            inside = inside - gone | new
            parts.append(part(views[k + 1], inside, ins, outs))
        # a part may be large enough to have parts of its own
        way, more = shorten(parts[0], [(h, r) for h, (_, r) in zip(parts[1:], steps[i:j])], rule_of, name)
        lemmas += more
        label = name()
        text = f'rewrite {label} :\n  {term(parts[0])}' + ''.join(f'\n  = {term(h)} by {r}' for h, r in way)
        lemmas.append((label, Rule(parts[0], parts[-1], label), text))
        out.append((steps[j - 1][0], label))
    return out, lemmas
