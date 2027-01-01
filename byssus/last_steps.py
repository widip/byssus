"""The last part of a proof, when the diagram and the goal are the same drawing in one of Selinger's languages (see languages.py).

What is left then is laws that copy or erase a box, laws of `copy` and `del`, and definitions. Both diagrams are rewritten to one form: what
nothing uses is erased, copies go towards the inputs, and the copies of one wire stand in a row, in the order of the goal. The proof is the
way there from the diagram, and the way back from the goal. Every step is a use of a rule by Chyp's own matcher, like a move that a person
takes, and `byssus check` judges it.
"""
from __future__ import annotations

from typing import Optional

from . import languages
from .kernel.graph import Graph
from .kernel.matcher import Match, find_iso, match_rule
from .kernel.rewrite import dpo
from .kernel.rule import Rule

Step = tuple[str, Graph]             # a rule, with a - when it is used from right to left, and the diagram after it
LIMIT = 300


def turned(expr: str) -> str:
    return expr[1:] if expr.startswith('-') else '-' + expr


class Path:
    """A diagram on its way, and the steps so far."""

    def __init__(self, rules: dict[str, Rule], g: Graph) -> None:
        self.rules, self.g, self.steps = rules, g, list[Step]()

    def use(self, expr: str, at: frozenset[int] = frozenset()) -> Optional[Match]:
        """Use this rule once, where it replaces these boxes. None if it doesn't fit."""
        rule = self.rules[expr.removeprefix('-')]
        rule = rule.converse() if expr.startswith('-') else rule
        for m in match_rule(rule, self.g):
            if at <= set(m.edge_map.values()):
                for made in dpo(rule, m):
                    self.g = made.codomain
                    self.steps.append((expr, self.g))
                    if len(self.steps) > LIMIT:
                        raise Lost
                    return made
        return None


class Lost(Exception):
    """This way does not lead to the goal."""


def box(g: Graph, e: int) -> str:
    return str(g.edge_data(e).value)


def through(rules: dict[str, Rule]) -> tuple[dict[str, str], dict[str, str]]:
    """For each box, the law that copies it, and the one that erases it."""
    copied: dict[str, str] = {}
    erased: dict[str, str] = {}
    for name, rule in rules.items():
        for expr, lhs, rhs in (name, rule.lhs, rule.rhs), ('-' + name, rule.rhs, rule.lhs):
            how, label = languages.law_of(lhs, rhs)
            if how and rule.equiv:
                (copied if how == 'copied' else erased).setdefault(label, expr)
    return copied, erased


def dots(p: Path) -> None:
    """Rewrite as long as a law about dots fits: what is not used goes, and copies go towards the inputs, each in a row."""
    copied, erased = through(p.rules)
    assoc = next((x for x in ('copy_assoc', '-copy_assoc') if leads(p.rules, x)), '')
    going = True
    while going:
        going = False
        g = p.g
        users = {v: [e for e in g.edges() for w in g.source(e) if w == v] for v in g.vertices()}
        tries: list[tuple[int, str, frozenset[int]]] = []
        for e in g.edges():
            dot, label = languages.is_dot(g, e), box(g, e)
            after = [languages.is_dot(g, users[v][0]) if users[v] else '' for v in g.target(e)]
            at = frozenset([e])
            if dot == 'dot':
                for i, rule in enumerate(('copy_del_l', 'copy_del_r')):
                    if after[i] == 'end' and rule in p.rules:
                        tries.append((0, rule, at))
                if after[0] == 'dot' and assoc:
                    tries.append((3, assoc, frozenset([e, users[g.target(e)[0]][0]])))
            elif after and all(a == 'end' for a in after) and label in erased:
                tries.append((1, erased[label], at))
            elif after and all(a == 'dot' for a in after) and label in copied:
                tries.append((2, copied[label], at))
        for _, rule, at in sorted(tries, key=lambda t: t[0]):
            if p.use(rule, at):
                going = True
                break


def leads(rules: dict[str, Rule], expr: str) -> bool:
    """Does this form of `copy_assoc` take a copy from the first output of another one?"""
    rule = rules.get(expr.removeprefix('-'))
    if rule is None:
        return False
    g = rule.rhs if expr.startswith('-') else rule.lhs
    return g.num_edges() == 2 and any(g.target(e)[0] == g.source(d)[0] for e in g.edges() for d in g.edges() if e != d)


End = tuple[int, int]                # where a wire ends: a box and the number of its input, or -1 and the number of the output


def rows(g: Graph) -> dict[int, tuple[list[int], list[End]]]:
    """For each wire with copies: the dots, which stand in a row, and where the copies end."""
    ends: dict[int, End] = {v: (e, i) for e in g.edges() for i, v in enumerate(g.source(e))}
    ends |= {v: (-1, i) for i, v in enumerate(g.outputs())}
    dot = [e for e in g.edges() if languages.is_dot(g, e) == 'dot']
    inner = {v for e in dot for v in g.target(e)}
    out = {}
    for e in dot:
        root = g.source(e)[0]
        if root in inner:
            continue
        row, leaves = [e], []
        while True:
            first, second = g.target(row[-1])
            leaves.append(ends[first])
            if ends[second][0] in dot:
                row.append(ends[second][0])
            else:
                leaves.append(ends[second])
                break
        out[root] = row, leaves
    return out


def bare(g: Graph) -> tuple[Graph, dict[int, int]]:
    """The diagram without its dots, as in languages.py, and for each of its boxes the one it was."""
    stands = {v: v for v in g.vertices()}
    for root, (row, _) in rows(g).items():
        stands.update({v: root for e in row for v in g.target(e)})
    n, was, wires = Graph(), dict[int, int](), dict[int, int]()

    def wire(v: int) -> int:
        v = stands[v]
        if v not in wires:
            data = g.vertex_data(v)
            wires[v] = n.add_vertex(vtype=data.vtype, size=data.size)
        return wires[v]
    for e in g.edges():
        if languages.is_dot(g, e) != 'dot':
            was[n.add_edge([wire(v) for v in g.source(e)], [wire(v) for v in g.target(e)], box(g, e))] = e
    n.add_edge([], [wire(v) for v in g.inputs()], '(in)')
    n.add_edge([wire(v) for v in g.outputs()], [], '(out)')
    return n, was


def exchange(p: Path, row: list[int], i: int) -> None:
    """Exchange the copies i and i + 1 of a row."""
    if i == len(row) - 1:
        if not p.use('copy_comm', frozenset([row[i]])):
            raise Lost
        return
    right = next(x for x in ('copy_assoc', '-copy_assoc') if leads(p.rules, x))
    made = p.use(turned(right), frozenset(row[i:i + 2]))
    if not made:
        raise Lost
    two = set(made.edge_map.values())
    inner = next(e for e in two if any(p.g.source(e)[0] in p.g.target(d) for d in two - {e}))
    swapped = p.use('copy_comm', frozenset([inner]))
    if not swapped or not p.use(right, frozenset((two - {inner}) | set(swapped.edge_map.values()))):
        raise Lost


def order(p: Path, goal: Graph) -> None:
    """Put the copies of every wire in the order that they have in the goal."""
    if not {'copy_assoc', 'copy_comm'} <= p.rules.keys():
        return
    there, _ = bare(goal)
    wanted = {end: i for _, leaves in rows(goal).values() for i, end in enumerate(leaves)}
    _, goes = bare(goal)
    here, was = bare(p.g)
    iso = find_iso(here, there)
    if iso is None:
        raise Lost
    # boxes that are not dots keep their number through the steps below
    to = {was[a]: goes[b] for a, b in iso.edge_map.items() if a in was}
    going = True
    while going:
        going = False
        for row, leaves in rows(p.g).values():
            places = [wanted[to.get(e, -1), i] for e, i in leaves]
            i = next((i for i in range(len(places) - 1) if places[i] > places[i + 1]), None)
            if i is not None:
                exchange(p, row, i)
                going = True
                break


def open_all(p: Path, names: set[str]) -> None:
    going = True
    while going:
        going = any(box(p.g, e) in names and p.use(box(p.g, e) + '_def', frozenset([e])) for e in list(p.g.edges()))


def joined(start: Graph, goal: Graph, there: Path, back: Path) -> Optional[list[Step]]:
    """The steps from the start to the goal, over the first diagram that both ways have."""
    one, other = [start, *(g for _, g in there.steps)], [goal, *(g for _, g in back.steps)]
    for total in range(len(one) + len(other) - 1):
        for i in range(max(0, total - len(other) + 1), min(total, len(one) - 1) + 1):
            if find_iso(one[i], other[total - i]):
                returns = [(turned(back.steps[k][0]), other[k]) for k in range(total - i - 1, -1, -1)]
                return there.steps[:i] + returns
    return None


Mark = tuple[int, tuple[str, ...]]


def mark(g: Graph) -> Mark:
    """Equal diagrams have the same mark, so most pairs need no closer look."""
    return g.num_edges(), tuple(sorted(box(g, e) for e in g.edges()))


def shorter(start: Graph, steps: list[Step], rules: dict[str, Rule], deep: int = 2, tries: int = 4000) -> list[Step]:
    """Leave out detours: where at most `deep` steps with the same rules lead from one diagram of the proof to a later one, they replace what is between."""
    used = {expr.removeprefix('-') for expr, _ in steps} | {n for n in ('copy_comm', 'copy_assoc', 'copy_del_l', 'copy_del_r') if n in rules}
    ways = [(x, rules[n].converse() if x.startswith('-') else rules[n]) for n in sorted(used) for x in (n, '-' + n)]
    ways = [(x, r) for x, r in ways if r.lhs.num_edges()]
    at = 0
    while at < len(steps) - 1:
        here = start if at == 0 else steps[at - 1][1]
        marks: dict[Mark, list[int]] = {}
        for k in range(len(steps) - 1, at, -1):
            marks.setdefault(mark(steps[k][1]), []).append(k)
        front: list[tuple[Graph, list[Step]]] = [(here, [])]
        best, by = 0, list[Step]()
        for _ in range(deep):
            ahead: list[tuple[Graph, list[Step]]] = []
            for g, way in front:
                for expr, rule in ways:
                    for m in match_rule(rule, g):
                        for made in dpo(rule, m):
                            tries -= 1
                            if tries < 0:
                                return steps
                            new = made.codomain
                            path = [*way, (expr, new)]
                            k = next((k for k in marks.get(mark(new), []) if find_iso(new, steps[k][1])), 0)
                            if k + 1 - at - len(path) > best:
                                best, by = k + 1 - at - len(path), [*path[:-1], (expr, steps[k][1])] + steps[k + 1:]
                            ahead.append((new, path))
            front = ahead
        if best:
            steps = steps[:at] + by
        else:
            at += 1
    return steps


def finish(start: Graph, goal: Graph, rules: dict[str, Rule], opens: set[str]) -> Optional[list[Step]]:
    """A proof from `start` to `goal` with these rules, the shortest that was found, or None. `opens`: the definitions that may be opened."""
    def labels(g: Graph) -> set[str]:
        return {box(g, e) for e in g.edges()}
    found: list[list[Step]] = []
    present = opens & (labels(start) | labels(goal))
    ways = [set[str](), opens & (labels(start) ^ labels(goal)), present, *({n} for n in sorted(present)[:8]), opens]
    for names in (x for i, x in enumerate(ways) if x not in ways[:i]):
        for ordered in False, True:
            there, back = Path(rules, start), Path(rules, goal)
            try:
                for p in there, back:
                    open_all(p, names)
                    dots(p)
                if ordered:
                    order(there, back.g)
            except Lost:
                continue
            steps = joined(start, goal, there, back)
            if steps is not None:
                found.append(steps)
    best = min(found, key=len, default=None)
    return shorter(start, best, rules) if best else best
