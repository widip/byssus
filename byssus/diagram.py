"""Build chyp diagrams from boxes and wires that may be used any number of times."""
from __future__ import annotations

from typing import Any

from .kernel.graph import Graph, gen
from .kernel.term import edge_to_term, graph_to_term, perm_to_s, split_perm
from .values import Name


class Unsupported(Exception):
    """This program cannot be written out, or proved, as a chyp diagram."""


class Diagram:
    def __init__(self, inputs: int) -> None:
        self.count = inputs
        self.inputs = list(range(inputs))
        self.boxes: list[tuple[str, list[int], list[int]]] = []
        self.stay: set[int] = set()       # wires that are made even if nobody uses them, because that may never end

    def box(self, label: str, ins: list[int], outs: int = 1) -> list[int]:
        new = list(range(self.count, self.count + outs))
        self.count += outs
        self.boxes.append((label, ins, new))
        return new

    def value(self, v: Any) -> int:
        """A constant, spelled out as pairs of atoms."""
        spine = []
        while isinstance(v, tuple) and not is_quote(v):
            spine.append(self.value(v[0]))
            v = v[1]
        w = self.box(atom(v), [])[0]
        for a in reversed(spine):
            w = self.box('cons', [a, w])[0]
        return w

    def pack(self, wires: list[int]) -> int:
        if not wires:
            return self.value(0)
        w = wires[-1]
        for a in reversed(wires[:-1]):
            w = self.box('cons', [a, w])[0]
        return w

    def unpack(self, wire: int, n: int) -> list[int]:
        out = []
        for i in range(n):
            if i == n - 1:
                out.append(wire)
            else:
                out.append(self.box('fst', [wire])[0])
                wire = self.box('snd', [wire])[0]
        return out

    def needed(self, outputs: list[int]) -> set[int]:
        """The wires that these need, and all that the boxes they come from give."""
        need = {*outputs, *self.stay}
        for b in reversed(self.boxes):
            if not b[2] or any(w in need for w in b[2]):
                need.update(b[1], b[2])
        return need

    def graph(self, outputs: list[int]) -> Graph:
        # boxes nobody needs are left out
        need = {*outputs, *self.stay}
        boxes = []
        for b in reversed(self.boxes):
            if not b[2] or any(w in need for w in b[2]):
                boxes.append(b)
                need.update(b[1])
        boxes.reverse()
        g = Graph()
        uses: dict[int, int] = {}
        for w in outputs + [w for _, ins, _ in boxes for w in ins]:
            uses[w] = uses.get(w, 0) + 1
        ready: dict[int, list[int]] = {}

        def new_wire(w: int) -> int:
            """The vertex a wire starts at, after giving it as many ends as it has uses."""
            v = start = g.add_vertex()
            n = uses.get(w, 0)
            if n == 0:
                g.add_edge([v], [], 'del')
                ready[w] = []
                return start
            ends = []
            while n > 1:
                a, b = g.add_vertex(), g.add_vertex()
                g.add_edge([v], [a, b], 'copy')
                ends.append(a)
                v, n = b, n - 1
            ready[w] = ends + [v]
            return start

        g.set_inputs([new_wire(w) for w in self.inputs])
        for label, ins, outs in boxes:
            src = [ready[w].pop(0) for w in ins]
            g.add_edge(src, [new_wire(w) for w in outs], label)
        g.set_outputs([ready[w].pop(0) for w in outputs])
        return g


def is_quote(v: Any) -> bool:
    return isinstance(v, tuple) and v[0] in ('call', 'mcall') and isinstance(v[1], Name)


def atom(v: Any) -> str:
    """The generator name of an atomic value."""
    if is_quote(v):
        return 'quote.' + str(v[1].name)
    if isinstance(v, bool) or isinstance(v, Name):
        raise Unsupported(f'the value {v!r} has no chyp constant')
    if isinstance(v, int):
        return f'n.{v}' if v >= 0 else f'n.m{-v}'
    return f's.{v}'


def term(g: Graph) -> str:
    """The diagram as a chyp term, one layer of boxes after another. Boxes that need less
    room than what comes out of them, such as constants, are placed as late as possible, so
    that few wires have to pass by."""
    edges = list(g.edges())
    if not edges and not g.inputs():
        return 'id0'
    if len(edges) < 40:
        return graph_to_term(g)
    source, target = {e: g.source(e) for e in edges}, {e: g.target(e) for e in edges}
    maker = {v: e for e in edges for v in target[e]}
    user = {v: e for e in edges for v in source[e]}
    # when each box can be drawn at the earliest
    level: dict[int, int] = {}
    order: list[int] = []
    for first in edges:
        todo = [first]
        while todo:
            e = todo[-1]
            before = [maker[v] for v in source[e] if v in maker]
            missing = [f for f in before if f not in level]
            if missing:
                todo += missing
                continue
            todo.pop()
            if e not in level:
                level[e] = max([level[f] + 1 for f in before], default=0)
                order.append(e)
    count = max(level.values(), default=-1) + 1
    for e in reversed(order):
        if len(source[e]) < len(target[e]):
            level[e] = min([level[user[v]] - 1 if v in user else count - 1 for v in target[e]])
    boxes: list[list[int]] = [[] for _ in range(count)]
    for e in order:
        boxes[level[e]].append(e)

    seq: list[str] = []
    row = list(g.inputs())
    for i in range(count):
        place = {v: k for k, v in enumerate(row)}
        used = {v for e in boxes[i] for v in source[e]}
        # (where it goes, what it takes, what it gives, its name)
        parts = [(float(place[v]), [v], [v], 'id') for v in row if v not in used]
        parts += [(sum(place[v] for v in source[e]) / len(source[e]), source[e], target[e], edge_to_term(g, e))
                  for e in boxes[i] if source[e]]
        parts.sort(key=lambda p: p[0])
        for e in boxes[i]:
            if not source[e]:
                # a constant goes next to what it is used with
                mates = {w for v in target[e] if v in user for w in source[user[v]]}
                at = next((k for k, p in enumerate(parts) if mates & set(p[2])), len(parts))
                parts.insert(at, (0.0, [], target[e], edge_to_term(g, e)))
        cross(seq, [place[v] for p in parts for v in p[1]])
        seq.append(' * '.join(p[3] for p in parts))
        row = [v for p in parts for v in p[2]]
    place = {v: k for k, v in enumerate(row)}
    cross(seq, [place[v] for v in g.outputs()])
    return ' ; '.join(seq)


def cross(seq: list[str], perm: list[int]) -> None:
    if perm != list(range(len(perm))):
        seq.append(' * '.join(perm_to_s(p) for p in split_perm(perm)))


def box_graph(label: str, ins: int, outs: int) -> Graph:
    return gen(label, [(None, 1)] * ins, [(None, 1)] * outs)
