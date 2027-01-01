"""Graphical languages for the monoidal categories of "Programs as Diagrams", after P. Selinger, "A survey of graphical
languages for monoidal categories" (arXiv 0908.3347; the sections below are the survey's).

A graphical language is a way to draw, and a rule that says when two drawings are the same.

    symmetric   3.5  the book's category C: boxes and crossing wires. Same: the same boxes, joined in the same way
    center      6.6  C with its data services (book 1.2): wires split and end at dots. Same: also up to the laws of the dots
    products    6.1  C with a bead, the cartesian functions (book 1.4). Same: also when a box is moved through the dots.
                     A box is taken only if a law says that it can be copied and erased
    computer    6.6  the monoidal computer (book 2.5): C again, with `run`. A box goes through the dots that its laws let it
                     through, and one that goes through both has the book's bead where its wires leave
    loops       6.4  traced coproducts. The book has no name for this one. A wire is a place in the program, not a value:
                     a test sends it one way or the other, a dot joins two ways, and a loop goes back

That two sides are the same drawing is worked out here, not proved: a proof is for `byssus check`. Inputs are on the left and
the first wire is on top, as in Chyp; the survey has the first one at the bottom.
"""
from __future__ import annotations

import html
import math
import os
from functools import lru_cache
from typing import Iterable, Optional

from .check import Endings
from .ends import opened
from .draw import DOTS, STYLE, Layout, curve, diagram, short
from .files import Problem
from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .loader import Loaded, ProgramState, load

LANGUAGES = 'symmetric', 'center', 'products', 'computer', 'loops'
MERGE = {('merge', (2, 1)): 'dot'}
Laws = tuple[frozenset[str], frozenset[str]]        # the boxes that can be copied, and those that can be erased
NONE: Laws = frozenset(), frozenset()


# --- when two drawings are the same

def is_dot(g: Graph, e: int) -> str:
    return DOTS.get((str(g.edge_data(e).value), (len(g.source(e)), len(g.target(e)))), '')


def constant(label: str) -> bool:
    return label.startswith(('n.', 's.', 'quote.'))


def normal(g: Graph, laws: Laws = NONE) -> Graph:
    """The drawing without its dots: a wire may go to many places, or to none. A box that can be erased goes when nothing
    uses it, and of two equal boxes with the same inputs one goes, if the box can be copied."""
    copied, erased = laws
    made_by = {v: e for e in g.edges() for v in g.target(e)}
    order: list[int] = []
    seen: set[int] = set()
    for first in g.edges():                         # what a box needs comes before it; a loop, because programs are deep
        todo = [first]
        while todo:
            e = todo[-1]
            missing = [made_by[v] for v in g.source(e) if v in made_by and made_by[v] not in seen]
            if e in seen or not missing:
                todo.pop()
                if e not in seen:
                    seen.add(e)
                    order.append(e)
            else:
                todo += missing
    same = {v: v for v in g.vertices()}             # each wire, and the one that stands for it
    boxes: list[tuple[str, tuple[int, ...], list[int]]] = []
    known: dict[tuple[str, tuple[int, ...], int], list[int]] = {}
    for e in order:
        label, into, out = str(g.edge_data(e).value), tuple(same[v] for v in g.source(e)), list(g.target(e))
        if is_dot(g, e):
            same.update({v: into[0] for v in out})
            continue
        key = label, into, len(out)
        if key in known and (label in copied or constant(label) and laws != NONE):
            same.update(zip(out, known[key]))
            continue
        known[key] = out
        boxes.append((label, into, out))
    used = {same[v] for v in g.outputs()}
    kept = []
    for label, into, out in reversed(boxes):
        if used.intersection(out) or not (label in erased or constant(label) and laws != NONE):
            used.update(into)
            kept.append((label, into, out))
    n = Graph()
    wires: dict[int, int] = {}

    def wire(v: int) -> int:
        if v not in wires:
            data = g.vertex_data(v)
            wires[v] = n.add_vertex(vtype=data.vtype, size=data.size)
        return wires[v]
    entering, leaving = [wire(same[v]) for v in g.inputs()], [wire(same[v]) for v in g.outputs()]
    for label, into, out in reversed(kept):
        n.add_edge([wire(v) for v in into], [wire(v) for v in out], label)
    # where the wires go in and out, as two boxes, because a wire may now do both, and more than once
    n.add_edge([], entering, '(in)')
    n.add_edge(leaving, [], '(out)')
    return n


def same(g: Graph, h: Graph, language: str, laws: Laws = NONE) -> bool:
    if language == 'symmetric' or language == 'loops':
        return find_iso(g, h) is not None
    if len(g.inputs()) != len(h.inputs()) or len(g.outputs()) != len(h.outputs()):
        return False
    return find_iso(normal(g, NONE if language == 'center' else laws), normal(h, NONE if language == 'center' else laws)) is not None


# --- which boxes go through the dots

def law_of(lhs: Graph, rhs: Graph) -> tuple[str, str]:
    """'copied' or 'erased', and the box, if this law says that the box goes through a dot."""
    boxes = [e for e in lhs.edges() if not is_dot(lhs, e)]
    if len(boxes) != 1:
        return '', ''
    box, label = boxes[0], str(lhs.edge_data(boxes[0]).value)
    after = [(is_dot(lhs, e), lhs.source(e)[0]) for e in lhs.edges() if e != box]
    out = lhs.target(box)
    if not out or lhs.inputs() != lhs.source(box) or sorted(v for _, v in after) != sorted(out):
        return '', ''
    other = [str(rhs.edge_data(e).value) for e in rhs.edges() if not is_dot(rhs, e)]
    one = frozenset([label])
    if {d for d, _ in after} == {'dot'} and other == [label] * 2 and same(lhs, rhs, 'products', (one, frozenset())):
        return 'copied', label
    if {d for d, _ in after} == {'end'} and not other and same(lhs, rhs, 'products', (frozenset(), one)):
        return 'erased', label
    return '', ''


def laws_in(state: ProgramState, before: float = math.inf) -> Laws:
    found: dict[str, set[str]] = {'copied': set(), 'erased': set(), '': set()}
    for name, rule in state.rules.items():
        if state.rule_sequence.get(name, 0) >= before:
            continue
        for lhs, rhs in (rule.lhs, rule.rhs), (rule.rhs, rule.lhs):
            how, label = law_of(lhs, rhs)
            found[how].add(label)
    return frozenset(found['copied']), frozenset(found['erased'])


@lru_cache(None)
def library() -> Laws:
    return laws_in(load(os.path.join(os.path.dirname(__file__), 'prelude', 'laws.chyp')).state)


def laws(prog: Loaded, before: float = math.inf) -> Laws:
    """What the file and the library say, but for a law that `byssus check` refuses, because the box may never end. A box of the file with the name of one in the library is that one, as everywhere in byssus.
    `before` leaves out the laws from that place on, for a proof, which can't use itself or what comes after it."""
    here, there = laws_in(prog.state, before), library()
    if here[1] <= there[1]:
        return here[0] | there[0], here[1] | there[1]
    ends, erased = Endings(prog), set(there[1])
    for rule in prog.state.rules.values():
        for lhs, rhs in (rule.lhs, rule.rhs), (rule.rhs, rule.lhs):
            how, label = law_of(lhs, rhs)
            if how == 'erased' and label in here[1] and label not in erased and not ends.blame(opened(lhs)):
                erased.add(label)
    return here[0] | there[0], frozenset(erased)


# --- loops

def next_steps(g: Graph) -> list[str]:
    """The programs that a program goes on with, as its last step: two after a test, one after a call, else none."""
    last = [e for e in g.edges() if g.target(e) and list(g.target(e)) == list(g.outputs())]
    if not last:
        return []
    if str(g.edge_data(last[0]).value) != 'run':
        return [str(g.edge_data(last[0]).value)]
    made_by = {v: e for e in g.edges() for v in g.target(e)}
    pick = made_by.get(g.source(last[0])[0], -1)
    if pick < 0 or str(g.edge_data(pick).value) != 'ite':
        return []
    ways = [str(g.edge_data(made_by[v]).value) if v in made_by else '' for v in g.source(pick)[1:]]
    return [w.removeprefix('quote.') for w in ways] if all(w.startswith('quote.') for w in ways) else []


def loops(prog: Loaded, name: str) -> tuple[Graph, int]:
    """The program as a drawing of where it goes next, cut open where it goes back, and how many wires were cut:
    the first outputs are to be joined to the first inputs. That is the trace of the survey's section 5."""
    if name not in prog.defs:
        raise Problem(f'{name} has no definition, and only a program can have a loop')
    steps = {name: next_steps(prog.defs[name])}
    todo = [name]
    while todo:
        for n in steps[todo.pop()]:
            if n in prog.defs and n not in steps:
                steps[n] = next_steps(prog.defs[n])
                todo.append(n)

    def reaches(a: str) -> set[str]:
        found: set[str] = set()
        ahead = [a]
        while ahead:
            for m in steps.get(ahead.pop(), []):
                if m in steps and m not in found:
                    found.add(m)
                    ahead.append(m)
        return found
    looping = {n for n in steps if any(m in reaches(m) for m in reaches(n) | {n})}
    if name not in looping:
        raise Problem(f'{name} does not go back to an earlier place as its last step, so it has no loop to draw')
    steps = {n: [m for m in ways] if n in looping else [] for n, ways in steps.items()}
    for n, ways in list(steps.items()):
        if len(ways) == 1 and ways[0] not in looping:          # a last call that never comes back is part of its box
            steps[n] = []
    # in the order of a walk that finishes what follows first. A way to a box that is still open goes back
    done: list[str] = []
    back: set[tuple[str, int]] = set()
    open_now: list[str] = []
    walk: list[tuple[str, int]] = [(name, 0)]
    while walk:
        n, i = walk.pop()
        if i == 0:
            open_now.append(n)
        if i == len(steps.get(n, [])):
            open_now.remove(n)
            done.append(n)
            continue
        walk.append((n, i + 1))
        m = steps[n][i]
        if m in open_now:
            back.add((n, i))
        elif m not in done:
            walk.append((m, 0))
    heads = [n for n in reversed(done) if any(steps[a][i] == n for a, i in back)]
    # which way comes first into a dot that joins two is no matter, so take what draws with fewer crossings
    drawings = [loop_graph(name, heads, back, steps, done[::-1], turned) for turned in (1, -1)]
    return min(drawings, key=lambda g: Layout(g, MERGE).crossings()), len(heads)


def loop_graph(name: str, heads: list[str], back: set[tuple[str, int]], steps: dict[str, list[str]], order: list[str], turned: int) -> Graph:
    g = Graph()
    cut = {n: g.add_vertex() for n in heads}
    start = g.add_vertex()
    into: dict[str, list[int]] = {n: [cut[n]] if n in cut else [] for n in order}
    into[name].append(start)
    again: dict[str, list[int]] = {n: [] for n in heads}
    leave: list[int] = []

    def join(wires: list[int]) -> int:
        at, *others = wires[::turned]
        for w in others:
            v = g.add_vertex()
            g.add_edge([at, w], [v], 'merge')
            at = v
        return at
    for n in order:
        ways = steps.get(n, [])
        out = [g.add_vertex() for _ in ways or ['']]
        g.add_edge([join(into[n])], out, n)
        for i, v in enumerate(out):
            (leave if not ways else again[ways[i]] if (n, i) in back else into[ways[i]]).append(v)
    g.set_inputs([cut[n] for n in heads] + [start])
    g.set_outputs([join(again[n]) for n in heads] + ([join(leave)] if leave else []))
    return g


# --- the picture

LOOK = STYLE + '.m{fill:currentColor}.bead{fill:currentColor}'


def arrow(points: list[tuple[float, float]]) -> str:
    """The survey's arrowhead, in the first part of the wire that is long enough, and near its end, after it crossed others."""
    parts = [(a, b) for a, b in zip(points, points[1:]) if b[0] - a[0] > 12]
    if not parts:
        return ''
    (x1, y1), (x2, y2) = parts[0]
    t = .5 if abs(y1 - y2) < .05 else .8
    m = (x1 + x2) / 2
    ps = (x1, y1), (m, y1), (m, y2), (x2, y2)
    b = (1 - t) ** 3, 3 * t * (1 - t) ** 2, 3 * t * t * (1 - t), t ** 3
    d = -3 * (1 - t) ** 2, 3 * (1 - t) ** 2 - 6 * t * (1 - t), 6 * t * (1 - t) - 3 * t * t, 3 * t * t
    x, y, dx, dy = (sum(k * p[i] for k, p in zip(w, ps)) for w, i in ((b, 0), (b, 1), (d, 0), (d, 1)))
    turn = math.degrees(math.atan2(dy, dx))
    return f'<path class="m" d="M-3 -3.2L4 0L-3 3.2Z" transform="translate({short(x)} {short(y)}) rotate({short(turn)})"/>'


def drawn(g: Graph, language: str, beads: Iterable[str] = (), traced: int = 0) -> tuple[str, float, float]:
    """The drawing in one of the languages, without the <svg> around it, its width and its height."""
    beads = set(beads)
    layout = Layout(g, {} if language == 'symmetric' else MERGE if language == 'loops' else DOTS)
    p = layout.picture(())
    side, above = 14.0 * traced, 16.0 * traced + 6 * bool(traced)
    out = [f'<g transform="translate({side} {above})">']
    ends = {}
    for (v, _), (d, _new), points in zip(layout.chains, p.wires, p.points):
        # every wire goes from left to right, so only a loop needs the survey's arrows. Nothing is mirrored here, so no box needs its corner
        out.append(f'<path class="w" d="{d}"/>' + (arrow(points) if language == 'loops' else ''))
        ends[v] = points
    for i in range(traced):
        (x1, y1), (x2, y2) = ends[g.outputs()[i]][-1], ends[g.inputs()[i]][0]
        r, top = 12.0 * (i + 1), -16.0 * (i + 1) + 8              # the first wire is on top, so its loop is the inner one
        out.append(f'<path class="w" d="M{short(x1)} {short(y1)}C{short(x1 + r)} {short(y1)} {short(x1 + r)} {short(top)} {short(x1)} {short(top)}'
                   f'L{short(x2)} {short(top)}C{short(x2 - r)} {short(top)} {short(x2 - r)} {short(y2)} {short(x2)} {short(y2)}"/>'
                   f'<path class="m" d="M3 -3.2L-4 0L3 3.2Z" transform="translate({short((x1 + x2) / 2)} {short(top)})"/>')
    for x, y, t in p.types:
        out.append(f'<text class="t" x="{short(x + 3)}" y="{short(y - 4)}">{html.escape(t)}</text>')
    for e, b in zip(layout.edges, p.boxes):
        if b.kind in ('dot', 'end'):
            out.append(f'<circle class="dot" cx="{short(b.x + 5 * (b.kind == "end") * -1)}" cy="{short(b.y)}" r="{3.5 if b.kind == "dot" else 3}"/>')
            continue
        left, top = b.x - b.width / 2, b.y - b.height / 2
        look = ' c' * (b.kind in ('const', 'quote'))
        out.append(f'<rect class="b{look}" x="{short(left)}" y="{short(top)}" width="{short(b.width)}" height="{short(b.height)}"/>'
                   f'<text x="{short(b.x)}" y="{short(b.y + 4.5)}">{html.escape(b.text)}</text>')
        if layout.label[e] in beads or language == 'computer' and constant(layout.label[e]):
            out += [f'<circle class="bead" cx="{short(b.x + b.width / 2)}" cy="{short(ends[v][0][1])}" r="3"/>' for v in g.target(e)]
    return ''.join(out) + '</g>', p.width + 2 * side, p.height + above


def sheet(parts: list[tuple[str, float, float]], between: str = '', title: str = '', style: bool = True) -> str:
    """One drawing, or several in a row with a sign between them."""
    height = max(h for _, _, h in parts)
    x, out = 0.0, []
    for i, (inside, w, h) in enumerate(parts):
        if i:
            out.append(f'<text x="{short(x + 14)}" y="{short(height / 2 + 5)}" style="font-size:18px">{between}</text>')
            x += 28
        out.append(f'<g transform="translate({short(x)} {short((height - h) / 2)})">{inside}</g>')
        x += w
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {short(x)} {short(height)}" width="{short(x)}" height="{short(height)}" role="img">'
            + f'<title>{html.escape(title)}</title>' * bool(title) + f'<style>{LOOK}</style>' * style + ''.join(out) + '</svg>')


def takes(g: Graph, language: str, known: Laws) -> None:
    """Say what is in the way if the language has no drawing for this diagram."""
    if language == 'products':
        for e in g.edges():
            label = str(g.edge_data(e).value)
            if not is_dot(g, e) and not constant(label) and not (label in known[0] and label in known[1]):
                which = 'copied' if label not in known[0] else 'erased'
                raise Problem(f'no law says that {label} can be {which}, so it is not a box of the language with products. Draw it with --in computer')


def drawing(prog: Loaded, name: str, language: str, style: bool = True) -> tuple[str, str]:
    """A definition, or both sides of a rule, as SVG, and what there is to say about it."""
    if language == 'loops':
        g, back = loops(prog, name)
        boxes = sum(str(g.edge_data(e).value) != 'merge' for e in g.edges())
        return sheet([drawn(g, language, traced=back)], title=name, style=style), f'{boxes} boxes, {back} way{"s" * (back != 1)} back'
    known = laws(prog) if language in ('products', 'computer') else NONE
    beads = known[0] & known[1] if language == 'computer' else ()
    graph: Optional[Graph] = diagram(prog, name)
    if graph is not None:
        takes(graph, language, known)
        return sheet([drawn(graph, language, beads)], title=name, style=style), f'{graph.num_edges()} boxes'
    rule = prog.state.rules.get(name) or prog.state.theorems.get(name)
    if rule is None:
        raise Problem(f'the file has no def, let or rule with the name {name}')
    for g in rule.lhs, rule.rhs:
        takes(g, language, known)
    equal = same(rule.lhs, rule.rhs, language, known)
    # that the language does not have an equation does not make it false, so the sign is a question then
    return (sheet([drawn(g, language, beads) for g in (rule.lhs, rule.rhs)], '=' if equal else '?', name, style),
            'both sides are the same drawing in this language' if equal else 'the two sides are different drawings in this language: the equation needs a law')
