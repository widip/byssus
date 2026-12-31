"""Draw diagrams, and proofs as a row of diagrams, as SVG.

Inputs are on the left, outputs on the right. A box sits one column after the last box that it needs.
Wires that pass a column get a place in it, so that they do not run through boxes. The order in each
column is the one with the fewest crossings that 24 sweeps from side to side find.
"""
from __future__ import annotations

import html
import os
from collections import defaultdict
from dataclasses import dataclass
from typing import Any, Iterable, Optional

from .kernel.graph import Graph, gen
from .kernel.matcher import find_iso, match_rule
from .kernel.parts import Part, ProofQedPart, ProofStepPart, RewritePart, TheoremPart
from .kernel.proofstate import Goal, ProofState
from .kernel.rewrite import dpo
from .kernel.rule import Rule
from . import loader, ready
from .loader import Loaded, ProgramState, load

GAP = 30          # between columns
PORTS = 16        # between wires of one box
MARGIN = 10

Node = tuple[str, int]                 # ('box', edge), ('in', i), ('out', i) or ('pass', number)
End = tuple[Node, int]                 # a node, and which of its wires


DOTS = {('copy', (1, 2)): 'dot', ('del', (1, 0)): 'end'}


def kind(label: str, ports: tuple[int, int], dots: dict[tuple[str, tuple[int, int]], str] = DOTS) -> str:
    """How a box looks. A box that is only called `copy` or `del`, with other wires, is a box."""
    if (label, ports) in dots:
        return dots[label, ports]
    if label.startswith('quote.'):
        return 'quote'
    if label.startswith(('n.', 's.')):
        return 'const'
    return 'box'


def caption(label: str) -> str:
    if label.startswith('quote.'):
        return '\u2018' + label.removeprefix('quote.') + '\u2019'
    if label.startswith('n.'):
        number = label.removeprefix('n.')
        return '\u2212' + number[1:] if number[:1] == 'm' and number[1:].isdigit() else number
    word = label.removeprefix('s.')
    return label if word.removeprefix('m').isdigit() else word        # s.5 is a word, and 5 would be the number


def wire_type(g: Graph, v: int) -> str:
    """The type of a wire as Chyp writes it: `a`, or `a^3` for three wires drawn as one. '' if it has none."""
    data = g.vertex_data(v)
    return (data.vtype or '') + (f'^{data.size}' if data.size > 1 else '')


@dataclass
class Box:
    x: float
    y: float
    width: float
    height: float
    text: str
    kind: str
    new: bool


@dataclass
class Picture:
    width: float
    height: float
    boxes: list[Box]
    wires: list[tuple[str, bool]]      # path, and whether it touches a new box
    types: list[tuple[float, float, str]]      # where a wire starts, and its type
    points: list[list[tuple[float, float]]]    # the places that each wire goes through


class Layout:
    def __init__(self, g: Graph, dots: dict[tuple[str, tuple[int, int]], str] = DOTS) -> None:
        self.g = g
        self.edges = list(g.edges())
        self.label = {e: str(g.edge_data(e).value) for e in self.edges}
        self.kind = {e: kind(self.label[e], (len(g.source(e)), len(g.target(e))), dots) for e in self.edges}
        self.gap = max([GAP] + [7 * len(wire_type(g, v)) + 14 for v in g.vertices() if wire_type(g, v)])
        self.source = {v: (('box', e), i) for e in self.edges for i, v in enumerate(g.target(e))}
        self.target = {v: (('box', e), i) for e in self.edges for i, v in enumerate(g.source(e))}
        self.column: dict[Node, int] = {}
        self.rows: dict[int, list[Node]] = defaultdict(list)
        self.links: list[tuple[End, End]] = []
        self.chains: list[tuple[int, list[End]]] = []      # each wire, with the places where it passes a column
        self.y: dict[Node, float] = {}
        self.columns()
        self.wires()
        self.order()

    # --- which column

    def columns(self) -> None:
        g = self.g
        column: dict[int, int] = {}
        # a loop, not a recursion: diagrams of whole programs are deep
        for e in self.edges:
            todo = [e]
            while todo:
                at = todo[-1]
                before = [self.source[v][0][1] for v in g.source(at) if v in self.source]
                missing = [b for b in before if b not in column]
                if missing:
                    todo += missing
                    continue
                column[at] = max([column[b] + 1 for b in before] + [1 if g.source(at) else 0])
                todo.pop()
        for e in sorted(self.edges, key=lambda e: -column[e]):      # a constant goes next to where it is used
            users = [column[self.target[v][0][1]] for v in g.target(e) if v in self.target]
            if not g.source(e) and users:
                column[e] = min(users) - 1
        first = min([*column.values(), 0 if g.inputs() else 1])
        last = max([*column.values(), 0]) + 1
        for i in range(len(g.inputs())):
            self.place(('in', i), first)
        for e in self.edges:
            self.place(('box', e), column[e])
        for i in range(len(g.outputs())):
            self.place(('out', i), last)

    def place(self, node: Node, column: int) -> None:
        self.column[node] = column
        self.rows[column].append(node)

    def wires(self) -> None:
        inputs = {v: i for i, v in enumerate(self.g.inputs())}
        outputs = {v: i for i, v in enumerate(self.g.outputs())}
        passes = 0
        for v in self.g.vertices():
            start: End = self.source[v] if v in self.source else (('in', inputs[v]), 0)
            stop: End = self.target[v] if v in self.target else (('out', outputs[v]), 0)
            chain = [start]
            for column in range(self.column[start[0]] + 1, self.column[stop[0]]):
                self.place(('pass', passes), column)
                chain.append((('pass', passes), 0))
                passes += 1
            chain.append(stop)
            self.chains.append((v, chain))
            self.links += zip(chain, chain[1:])

    # --- which height

    def ports(self, node: Node, side: int) -> int:
        return len((self.g.source, self.g.target)[side](node[1]))

    def offset(self, end: End, side: int) -> float:
        """How far a wire is from the middle of its box. Side 0 has what goes in, side 1 what comes out."""
        node, i = end
        return (i - (self.ports(node, side) - 1) / 2) * PORTS if node[0] == 'box' else 0

    def height(self, node: Node) -> float:
        if node[0] != 'box':
            return 16 if node[0] == 'pass' else 24
        if self.kind[node[1]] in ('dot', 'end'):
            return 22
        return max(26, 14 + PORTS * (max(self.ports(node, 0), self.ports(node, 1)) - 1)) + 8

    def order(self) -> None:
        into, out_of = defaultdict(list), defaultdict(list)
        for link in self.links:
            into[link[1][0]].append(link)
            out_of[link[0][0]].append(link)

        def wanted(node: Node, left: bool, right: bool) -> float:
            """The height that makes the wires of this node straight."""
            at = [self.y[a[0]] + self.offset(a, 1) - self.offset(b, 0) for a, b in into[node] if left]
            at += [self.y[b[0]] + self.offset(b, 0) - self.offset(a, 1) for a, b in out_of[node] if right]
            return sum(at) / len(at) if at else self.y[node]

        columns = sorted(self.rows)
        for c in columns:
            top = 0.0
            for node in self.rows[c]:
                self.y[node] = top + self.height(node) / 2
                top += self.height(node)
        best: Optional[tuple[int, dict[int, list[Node]], dict[Node, float]]] = None
        for sweep in range(24):
            back = sweep % 2 == 1
            for c in reversed(columns) if back else columns:
                want = {node: wanted(node, not back, back) for node in self.rows[c]}
                ends = iter([node for node in self.rows[c] if node[0] in ('in', 'out')])
                row = sorted(self.rows[c], key=lambda node: want[node])
                self.rows[c] = [next(ends) if node[0] in ('in', 'out') else node for node in row]
                self.settle(c, want)
            crossings = self.crossings()
            if best is None or crossings < best[0]:
                best = crossings, {c: list(row) for c, row in self.rows.items()}, dict(self.y)
        assert best is not None
        _, self.rows, self.y = best
        for sweep in range(14):
            for c in columns if sweep % 2 else reversed(columns):
                self.settle(c, {node: wanted(node, True, True) for node in self.rows[c]})

    def settle(self, column: int, want: dict[Node, float]) -> None:
        """Bring each node as near to where it wants to be as the order and the distances allow."""
        base, top = [], 0.0
        for node in self.rows[column]:
            base.append(top + self.height(node) / 2)
            top += self.height(node)
        blocks: list[tuple[float, int]] = []          # shift, how many nodes
        for node, at in zip(self.rows[column], base):
            blocks.append((want[node] - at, 1))
            while len(blocks) > 1 and blocks[-2][0] > blocks[-1][0]:
                (a, n), (b, m) = blocks.pop(), blocks.pop()
                blocks.append(((a * n + b * m) / (n + m), n + m))
        shifts = [shift for shift, n in blocks for _ in range(n)]
        for node, at, shift in zip(self.rows[column], base, shifts):
            self.y[node] = at + shift

    def crossings(self) -> int:
        between = defaultdict(list)
        for a, b in self.links:
            between[self.column[a[0]]].append((self.y[a[0]] + self.offset(a, 1), self.y[b[0]] + self.offset(b, 0)))
        return sum((p[0] - q[0]) * (p[1] - q[1]) < 0
                   for wires in between.values() for i, p in enumerate(wires) for q in wires[:i])

    # --- the picture

    def width(self, node: Node) -> float:
        if node[0] != 'box':
            return 0
        label = self.label[node[1]]
        return 10 if self.kind[node[1]] in ('dot', 'end') else max(30, 8.2 * len(caption(label)) + 16)

    def picture(self, new: Iterable[int]) -> Picture:
        new = set(new)
        middle, span, x = {}, {}, 22.0
        for c in sorted(self.rows):
            span[c] = max([self.width(node) for node in self.rows[c]] + [4])
            middle[c] = x + span[c] / 2
            x += span[c] + self.gap
        top = min([self.y[n] - self.height(n) / 2 for n in self.y], default=0) - MARGIN
        low = max([self.y[n] + self.height(n) / 2 for n in self.y], default=0) + MARGIN
        boxes = [Box(middle[self.column['box', e]], self.y['box', e] - top, self.width(('box', e)), self.height(('box', e)) - 8,
                     caption(self.label[e]), self.kind[e], e in new) for e in self.edges]
        wires, types, through = [], [], []
        for v, chain in self.chains:
            points: list[tuple[float, float]] = []
            for j, (node, i) in enumerate(chain):
                c, y = self.column[node], self.y[node] - top
                if node[0] == 'pass':
                    points += [(middle[c] - span[c] / 2, y), (middle[c] + span[c] / 2, y)]
                    continue
                side = 1 if j == 0 else -1                   # it leaves on the right, or arrives on the left
                y += self.offset((node, i), j == 0)
                edge = (middle[c] + side * span[c] / 2, y)
                dot = node[0] == 'box' and self.kind[node[1]] == 'dot'
                on_box = (middle[c], self.y[node] - top) if dot else (middle[c] + side * self.width(node) / 2, y)
                points += [on_box, edge][::side]
            touched = any(ends.get(v, (('', -1), 0))[0][1] in new for ends in (self.source, self.target))
            wires.append((curve(points), touched))
            through.append(points)
            if wire_type(self.g, v):
                types.append((*points[1 if chain[0][0][0] == 'box' else 0], wire_type(self.g, v)))
        return Picture(x - self.gap + 22, low - top, boxes, wires, types, through)


def short(x: float) -> str:
    return f'{x:.1f}'.removesuffix('.0')


def curve(points: list[tuple[float, float]]) -> str:
    path = f'M{short(points[0][0])} {short(points[0][1])}'
    for (x1, y1), (x2, y2) in zip(points, points[1:]):
        if abs(y1 - y2) < .05:
            path += f'L{short(x2)} {short(y2)}'
        else:
            m = short((x1 + x2) / 2)
            path += f'C{m} {short(y1)} {m} {short(y2)} {short(x2)} {short(y2)}'
    return path


STYLE = ('svg{background:var(--box,#fff)}.w{fill:none;stroke:currentColor;stroke-width:1.5}.b{fill:var(--box,#fff);stroke:currentColor;stroke-width:1.5}'
         '.c{fill:var(--const,#eee)}.dot{fill:currentColor}.new{stroke:var(--new,#c1121f);stroke-width:2.5}.dot.new{fill:var(--new,#c1121f)}'
         'text.new{stroke:none}'
         'text{font:13px ui-monospace,Menlo,Consolas,monospace;fill:currentColor;text-anchor:middle}text.t{font-size:10px;text-anchor:start}')


def svg(g: Graph, new: Iterable[int] = (), title: str = '', style: bool = True) -> str:
    """The diagram as an SVG. The boxes in `new` stand out. Colours follow the text around it, and the
    CSS variables --box, --const and --new. A page with many of them can have STYLE once."""
    p = Layout(g).picture(new)
    w, h = short(p.width), short(p.height)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img">']
    out += [f'<title>{html.escape(title)}</title>'] * bool(title)
    out += [f'<style>{STYLE}</style>'] * style
    out += [f'<path class="w{" new" * hot}" d="{d}"/>' for d, hot in p.wires]
    out += [f'<text class="t" x="{short(x + 3)}" y="{short(y - 4)}">{html.escape(t)}</text>' for x, y, t in p.types]
    for b in p.boxes:
        hot = ' new' * b.new
        if b.kind in ('dot', 'end'):
            r = 4.5 if b.kind == 'dot' else 3
            out.append(f'<circle class="dot{hot}" cx="{short(b.x)}" cy="{short(b.y)}" r="{r}"/>')
            continue
        look, mark = ' c' * (b.kind in ('const', 'quote')), ' class="new"' * b.new
        out.append(f'<rect class="b{look}{hot}" x="{short(b.x - b.width / 2)}" y="{short(b.y - b.height / 2)}" '
                   f'width="{short(b.width)}" height="{short(b.height)}" rx="{13 if b.kind == "const" else 2}"/>'
                   f'<text{mark} x="{short(b.x)}" y="{short(b.y + 4.5)}">{html.escape(b.text)}</text>')
    return ''.join(out) + '</svg>'


# --- proofs

@dataclass
class Frame:
    graph: Graph
    rule: str             # the rule that led here, with a - when it is used from right to left; '' at the start
    new: set[int]         # the boxes that this step put there


def step(state: ProgramState, part: RewritePart) -> tuple[set[int], set[int]]:
    """Do the step again: the boxes that go, in its left side, and those that come, in its right side."""
    assert part.lhs is not None and part.rhs is not None
    if part.tactic != 'rule' or not part.tactic_args:
        return set(), set()
    rule, _ = ProofState(state, part.sequence, [Goal(Rule(part.lhs, part.rhs))]).lookup_rule(str(part.tactic_args[0]))
    if rule is not None:
        for match in match_rule(rule, part.lhs):
            for made in dpo(rule, match):
                iso = find_iso(made.codomain, part.rhs)
                if iso is not None:
                    return set(match.edge_map.values()), {iso.edge_map[e] for e in made.edge_map.values()}
    return set(), set()


def proof_parts(state: ProgramState, name: str) -> list[RewritePart]:
    parts: list[RewritePart] = []
    inside = False
    for p in state.parts:
        if isinstance(p, TheoremPart):
            inside = p.name == name
        elif isinstance(p, ProofQedPart):
            inside = False
        elif isinstance(p, RewritePart) and (p.name == name or inside):
            parts.append(p)
    return parts


def frames(state: ProgramState, name: str) -> list[Frame]:
    """The proof of `name` as one walk from its left side to its right side.

    A proof may rewrite both sides until they meet; the second half is then walked backwards.
    The proofs must have been checked before (`check_proofs`)."""
    out: list[Frame] = []
    back: list[Frame] = []
    for p in proof_parts(state, name):
        if p.lhs is None or p.rhs is None or p.status != Part.VALID:
            return []
        gone, new = step(state, p)
        rule = ' and '.join(a for a in map(str, p.tactic_args) if not a.startswith('+')) or p.tactic
        if p.lhs_side == 'RHS' or back:
            if not back:
                back.append(Frame(p.lhs, '', set()))
            back[-1].rule = rule.removeprefix('-') if rule.startswith('-') else '-' + rule
            back[-1].new = gone
            back.append(Frame(p.rhs, '', set()))
        else:
            out += [Frame(p.lhs, '', set())] * (not out) + [Frame(p.rhs, rule, new)]
    if back and not out:
        return [Frame(back[-1].graph, '', set()), *reversed(back[:-1])]
    return out + back[:-1][::-1]


PAGE = '''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>@NAME@</title>
<style>:root{color-scheme:light dark;--box:light-dark(#fff,#16191f);--const:light-dark(#e8edf2,#2a303a);--new:light-dark(#c1121f,#ff7a80)}
body{margin:24px;font:16px/1.5 system-ui,sans-serif;background:light-dark(#fff,#0f1217);color:light-dark(#111,#eee)}
code{font-family:ui-monospace,monospace}div{overflow:auto}button{font:inherit;min-width:44px;min-height:44px}input{width:min(60vw,500px)}@STYLE@</style></head>
<body><h1><code>@NAME@</code></h1><p><button id="b" aria-label="Previous step">&larr;</button> <input id="r" type="range" min="0" value="0" aria-label="Step"> <button id="f" aria-label="Next step">&rarr;</button></p>
<p id="t"></p><div>@STEPS@</div>
<script>{const s=[...document.querySelectorAll('div>section')],r=document.getElementById('r'),t=document.getElementById('t');r.max=s.length-1;
const show=()=>{s.forEach((e,i)=>e.hidden=i!=r.value);t.textContent=`Step ${r.value} of ${r.max}`+(s[r.value].title?`, by ${s[r.value].title}`:'')};
r.oninput=show;for(const[i,d]of[['b',-1],['f',1]])document.getElementById(i).onclick=()=>{r.value=+r.value+d;show()};show()}</script></body></html>
'''


def page(name: str, walk: list[Frame]) -> str:
    """The proof as a page of its own, one diagram for each step."""
    steps = ''.join(f'<section title="{html.escape(f.rule)}">{svg(f.graph, f.new, style=False)}</section>' for f in walk)
    return PAGE.replace('@STYLE@', STYLE).replace('@NAME@', html.escape(name)).replace('@STEPS@', steps)


def load_closed(path: str, name: str) -> Loaded:
    """The file, with the small shared names of lib/pure/wires.chyp, such as `unpair`, as one box each. Chyp opens a `let` where it is used, which
    is right for proofs and hides from a reader what the program says. `name` itself stays open, to draw what is in it."""
    named = ProgramState._named                  # what the loader calls after each `let`, `gen`, `def` and `rule`

    def closed(self: ProgramState, word: str, meta: Any, before: int) -> None:
        named(self, word, meta, before)
        if word != name and word in self.graphs and self._file().replace(os.sep, '/').endswith('/pure/wires.chyp'):
            g = self.graphs[word]
            self.graphs[word] = gen(word, g.domain(), g.codomain())
    known = dict(loader.befores)                 # the library as it was read before has these names open
    loader.befores.clear()
    ProgramState._named = closed                                    # type: ignore[assignment, method-assign]
    try:
        with ready.nothing_kept():
            return load(path)
    finally:
        loader.befores.clear()                   # and no other file may get them closed
        loader.befores.update(known)
        ProgramState._named = named                                 # type: ignore[method-assign]


def diagram(prog: Loaded, name: str) -> Optional[Graph]:
    """What a `def` or `let` of this name stands for."""
    return prog.defs.get(name) or prog.state.graphs.get(name)
