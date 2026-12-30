"""Pick instructions for a piece of a program, and put them in an order.

The rules of x86/pick_checked.chyp rewrite the piece, with the chyp kernel's matcher, until every box is an instruction.
"""
from __future__ import annotations

import os
from collections import Counter
from dataclasses import dataclass, field
from typing import Any, Iterator, Optional

from ..diagram import Unsupported, atom, term
from ..kernel.graph import Graph
from ..kernel.matcher import match_rule
from ..kernel.rewrite import dpo
from ..kernel.rule import Rule
from ..loader import Loaded, constant, topological
from ..rewriter import names, redraw
from .pieces import ADDRESSES, CALLS, DEVICES, PLACES, Held, Piece, outside
from .plan import in_turn
from .users import CHECK, WRITES, waiting


RULES = 'pick_checked.chyp'                      # in the folder of each group


# ------------------------------------------------------------ picking instructions

def early_checks(g: Graph) -> int:
    """How many of the boxes that may write something need the answer of a check."""
    def kind(name: str) -> int:
        if name in ('must.equal', 'x86.cmpq.jne'):
            return CHECK
        return WRITES if name in DEVICES or name.startswith(('syscall.', 'linux.', 'clib.', 'call.', 'checked.')) else 0
    return waiting([(list(g.target(e)), (list(g.source(e)), kind(str(g.edge_data(e).value)))) for e in topological(g)])


Step = tuple[str, dict[str, tuple[int, int]], str]
# A step of a proof: the diagram as text, its boxes that the rules do not know, and the rule. The diagrams themselves took 6 GB for a large program


class Picker:
    """Rewrites a piece with the rules of x86/pick_checked.chyp until only instructions are left."""

    def __init__(self, prog: Loaded) -> None:
        self.known = prog.state.graphs
        self.defs = prog.defs                    # what its boxes are made of
        self.files = {f for f, _ in prog.state.where.values()}
        self.done: dict[Any, tuple[Graph, list[Step]]] = {}
        self.rules: dict[str, Rule] = {}
        self.turns: dict[str, Rule] = {}
        for n in prog.state.rules:
            if os.path.basename(prog.state.where.get(n, ('', 0))[0]) == RULES:
                if n.startswith('pick_'):
                    self.rules[n] = prog.state.rules[n]
                elif n.startswith('turn_'):
                    self.turns[n] = prog.state.rules[n]
        self.need = {n: names(r.lhs) for n, r in {**self.rules, **self.turns}.items()}
        # instructions whose two operands may change places, and give the same answer
        self.either = {self.main(r) for r in self.turns.values() if self.main(r) == self.main(r, right=True)
                       and names(r.lhs) == names(r.rhs)}

    def main(self, r: Rule, right: bool = False) -> str:
        return next(n for n in names(r.rhs if right else r.lhs) if n.startswith('x86.') and not n.startswith('x86.if'))

    def knows(self, box: str, second: int) -> bool:
        """Whether there is a rule for exactly this box with this constant."""
        return any(n == Counter([box, atom(second)]) for n in self.need.values())

    def pick(self, g: Graph) -> tuple[Graph, list[Step]]:
        # functions are often drawn again, when more is known about the others
        key = tuple(g.inputs()), tuple(g.outputs()), tuple(
            (g.edge_data(e).value, tuple(g.source(e)), tuple(g.target(e))) for e in g.edges())
        if key not in self.done:
            steps: list[Step] = []
            while found := self.next(g):
                g, rule = found
                steps.append((term(g), self.others(g), rule))
            self.done[key] = g, steps
        return self.done[key]

    def others(self, g: Graph) -> dict[str, tuple[int, int]]:
        """The boxes in it that x86/pick_checked.chyp does not have, with how many wires go in and out."""
        boxes = {str(g.edge_data(e).value): (len(g.source(e)), len(g.target(e))) for e in g.edges()}
        return {n: ab for n, ab in boxes.items() if n not in self.known and n not in ('copy', 'del')}

    def next(self, g: Graph) -> Optional[tuple[Graph, str]]:
        have = names(g)
        for n, r in self.rules.items():
            for h in self.places(g, n, r, have):
                # what is written before a check stays written if it fails, so do not make a check earlier
                if not n.startswith('pick_same') or early_checks(h) <= early_checks(g):
                    return h, n
        # a constant can be a source but not a destination
        for n, r in self.turns.items():
            for h in self.places(g, n, r, have, constants=True):
                return h, n
        return None

    def maker(self, g: Graph, v: int) -> str:
        e = next(iter(g.in_edges(v)), None)
        return '' if e is None else str(g.edge_data(e).value)

    def places(self, g: Graph, n: str, r: Rule, have: Counter[str], constants: bool = False) -> Iterator[Graph]:
        if any(have[x] < k for x, k in self.need[n].items()):
            return
        for m in match_rule(r, g):
            if constants:
                # the rule starts with `sw`: its first input is the destination
                there, here = [isinstance(constant(self.maker(g, m.vertex_map[v])), int) for v in r.lhs.inputs()]
                if not there or here:
                    continue
            for h in dpo(r, m):
                yield h.codomain


# ------------------------------------------------------------ from diagrams to operations on named values

class Var:
    """A number that is only known when the program runs."""
    made = 0

    def __init__(self) -> None:
        Var.made += 1
        self.number = Var.made

    def __hash__(self) -> int:
        return self.number                       # so that sets of them have the same order in every run


Operand = Any                                    # a Var, or an int


@dataclass
class Op:
    box: str
    outs: list[Var]
    args: list[Operand]
    test: str = ''                               # for a jump, a `set` or a `cmov`: which condition


@dataclass
class Block:
    piece: Piece
    inputs: list[Var]
    ops: list[Op]
    test: Optional[Op]                           # the comparison before a branch
    outputs: list[list[Operand]]                 # for each place it goes to, or what it returns
    world: set[Var]
    pairs: list[Held] = field(default_factory=list)
    ways: list[list[tuple[Operand, ...]]] = field(default_factory=list)       # for each of these places, the pairs it gets


def stores(box: str) -> bool:
    return box.startswith('x86.') and box.endswith(('.store', '.store.at', '.store.by8'))


def block(piece: Piece) -> Block:
    """Put the boxes in an order. Whatever looks at the memory or the output comes
    before the box that changes it."""
    d, wire = redraw(piece.picked)
    label = {w: b for b, _, outs in d.boxes for w in outs}
    maker = {w: b for b in d.boxes for w in b[2]}
    kind: dict[int, str] = {w: k for w, k in zip(d.inputs, piece.inputs)}
    outputs = [wire[v] for v in piece.picked.outputs()]
    var: dict[int, Var] = {w: Var() for w in range(d.count)}

    def operand(w: int) -> Operand:
        c = constant(label.get(w, ''))
        if isinstance(c, int):
            if not -2**63 <= c < 2**63:
                raise Unsupported(f'{piece.name}: the constant {c} does not fit in 64 bits')
            return c
        return var[w]
    # boxes that are written together with another one: a comparison, and the test that reads its flags
    todo = [b for b in d.boxes if not isinstance(constant(b[0]), int)]
    told = [operand(w) for w in outputs]
    outputs = outputs[:piece.outputs]
    changes: dict[int, tuple[str, list[int], list[int]]] = {}
    kind.update({w: 'mem' for b in todo if b[0] == 'heap' for w in b[2]})
    for b in todo:
        if b[0].startswith('call.') and not {'mem', 'out'} & set(CALLS[b[0]]):
            continue                             # a function that does not give the world back only looks at it
        if stores(b[0]) or b[0] in DEVICES or b[0].startswith(('syscall.', 'linux.', 'clib.', 'call.', 'checked.')):
            for w in b[1]:
                if b[0] == 'syscall.write' and w == b[1][3]:
                    continue                     # it only reads the memory
                if kind.get(w, 'number') != 'number' or stores(b[0]) and w == b[1][-1]:
                    if w in changes or w in outputs:
                        raise Unsupported(f'{piece.name} uses the world twice; there is only one, so pass it on')
                    changes[w] = b
            if b[0] in DEVICES:
                kind[b[2][-1]] = 'out'
            elif outside(b[0]):
                kind[b[2][1]] = 'mem'
            elif b[0] == 'syscall.read':
                kind.update(zip(b[2][1:], ('mem', 'out')))
            elif b[0] == 'syscall.write':
                kind[b[2][1]] = 'out'
            elif stores(b[0]):
                kind[b[2][0]] = 'mem'
            else:
                kind.update({w: k for w, k in zip(b[2], CALLS[b[0]])})
    ops: list[Op] = []
    world = {var[w] for w, k in kind.items() if k != 'number'}

    def compare(w: int) -> tuple[str, list[Operand]]:
        """The condition and the operands behind a test."""
        name, flags, _ = maker[w]
        cmp = maker[flags[0]]
        assert name.startswith('x86.if_') and cmp[0] == 'x86.cmpq'
        return name[len('x86.if_'):], [operand(v) for v in cmp[1]]
    test = None
    place = {id(b): i for i, b in enumerate(d.boxes)}

    def calls(w: int) -> bool:
        return w in maker and maker[w][0].startswith(('call.', 'checked.'))

    def before(b: tuple[str, list[int], list[int]]) -> Iterator[int]:
        """The boxes that come before this one. Whatever takes the world is first, so that few numbers have to be kept meanwhile."""
        for w in sorted(b[1], key=lambda w: (kind.get(w, 'number') == 'number', not calls(w))):
            if w in maker:
                yield place[id(maker[w])]
            if changes.get(w) is b:
                yield from (place[id(o)] for o in todo if o is not b and w in o[1])
    def counts(w: int) -> bool:
        """Whether this is only a number that came in, plus or minus a constant. As the last step it can take the place of the old one."""
        return w in maker and maker[w][0].startswith(('x86.addq', 'x86.subq')) and all(v not in maker or isinstance(constant(maker[v][0]), int) for v in maker[w][1])
    ends = [*sorted(outputs, key=lambda w: (kind.get(w, 'number') == 'number', counts(w))), *(wire[v] for v in piece.picked.outputs()[piece.outputs:])]
    # a call that nobody uses is only drawn if it may never end, so make it before anything can be seen
    used = {*ends, *(w for b in d.boxes for w in b[1])}
    gone = [i for i, b in enumerate(d.boxes) if b[0].startswith('call.') and used.isdisjoint(b[2])]
    start = [*gone, *(place[id(maker[w])] for w in ends if w in maker)]
    order = in_turn(start, [(i, list(before(b))) for i, b in enumerate(d.boxes)])
    if start and not order:
        raise Unsupported(f'{piece.name}: the world is changed before something else looks at it')
    for b in (d.boxes[i] for i in order):
        if isinstance(constant(b[0]), int):
            continue
        name, args, outs = b
        if name == 'x86.cmpq' or name.startswith('x86.if_'):
            continue
        cond = ''
        operands = [operand(w) for w in args]
        if name in ('x86.set', 'x86.cmovq'):
            if not label.get(args[0], '').startswith('x86.if_'):
                raise Unsupported(f'{piece.name}: {name} without a comparison')
            cond, compared = compare(args[0])
            operands = compared + operands[1:]
        elif not (name.startswith(('call.', 'checked.', *ADDRESSES, 'x86.')) or name in ('syscall.write', 'syscall.read', 'heap', *PLACES) or outside(name)):
            raise Unsupported(f'{piece.name}: no rule in x86/pick_checked.chyp turns the box {name} into an instruction')
        ops.append(Op(name, [var[w] for w in outs], operands, cond))
    if piece.end == 'branch':
        cond, compared = compare(outputs[0])
        test = Op('x86.cmpq', [], compared, cond)
        outputs = outputs[1:]
    rest = [operand(w) for w in outputs]
    given: list[list[Operand]] = []
    for _, n in piece.to or [(None, len(rest))]:
        given.append(rest[:n])
        rest = rest[n:]
    pairs = [Held(told[h.word], told[h.kind[0]] if isinstance(h.kind, list) else h.kind, [told[w] for w in h.inside], h.owned, h.part)
             for h in piece.pairs]
    return Block(piece, [var[w] for w in d.inputs], ops, test, given, world, [h for h in pairs if isinstance(h.word, Var)])


def variables(xs: Any) -> set[Var]:
    return {x for x in xs if isinstance(x, Var)}
