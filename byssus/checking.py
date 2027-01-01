"""Checks proofs as Chyp does, for programs that have no Python: the native byssus. `byssus check` itself asks Chyp's own code, in kernel/, and the
tests compare the two.

A file is one list, in the order in which it is read, imported files first: what `said` gives. Each entry is (kind, (left, (right, steps))):
  'given'    a rule: left = right. No steps
  'def'      the same, for what a definition says
  'rewrite'  the steps show left = right, and what comes after can use it as a rule
  'theorem'  the same, but it can't be used as a rule. Its steps begin at one side of what is still to be shown
  'other'    a theorem of another file: it can't be used, and its proof is not here
A diagram is as in proving.py, with any words as labels and wires numbered from 1. All wires have the same type.
A step is (side, (how, diagram)), where side is 'left' or 'right' in a theorem. The diagram may be 'left' or 'right' too, for that side as it is by then.
  how: ('rule', (entry, backwards)), the entry by its number in the list, from 1
       ('simp', (1 if it stops at large diagrams, (definitions, other rules))), both lists of (entry, backwards)
       ('unknown', 0), which never holds. Nor does a step without `by` in Chyp
An entry can only use entries before it.

The answer of `checked` is a list of (number of the entry, the first step that does not hold), for each entry with a proof. The steps count from 1. 0 means that the proof holds.
If all steps hold and something is left to show, it is the step after the last.

prelude/compiler/checking.chyp is made from the functions below the line, by case-studies/python-to-chyp/make.py.
"""
from __future__ import annotations

from typing import Any, Optional

from . import proving, written
from .backed import as_list, backed
from .diagram import Unsupported
from .kernel.graph import Graph
from .kernel.parts import ApplyTacticPart, ProofQedPart, ProofStartPart, RewritePart, TheoremPart
from .unread import get, put

FILE = 'prelude/compiler/checking.chyp'
AS_IS = (lambda v: v), (lambda v: v)
AFTER = 'proving'          # see make.py
OTHERS = {'onto': ('written.onto', 2), 'length': ('written.length', 1), 'has': ('written.has', 2),
          'same': ('proving.same', 2), 'makers': ('proving.makers', 1), 'users': ('proving.users', 1), 'changed': ('proving.changed', 4),
          'renamed': ('proving.renamed', 2)}
onto, length, has = written.onto, written.length, written.has
same, makers, users, changed, renamed = proving.same, proving.makers, proving.users, proving.changed, proving.renamed


# ------------------------------------------------ from what the loader read
def drawn(g: Optional[Graph]) -> Any:
    """A diagram of Chyp's as one of ours."""
    if g is None:
        raise Unsupported('a term with a mistake')
    wires = {v: i for i, v in enumerate(g.vertices(), 1)}
    if any((d := g.vertex_data(v)).vtype is not None or d.size != 1 for v in wires):
        raise Unsupported('wires of more than one type')
    boxes = as_list((i, (str(d.value), (as_list(wires[v] for v in d.s), as_list(wires[v] for v in d.t)))) for i, d in enumerate(map(g.edge_data, g.edges()), 1))
    return len(wires) + g.num_edges() + 1, (boxes, (as_list(wires[v] for v in g.inputs()), as_list(wires[v] for v in g.outputs())))


def said(st: Any) -> tuple[Any, list[tuple[str, list[int]]]]:
    """The rules that a file has, and its proofs, as `checked` wants them. Then (name, line of each step) for each entry, by number."""
    order = sorted(st.rule_sequence, key=st.rule_sequence.get)
    number = {n: i for i, n in enumerate(order, 1)}

    def use(rule: str) -> Any:
        return number.get(rule.strip('- '), 0), int(rule[0] == '-')

    def how(p: Any) -> Any:
        args = [str(a) for a in p.tactic_args]
        if p.tactic == 'rule' and args:
            return 'rule', use(args[0])
        if p.tactic != 'simp':
            return 'unknown', 0
        rules = [a for a in args if a[0] != '+']
        defs = [r for r in (rules if '+nodefs' in args else [n for n in order if st.rule_sequence[n] <= p.sequence]) if r.endswith('_def')]
        return 'simp', (int('+nobound' not in args), (as_list(map(use, defs)), as_list(use(r) for r in rules if not r.endswith('_def'))))

    def target(p: Any) -> Any:
        return {'LHS': 'left', 'RHS': 'right'}[p.rhs_side] if p.rhs_side else drawn(p.rhs)
    found: dict[str, Any] = {}
    theorem: Any = None
    for p in st.parts:
        if isinstance(p, TheoremPart):
            theorem = found[p.name] = ['theorem', p.formula.lhs, p.formula.rhs, []]
        elif isinstance(p, RewritePart) and p.name:
            e = found.setdefault(p.name, ['rewrite', p.lhs, p.rhs, []])
            e[2] = p.rhs or p.lhs
            if not p.stub:
                e[3].append(('left', (how(p), drawn(p.rhs)), p.line))
        elif isinstance(p, RewritePart):
            theorem[3].append(('left' if p.lhs_side == 'LHS' else 'right', (how(p), target(p)), p.line))
        elif isinstance(p, ApplyTacticPart):
            raise Unsupported('`apply` in a proof')
        else:
            assert not isinstance(p, (ProofStartPart, ProofQedPart)) or theorem
    file, names = [], []
    for n in order + [n for n in found if n not in number]:             # Chyp makes no rule of a rewrite without steps
        kind, left, right, steps = found.get(n) or (('def' if n.endswith('_def') and n[:-4] in st.defs else 'given', st.rules[n].lhs, st.rules[n].rhs, []) if n in st.rules else ('other', st.theorems[n].lhs, st.theorems[n].rhs, []))
        file.append((kind, (drawn(left), (drawn(right), as_list((side, step) for side, step, _ in steps)))))
        names.append((n, [line for _, _, line in steps]))
    return as_list(file), names


# ------------------------------------------------------------ from here on also in Chyp
# ---------- where the left side of a rule is in a diagram. `p` is that side and `g` the diagram, each as (diagram, (wire -> its maker, wire -> its user))
def looked_at(g):
    return (g, (makers(g[1][0]), users(g[1][0])))


def partner(k, l):
    while type(l) is tuple:
        if l[0][0] == k:
            return l[0][1]
        l = l[1]
    return 0


def taken(k, l):
    while type(l) is tuple:
        if l[0][1] == k:
            return 1
        l = l[1]
    return 0


# what is found so far is (pairs of wires, pairs of boxes), each (in p, in g). This adds box a of p at box b of g, and all that wires join to it, or gives 0
def grown(p, g, a, b, so):
    todo = ((a, b), 0)
    wires = so[0]
    boxes = so[1]
    while type(todo) is tuple:
        a = todo[0][0]
        b = todo[0][1]
        todo = todo[1]
        k = partner(a[0], boxes)
        if k:
            if k != b[0]:
                return 0
        else:
            if taken(b[0], boxes) or a[1][0] != b[1][0]:
                return 0
            boxes = ((a[0], b[0]), boxes)
            r = ports(p, g, a[1][1][0], b[1][1][0], wires, todo)
            if type(r) is tuple:
                r = ports(p, g, a[1][1][1], b[1][1][1], r[0], r[1])
            if type(r) is not tuple:
                return 0
            wires = r[0]
            todo = r[1]
    return (wires, boxes)


def ports(p, g, l, r, wires, todo):
    while type(l) is tuple:
        if type(r) is not tuple:
            return 0
        k = partner(l[0], wires)
        if k:
            if k != r[0]:
                return 0
        else:
            if taken(r[0], wires):
                return 0
            wires = ((l[0], r[0]), wires)
            a = get(l[0], p[1][0])
            if type(a) is tuple:
                b = get(r[0], g[1][0])
                if type(b) is not tuple:
                    return 0
                todo = ((a, b), todo)
            a = get(l[0], p[1][1])
            if type(a) is tuple:
                b = get(r[0], g[1][1])
                if type(b) is not tuple:
                    return 0
                todo = ((a, b), todo)
        l = l[1]
        r = r[1]
    return 0 if type(r) is tuple else (wires, todo)


# one box for each connected part of p, and then its wires that go through it alone, as (1, box) and (0, wire)
def pieces(p):
    l = p[0][1][0]
    seen = (0, 0)
    out = 0
    while type(l) is tuple:
        if partner(l[0][0], seen[1]) == 0:
            seen = grown(p, p, l[0], l[0], seen)
            out = ((1, l[0]), out)
        l = l[1]
    l = p[0][1][1][0]
    while type(l) is tuple:
        if partner(l[0], seen[0]) == 0:
            out = ((0, l[0]), out)
        l = l[1]
    return onto(out, 0)


# where a piece could be, the newest places first
def places(piece, g):
    l = g[0][1][0]
    out = 0
    if piece[0]:
        while type(l) is tuple:
            if l[0][1][0] == piece[1][1][0]:
                out = (l[0], out)
            l = l[1]
        return out
    out = onto(g[0][1][1][0], 0)
    while type(l) is tuple:
        out = onto(l[0][1][1][1], out)
        l = l[1]
    return out


# goes on with the search: (what is found, the search after it), or 0. A search is a list of (so far, (pieces to find, places for the first one))
def next_place(p, g, search):
    while type(search) is tuple:
        so = search[0][0]
        rest = search[0][1][0]
        free = search[0][1][1]
        search = search[1]
        if type(rest) is not tuple:
            if convex(p, g, so):
                return (so, search)
        elif type(free) is tuple:
            search = ((so, (rest, free[1])), search)
            if rest[0][0]:
                so = grown(p, g, rest[0][1], free[0], so)
            elif taken(free[0], so[0]):
                so = 0
            else:
                so = (((rest[0][1], free[0]), so[0]), so[1])
            if type(so) is tuple:
                search = ((so, (rest[1], places(rest[1][0], g) if type(rest[1]) is tuple else 0)), search)
    return 0


def new_search(p, g):
    l = pieces(p)
    return (((0, 0), (l, places(l[0], g) if type(l) is tuple else 0)), 0)


# no way in g leads from what comes out of the place to what goes in
def convex(p, g, so):
    ends = 0
    l = p[0][1][1][0]
    while type(l) is tuple:
        ends = put(partner(l[0], so[0]), 1, ends)
        l = l[1]
    todo = 0
    l = p[0][1][1][1]
    while type(l) is tuple:
        todo = (partner(l[0], so[0]), todo)
        l = l[1]
    seen = 0
    while type(todo) is tuple:
        b = get(todo[0], g[1][1])
        todo = todo[1]
        if type(b) is tuple:
            if get(b[0], seen) == 0:
                seen = put(b[0], 1, seen)
                l = b[1][1][1]
                while type(l) is tuple:
                    if get(l[0], ends):
                        return 0
                    todo = (l[0], todo)
                    l = l[1]
    return 1


# ---------- the diagram with the right side of the rule there
def replaced(p, right, g, so):
    ins = p[0][1][1][0]
    outs = p[0][1][1][1]
    n = g[0][0]
    # a wire that goes through the left side alone is cut in two
    cuts = 0
    ends = 0
    l = outs
    while type(l) is tuple:
        w = partner(l[0], so[0])
        if has(l[0], ins):
            cuts = ((w, n), cuts)
            w = n
            n = n + 1
        ends = (w, ends)
        l = l[1]
    ends = onto(ends, 0)
    gone = 0
    l = so[1]
    while type(l) is tuple:
        gone = (l[0][1], gone)
        l = l[1]
    h = changed((n, g[0][1]), gone, 0, cuts)
    # the wires of the right side
    t = 0
    l = right[1][1][0]
    while type(l) is tuple:
        t = put(l[0], partner(ins[0], so[0]), t)
        ins = ins[1]
        l = l[1]
    names = 0
    l = right[1][1][1]
    while type(l) is tuple:
        w = get(l[0], t)
        if w:
            names = ((ends[0], w), names)
        else:
            t = put(l[0], ends[0], t)
        ends = ends[1]
        l = l[1]
    new = 0
    l = right[1][0]
    while type(l) is tuple:
        w = l[0][1][1][1]
        while type(w) is tuple:
            if get(w[0], t) == 0:
                t = put(w[0], n, t)
                n = n + 1
            w = w[1]
        l = l[1]
    l = right[1][0]
    while type(l) is tuple:
        new = ((l[0][1][0], (renamed(l[0][1][1][0], t), renamed(l[0][1][1][1], t))), new)
        l = l[1]
    return changed((n, h[1]), 0, onto(new, 0), names)


# ---------- one step
# (left, right) of the entry, or 0 if it can't be used here
def rule_of(use, here, entries):
    if here <= use[0]:
        return 0
    e = get(use[0], entries)
    if type(e) is not tuple:
        return 0
    if e[0] == 'theorem' or e[0] == 'other':
        return 0
    if use[1]:
        return (e[1][1][0], e[1][0])
    return (e[1][0], e[1][1][0])


# is `goal` one application of the rule away from g?
def by_rule(rule, g, goal):
    if length(goal[1][0]) + length(rule[0][1][0]) != length(g[1][0]) + length(rule[1][1][0]):
        return 0
    p = looked_at(rule[0])
    g = looked_at(g)
    search = new_search(p, g)
    while type(search) is tuple:
        r = next_place(p, g, search)
        search = 0
        if type(r) is tuple:
            if same(replaced(p, rule[1], g, r[0]), goal):
                return 1
            search = r[1]
    return 0


# g with the rule used once, or 0
def once(rule, g):
    p = looked_at(rule[0])
    g = looked_at(g)
    r = next_place(p, g, new_search(p, g))
    return replaced(p, rule[1], g, r[0]) if type(r) is tuple else 0


def size(g):
    n = length(g[1][1][0])
    l = g[1][0]
    while type(l) is tuple:
        n = n + 1 + length(l[0][1][1][1])
        l = l[1]
    return n


# Chyp's `simp` on one side: the rules one after the other, each as often as it goes, until none does. It stops after 255 times, and where `bound` is set
# before a round with a diagram of size 400
def simplified(rules, g, bound):
    n = 0
    more = 1
    while more:
        more = 0
        if n < 255 and (bound == 0 or size(g) < 400):
            l = rules
            while type(l) is tuple:
                h = once(l[0], g)
                if type(h) is tuple:
                    g = h
                if type(h) is tuple and n < 255:
                    n = n + 1
                    more = 1
                else:
                    l = l[1]
    return g


def rules_of(l, here, entries):
    out = 0
    while type(l) is tuple:
        r = rule_of(l[0], here, entries)
        if type(r) is not tuple:
            return 1
        out = (r, out)
        l = l[1]
    return onto(out, 0)


# the definitions are opened in the left sides of the other rules first
def prepared(l, rules, defs):
    out = 0
    while type(l) is tuple:
        r = rules[0]
        if l[0][1] == 0 and type(defs) is tuple:
            r = (simplified(defs, r[0], 0), r[1])
        out = (r, out)
        l = l[1]
        rules = rules[1]
    return onto(out, 0)


def holds(how, g, goal, here, entries):
    x = how[1]
    if how[0] == 'rule':
        r = rule_of(x, here, entries)
        return by_rule(r, g, goal) if type(r) is tuple else 0
    if how[0] == 'simp':
        d = rules_of(x[1][0], here, entries)
        r = rules_of(x[1][1], here, entries)
        if d == 1 or r == 1:
            return 0
        r = onto(onto(d, 0), prepared(x[1][1], r, d))
        return same(simplified(r, g, x[0]), simplified(r, goal, x[0]))
    return 0


# ---------- proofs
def rewriting(e, here, entries):
    g = e[1][0]
    l = e[1][1][1]
    n = 1
    if type(l) is not tuple:
        return 1
    while type(l) is tuple:
        h = l[0][1][1]
        if holds(l[0][1][0], g, h, here, entries) == 0:
            return n
        g = h
        n = n + 1
        l = l[1]
    return 0 if same(g, e[1][1][0]) else n


def theorem(e, here, entries):
    left = e[1][0]
    right = e[1][1][0]
    l = e[1][1][1]
    n = 1
    done = 0
    while type(l) is tuple:
        h = l[0][1][1]
        if h == 'left':
            h = left
        elif h == 'right':
            h = right
        g = left if l[0][0] == 'left' else right
        if done or holds(l[0][1][0], g, h, here, entries) == 0:
            return n
        if l[0][0] == 'left':
            left = h
        else:
            right = h
        done = same(left, right)
        n = n + 1
        l = l[1]
    return 0 if done else n


@backed(FILE, 'checking.checked', AS_IS)
def checked(file):
    entries = 0
    n = 1
    l = file
    while type(l) is tuple:
        entries = put(n, l[0], entries)
        n = n + 1
        l = l[1]
    out = 0
    n = 1
    while type(file) is tuple:
        if file[0][0] == 'rewrite':
            out = ((n, rewriting(file[0], n, entries)), out)
        elif file[0][0] == 'theorem':
            out = ((n, theorem(file[0], n, entries)), out)
        n = n + 1
        file = file[1]
    return onto(out, 0)
