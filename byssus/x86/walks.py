"""What `optimize` does next with choices and with memory, and what a value is made of: found by walking up through a diagram.

A diagram is two tables. A box has a number, and ((its name, what goes with it), (its inputs, how many outputs it has)); a wire has (the
box that makes it, which output that is). Names are those of the boxes without `x86_`. A constant is ('known', (its box, its value)), where
a value is (0, number) or (pointer, distance), or 0 for any other. A load or a store is ('load', how many bytes). Lists end in 0.

An answer says which rule comes next and where, and choices.py, memory.py and ranges.py write the rule. In Python the tables are the diagram
itself, asked one box at a time. When the languages are compared, Chyp gets what Python has looked at.

prelude/compiler/walks.chyp is made from the functions below the line, by case-studies/python-to-chyp/make.py. So they only use what the
translator from Python to Chyp knows. For tables see unread.py: what is not there is 0.
"""
from __future__ import annotations

import re
from typing import Any, Callable, Iterable

from ..backed import as_list, backed, chosen, items
from ..kernel.graph import Graph
from ..unread import get, put
from . import places, terms

FILE = '../prelude/compiler/walks.chyp'
AS_IS = (lambda v: v), (lambda v: v)
OTHERS = {'surely': ('places.surely', 3), 'above': ('places.up', 2), 'useless': ('places.hidden', 3), 'meet': ('terms.meet', 2), 'raised': ('terms.first', 1)}
TOLD = {'x86_when_less': 'whenless', 'x86_when_not_less': 'whennotless', 'x86_when_below': 'whenbelow', 'copy': 'copy', 'ite': 'ite'}


class Asked(dict[int, Any]):
    """A table that is filled when somebody looks."""

    def __init__(self, find: Callable[[int], Any]) -> None:
        self.find = find

    def __bool__(self) -> bool:
        return True

    def get(self, key: int, default: Any = None) -> Any:
        if key not in self:
            self[key] = self.find(key)
        return self[key]


def named(label: str, value: tuple[bool, Any]) -> tuple[str, Any]:
    known, c = value
    if known:
        return 'known', (label, (0, c) if isinstance(c, int) else (c.pointer, c.offset) if hasattr(c, 'pointer') else 0)
    if m := re.fullmatch('x86_(load|store)([0-9]+)', label):
        return m[1], int(m[2]) // 8
    short = label.removeprefix('x86_')
    return (TOLD.get(label) or (short if short != label and short.isalnum() else ' ' + label)), 0


def look(entry: Callable[..., Any], fn: Callable[..., Any], g: Graph, value: Callable[[str], tuple[bool, Any]], *args: Any) -> Any:
    """The answer of `fn`, and if the languages are compared, of `entry` with what `fn` has seen."""
    def box(e: int) -> Any:
        label = str(g.edge_data(e).value)
        return named(label, value(label)), (as_list(g.source(e)), len(g.target(e)))

    def maker(v: int) -> Any:
        e = next(iter(g.in_edges(v)), None)
        return 0 if e is None else (e, list(g.target(e)).index(v))
    boxes, makers = Asked(box), Asked(maker)
    found = fn(*args, (boxes, makers))
    return found if chosen('python') == 'python' else entry(*args, as_list(sorted(boxes.items())), as_list(sorted(makers.items())))


# ---------- what other files say
def groups(said: Any) -> tuple[tuple[tuple[int, ...], int], ...]:
    return tuple((tuple(items(p)), n) for p, n in items(said))


def surely(a: Any, b: Any, said: Any) -> int:
    return int(places.known_apart(a, b, groups(said)))


def above(a: Any, b: Any) -> int:
    return int(places.goes_up(a, b))


def useless(top: Any, below: Any, said: Any) -> int:
    return places.hidden(top, items(below), [(list(p), n) for p, n in groups(said)])


def step(found: Any) -> Any:
    return 0 if found is None else (found[0], (found[1], as_list(found[2])))


def meet(one: Any, two: Any) -> Any:
    return step(terms.meet(items(one), items(two)))


def raised(way: Any) -> Any:
    return step(terms.first_copy(items(way)))


# ------------------------------------------------------------ from here on also in Chyp
def table_of(l):
    t = 0
    while type(l) is tuple:
        t = put(l[0][0], l[0][1], t)
        l = l[1]
    return t


def turned_round(l, rest):
    while type(l) is tuple:
        rest = (l[0], rest)
        l = l[1]
    return rest


# d is (the boxes, what makes each wire)
def name(e, d):
    return get(e, d[0])[0]


def word(e, d):
    return get(e, d[0])[0][0]


def inputs(e, d):
    return get(e, d[0])[1][0]


def maker(v, d):
    return get(v, d[1])


# the copy boxes above a wire, from the top, and which way they go to it
def copies(v, d):
    up = 0
    m = maker(v, d)
    while type(m) is tuple:
        if word(m[0], d) != 'copy':
            return up
        up = (m, up)
        m = maker(inputs(m[0], d)[0], d)
    return up


# the wire before any copying
def source(v, d):
    up = copies(v, d)
    return inputs(up[0][0], d)[0] if type(up) is tuple else v


# a value before any copying, or a constant
def origin(v, d):
    v = source(v, d)
    m = maker(v, d)
    if type(m) is tuple:
        n = name(m[0], d)
        if n[0] == 'known':
            return ('known', n[1][0])
    return ('wire', v)


def together(a, b, d):
    return meet(copies(a, d), copies(b, d))


# what the box that makes this wire is, if it is a constant: (its box, its value), or 0
def known(v, d):
    m = maker(v, d)
    if type(m) is not tuple:
        return 0
    n = name(m[0], d)
    return n[1] if n[0] == 'known' else 0


# (a number, 0), or 0 if this wire is no number
def number(v, d):
    k = known(v, d)
    if type(k) is not tuple:
        return 0
    if type(k[1]) is not tuple:
        return 0
    return (k[1][1], 0) if k[1][0] == 0 else 0


# make this box once for each copy
def twice(top, e):
    return ('dup', (e, (top, (e, 0))))


# ------------------------------------------------------------ what a value is made of, for ranges.py
def is_number(n):
    k = n[1][1]
    if type(k) is not tuple:
        return 0
    if k[0] != 0:
        return 0
    if k[1] < 0 - (1 << 63):
        return 0
    return 1 if k[1] < (1 << 63) else 0


# boxes that say something, whatever their inputs are
def alone(w):
    if w == 'load' or w == 'zero8' or w == 'zero16' or w == 'zero32' or w == 'low8' or w == 'low16' or w == 'low32' or w == 'low64':
        return 1
    if w == 'add32' or w == 'sub32' or w == 'mul32' or w == 'not' or w == 'equal' or w == 'less' or w == 'below':
        return 1
    return 1 if w == 'equal32' or w == 'less32' or w == 'below32' else 0


# those that say something together with what is known about their inputs
def with_inputs(w):
    if w == 'add64' or w == 'sub64' or w == 'mul64' or w == 'min64' or w == 'max64' or w == 'whenless' or w == 'whennotless' or w == 'whenbelow':
        return 1
    if w == 'shr64' or w == 'sar64' or w == 'shl64' or w == 'div' or w == 'rem' or w == 'udiv64' or w == 'urem64' or w == 'and':
        return 1
    return 0


def zeros(l):
    out = 0
    while type(l) is tuple:
        out = (0, out)
        l = l[1]
    return out


# (0 or (the box, what its inputs are made of), how many more boxes may be looked at)
def made(v, left, d):
    m = maker(source(v, d), d)
    left = left - 1
    if type(m) is not tuple or left < 0:
        return (0, left)
    e = m[0]
    n = name(e, d)
    w = n[0]
    if w == 'known':
        return ((e, 0) if is_number(n) else 0, left)
    if w == 'low64':
        x = made(inputs(e, d)[0], left, d)
        left = x[1]
        if type(x[0]) is tuple:
            return ((e, (x[0], 0)), left)
    if alone(w):
        return ((e, zeros(inputs(e, d))), left)
    if w == 'choose':
        x = made_all(inputs(e, d)[1], left, d)
        return ((e, (0, x[0])), x[1])
    if with_inputs(w):
        x = made_all(inputs(e, d), left, d)
        return ((e, x[0]), x[1])
    return (0, left)


def made_all(l, left, d):
    out = 0
    while type(l) is tuple:
        x = made(l[0], left, d)
        out = (x[0], out)
        left = x[1]
        l = l[1]
    return (turned_round(out, 0), left)


def value_of(v, most, d):
    x = made(v, most, d)
    return 0 if x[1] < 0 else x[0]


# the values that box e works on, if they are copied on the way: which box to make once more, or 0
def shared(e, l, d):
    ins = inputs(e, d)
    while type(l) is tuple:
        if type(l[0]) is tuple:
            up = copies(ins[0], d)
            if type(up) is tuple:
                return twice(up[0][0], l[0][0])
            x = shared(l[0][0], l[0][1], d)
            if type(x) is tuple:
                return x
        ins = ins[1]
        l = l[1]
    return 0


# ------------------------------------------------------------ choices
def is_test(w):
    if w == 'equal' or w == 'less' or w == 'below' or w == 'equal32' or w == 'less32' or w == 'below32' or w == 'and' or w == 'not':
        return 1
    return 0


def is_cut(w):
    return 1 if w == 'zero8' or w == 'zero16' or w == 'zero32' or w == 'low8' or w == 'low16' or w == 'low32' else 0


# the box that makes a value, before any copying: (box, which output), or 0
def before(v, d):
    return maker(source(v, d), d)


def alike(m, n, d):
    if type(m) is not tuple or type(n) is not tuple:
        return 0
    return 1 if name(m[0], d) == name(n[0], d) else 0


# (what is compared, one by one: (wire of e, (wire of f, (origin, whether it is a cut of that)))), or 0 if they are not the same, or
# ('cuts', the two boxes whose inputs to compare)
def compared(l, k, d):
    out = 0
    while type(l) is tuple:
        if type(k) is not tuple:
            return ('same', turned_round(out, 0))
        a = l[0]
        b = k[0]
        o = origin(a, d)
        cut = 0
        if o != origin(b, d):
            m = before(a, d)
            n = before(b, d)
            if alike(m, n, d) == 0:
                return 0
            if is_cut(word(m[0], d)):
                return ('cuts', (m[0], n[0]))
            if word(m[0], d) != 'low64':
                return 0
            cut = 1
            a = inputs(m[0], d)[0]
            b = inputs(n[0], d)[0]
            o = origin(a, d)
            if o[0] == 'known' or o != origin(b, d):
                return 0
        out = ((a, (b, (o, cut))), out)
        l = l[1]
        k = k[1]
    return ('same', turned_round(out, 0))


# the next step to do two tests of the same values in one box
def once(e, f, d):
    x = compared(inputs(e, d), inputs(f, d), d)
    if type(x) is not tuple:
        return 0
    if x[0] == 'cuts':
        return once(x[1][0], x[1][1], d)
    l = x[1]
    out = 0
    while type(l) is tuple:
        if l[0][1][1][0][0] == 'wire':
            t = together(l[0][0], l[0][1][0], d)
            if type(t) is tuple:
                return ('step', t)
        out = (l[0][1][1], out)
        l = l[1]
    return ('once', (e, (f, turned_round(out, 0))))


# a value and itself, where ranges.py made it twice
def itself(e, d):
    m = maker(inputs(e, d)[0], d)
    n = maker(inputs(e, d)[1][0], d)
    if alike(m, n, d) == 0:
        return 0
    if m[0] == n[0] or type(inputs(m[0], d)) is not tuple:
        return 0
    w = word(m[0], d)
    if w == 'copy' or w == 'low64':
        return 0
    return once(m[0], n[0], d)


# whether a test compares the two that are chosen from
def both_ways(e, f, d):
    l = inputs(e, d)[1]
    if type(l) is not tuple:
        return 0
    a = origin(l[0], d)
    b = origin(l[1][0], d)
    l = inputs(f, d)
    x = origin(l[0], d)
    y = origin(l[1][0], d)
    if a == x and b == y:
        return 1
    return 1 if a == y and b == x else 0


# 5 < x is not x < 6, and `cmpq` wants the number last. `less` stays if it makes a smaller or a larger one of two
def last_number(e, d):
    m = maker(inputs(e, d)[0], d)
    if type(m) is not tuple:
        return 0
    f = m[0]
    w = word(f, d)
    if w != 'less' and w != 'below':
        return 0
    c = number(inputs(f, d)[0], d)
    if type(c) is not tuple:
        return 0
    if type(number(inputs(f, d)[1][0], d)) is tuple:
        return 0
    if c[0] < (0 if w == 'below' else 0 - (1 << 63)):
        return 0
    if c[0] < (1 << 63) - 1:
        if w == 'less':
            if both_ways(e, f, d):
                return 0
        return ('turn', (f, c[0]))
    return 0


# test ? a : a
def same(e, d):
    a = inputs(e, d)[1][0]
    b = inputs(e, d)[1][1][0]
    o = origin(a, d)
    if o != origin(b, d):
        return 0
    if o[0] == 'known':
        return ('number', o[1])
    t = together(a, b, d)
    if type(t) is tuple:
        return ('step', t)
    return ('same', (e, (maker(a, d)[0], 0)))


# test ? (test ? a : b) : c, with v the choice inside
def nested(e, v, which, d):
    m = before(v, d)
    if type(m) is not tuple:
        return 0
    f = m[0]
    if word(f, d) != 'choose':
        return 0
    p = inputs(e, d)[0]
    q = inputs(f, d)[0]
    if origin(p, d) == origin(q, d):
        up = copies(v, d)
        if type(up) is tuple:
            return twice(up[0][0], f)
        t = together(p, q, d)
        return ('step', t) if type(t) is tuple else (which, (e, (f, 0)))
    m = before(p, d)
    n = before(q, d)
    if alike(m, n, d) == 0:
        return 0
    return once(m[0], n[0], d) if is_test(word(m[0], d)) else 0


# x < y ? x : y, and the like
def smaller(e, d):
    p = inputs(e, d)[0]
    a = inputs(e, d)[1][0]
    b = inputs(e, d)[1][1][0]
    m = before(p, d)
    if type(m) is not tuple:
        return 0
    f = m[0]
    w = word(f, d)
    if w != 'less' and w != 'below' and w != 'equal':
        return 0
    x = inputs(f, d)[0]
    y = inputs(f, d)[1][0]
    ox = origin(x, d)
    oy = origin(y, d)
    oa = origin(a, d)
    ob = origin(b, d)
    turned = 0
    if ox != oa or oy != ob:
        turned = 1
        if ox != ob or oy != oa:
            return 0
    up = copies(p, d)
    if type(up) is tuple:
        return twice(up[0][0], f)
    if ox[0] == 'wire':
        t = together(x, a if ox == oa else b, d)
        if type(t) is tuple:
            return ('step', t)
    if oy[0] == 'wire':
        t = together(y, a if oy == oa else b, d)
        if type(t) is tuple:
            return ('step', t)
    return ('pick', (f, (e, (turned, (ox, (oy, 0))))))


def about(e, widening, d):
    w = word(e, d)
    if w == 'choose' or w == 'ite' or w == 'not':
        if w != 'not' or widening:
            x = last_number(e, d)
            if type(x) is tuple:
                return x
    if w == 'and' or w == 'or':
        return itself(e, d)
    if w != 'choose':
        return 0
    x = same(e, d)
    if type(x) is tuple:
        return x
    x = nested(e, inputs(e, d)[1][0], 'then', d)
    if type(x) is tuple:
        return x
    x = nested(e, inputs(e, d)[1][1][0], 'else', d)
    if type(x) is tuple:
        return x
    return smaller(e, d)


def next_choice(l, widening, d):
    while type(l) is tuple:
        x = about(l[0], widening, d)
        if type(x) is tuple:
            return x
        l = l[1]
    return 0


# ------------------------------------------------------------ memory. `said` is what the caller says about pointers, as in places.py
# a store at a known address: (where, how many bytes), or 0
def store_at(e, d):
    n = name(e, d)
    if n[0] != 'store':
        return 0
    k = known(inputs(e, d)[1][0], d)
    if type(k) is not tuple:
        return 0
    return (k[1], n[1]) if type(k[1]) is tuple else 0


def store_below(v, d):
    m = maker(v, d)
    return store_at(m[0], d) if type(m) is tuple else 0


# two stores that belong the other way round
def unsorted(l, said, d):
    while type(l) is tuple:
        top = store_at(l[0], d)
        if type(top) is tuple:
            v = inputs(l[0], d)[1][1][0]
            low = store_below(v, d)
            if type(low) is tuple:
                if above(top, low):
                    if surely(top, low, said):
                        return (l[0], maker(v, d)[0])
        l = l[1]
    return 0


# (a store, (how many stores are between it and one that it makes useless, the boxes that are left)), or 0
def next_useless(l, said, d):
    while type(l) is tuple:
        e = l[0]
        l = l[1]
        top = store_at(e, d)
        if type(top) is tuple:
            v = inputs(e, d)[1][1][0]
            out = 0
            low = store_below(v, d)
            while type(low) is tuple:
                out = (low, out)
                v = inputs(maker(v, d)[0], d)[1][1][0]
                low = store_below(v, d)
            k = useless(top, turned_round(out, 0), said)
            if 0 - 1 < k:
                return (e, (k, l))
    return 0


# (how far an address lies after a pointer that leads away from the stack, 0), or 0
def away(m, d):
    if type(m) is not tuple:
        return 0
    w = word(m[0], d)
    if w == 'apart':
        return (0, 0)
    if w != 'add64':
        return 0
    l = inputs(m[0], d)
    n = maker(l[0], d)
    if type(n) is not tuple:
        return 0
    if word(n[0], d) != 'apart':
        return 0
    return number(l[1][0], d)


# whether what is read there does not depend on a store of n bytes to address k in the stack
def past_stack(far, k, n):
    if type(k) is not tuple:
        return 0
    if type(k[1]) is not tuple:
        return 0
    if k[1][0] != 0 or k[1][1] < 0 - (1 << 62) or 0 - n < k[1][1]:
        return 0
    if far < 0:
        return 0
    return 1 if far < (1 << 62) else 0


# whether a load of n bytes at k is at that store (2), or does not see it (1). 0 if neither is known
def sees(k, n, low, at, said):
    if k[0] == at:
        if n == low[1]:
            return 2
    if type(k[1]) is not tuple:
        return 0
    return surely((k[1], n), low, said)


# a load that looks at a store: ('past', (load, (store, (how far, copied)))), or 'here' or 'there' with (load, (store, copied)), or 'turn'
# with a copy box, or 0. `copied` is 0 if the memory is not copied, 1 if the load reads the first copy, and 2 for the second
def looks(e, said, d):
    n = name(e, d)
    if n[0] != 'load':
        return 0
    v = inputs(e, d)[0]
    at = maker(v, d)
    m = maker(inputs(e, d)[1][0], d)
    if type(at) is not tuple or type(m) is not tuple:
        return 0
    split = m
    copied = 0
    if word(m[0], d) == 'copy':
        copied = 1 + m[1]
        m = maker(inputs(m[0], d)[0], d)
        if type(m) is not tuple:
            return 0
    f = m[0]
    if word(f, d) != 'store':
        return 0
    k = known(inputs(f, d)[1][0], d)
    far = away(at, d)
    if type(far) is tuple:
        return ('past', (e, (f, (far[0], copied)))) if past_stack(far[0], k, name(f, d)[1]) else 0
    here = known(v, d)
    low = store_at(f, d)
    if type(here) is not tuple or type(low) is not tuple:
        return 0
    x = sees(here, n[1], low, k[0], said)
    if x == 0:
        return 0
    if copied == 2:
        return ('turn', split[0])
    return ('here' if x == 2 else 'there', (e, (f, copied)))


# (an answer of `looks`, (the boxes that are left, a copy box to turn if nothing else is found))
def next_look(l, turn, said, d):
    while type(l) is tuple:
        x = looks(l[0], said, d)
        l = l[1]
        if type(x) is tuple:
            if x[0] != 'turn':
                return (x, (l, turn))
            turn = (x[1], 0)
    return (0, (0, turn))


# a load that could look past a store, but reads the last of several copies of that memory: (the step that turns the copies or 0, what
# `looks` says of it if the copies were not there: ('past', ...) or 0)
def lifted(e, said, d):
    n = name(e, d)
    if n[0] != 'load':
        return 0
    v = inputs(e, d)[1][0]
    way = copies(v, d)
    if type(way) is not tuple:
        return 0
    if type(way[1]) is not tuple:
        return 0
    at = maker(inputs(e, d)[0], d)
    m = before(v, d)
    if type(at) is not tuple or type(m) is not tuple:
        return 0
    f = m[0]
    low = store_at(f, d)
    if type(low) is not tuple:
        return 0
    k = known(inputs(f, d)[1][0], d)
    far = away(at, d)
    if type(far) is tuple:
        return (raised(way), ('past', (e, (f, (far[0], 0))))) if past_stack(far[0], k, low[1]) else 0
    here = known(inputs(e, d)[0], d)
    if type(here) is not tuple:
        return 0
    return (raised(way), 0) if sees(here, n[1], low, k[0], said) else 0


def next_lifted(l, said, d):
    while type(l) is tuple:
        x = lifted(l[0], said, d)
        if type(x) is tuple:
            return x
        l = l[1]
    return 0


# the next step to make this the first copy of a value: ('step', a rule and its boxes), or ('turn', a copy box), or 0 if it is
def to_first(up):
    if type(up[1]) is tuple:
        t = raised(up)
        return ('step', t) if type(t) is tuple else 0
    return ('turn', up[0][0]) if up[0][1] else 0


# a store that writes what was loaded from the same place, where nothing wrote to that place in between: a step, a copy box to turn, or ('swap', two stores) to
# bring it down to the memory that was read, or ('back', (whether the value is copied, (whether nobody needs that memory after it, the boxes)))
def written_back(e, said, d):
    top = store_at(e, d)
    if type(top) is not tuple:
        return 0
    l = inputs(e, d)
    f = before(l[0], d)
    if type(f) is not tuple:
        return 0
    f = f[0]
    if name(f, d) != ('load', 8):
        return 0
    here = known(inputs(f, d)[0], d)
    if type(here) is not tuple:
        return 0
    if here[0] != known(l[1][0], d)[0]:
        return 0
    v = l[1][1][0]
    edges = (e, 0)
    low = store_below(v, d)
    while type(low) is tuple:
        if surely(top, low, said) == 0:
            low = 0
        else:
            edges = (maker(v, d)[0], edges)
            v = inputs(edges[0], d)[1][1][0]
            low = store_below(v, d)
    others = turned_round(edges, 0)[1]
    m = maker(v, d)
    clean = 0
    if type(m) is tuple:
        if word(m[0], d) == 'memory':
            clean = 1
            v = inputs(m[0], d)[0]
            edges = (m[0], edges)
    read = inputs(f, d)[1][0]
    one = copies(read, d)
    two = copies(v, d)
    if type(one) is not tuple or type(two) is not tuple:
        return 0
    if one[0][0] != two[0][0]:
        return 0
    t = meet(one, two)
    if type(t) is tuple:
        return ('step', t)
    up = copies(l[0], d)
    if type(up) is tuple:
        t = to_first(up)
        if type(t) is tuple:
            return t
    if type(others) is tuple:
        return ('swap', (e, others[0]))
    return ('back', (1 if type(up) is tuple else 0, (clean, (f, turned_round(edges, 0)))))


def next_back(l, said, d):
    while type(l) is tuple:
        x = written_back(l[0], said, d)
        if type(x) is tuple:
            return x
        l = l[1]
    return 0


# ------------------------------------------------------------ what is asked, with the tables as lists
@backed(FILE, 'walks.expr', AS_IS)
def expr(v, most, boxes, makers):
    return value_of(v, most, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.again', AS_IS)
def again(e, l, boxes, makers):
    return shared(e, l, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.choice', AS_IS)
def choice(l, widening, boxes, makers):
    return next_choice(l, widening, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.order', AS_IS)
def order(l, said, boxes, makers):
    return unsorted(l, said, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.hides', AS_IS)
def hides(l, said, boxes, makers):
    return next_useless(l, said, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.load', AS_IS)
def load(l, turn, said, boxes, makers):
    return next_look(l, turn, said, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.lift', AS_IS)
def lift(l, said, boxes, makers):
    return next_lifted(l, said, (table_of(boxes), table_of(makers)))


@backed(FILE, 'walks.back', AS_IS)
def back(l, said, boxes, makers):
    return next_back(l, said, (table_of(boxes), table_of(makers)))
