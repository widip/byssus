"""What the definitions of a specialized program are, from what the supercompiler made. export.py asks.

written.py makes the definitions, and may have to erase the result of a call: such a call stays, unless it is known to end. unread.py leaves
out what nobody reads. Whether something ends is found by follow.py, on the programs of the definitions, which coding.py makes. A call that is
known to end may be the only one that needs something else, so this goes round until nothing is new.

A program and its definitions are as in written.py. Names are numbers here: 1 for the definition itself, and 2, 5, 8... for those that are
called, 3, 6, 9... for one side of a choice, and 4, 7, 10... for the other.

prelude/compiler/finish.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows. For tables see unread.py.
"""
from __future__ import annotations

import sys
from typing import Any

from . import follow, loader, unread, written
from .backed import as_list, backed, items
from .coding import code
from .unread import get, put

FILE = 'prelude/compiler/finish.chyp'
AS_IS = (lambda v: v), (lambda v: v)
OTHERS = {'made': ('written.definitions', 2), 'copies': ('written.with_copies', 4), 'needed': ('written.needed', 2), 'onto': ('written.onto', 2),
          'marked': ('written.marked', 1), 'length': ('written.length', 1), 'without': ('unread.without', 2), 'code': ('coding.code', 3),
          'circles': ('rings.all', 1), 'smaller': ('follow.rings', 2), 'erasable': ('follow.erasable', 3), 'look': ('follow.look', 6)}
made, copies, needed, onto, marked, length, without = (written.definitions, written.with_copies, written.needed, written.onto, written.marked,
                                                       written.length, unread.without)
DEEP = 0, ((9, 0), 0)


def circles(calls: Any) -> Any:
    return as_list(loader.rings([(n, items(names)) for n, names in items(calls)]))


def deeply(ask: Any, otherwise: Any, *args: Any) -> Any:
    """The answer, or `otherwise` if something is too deep to follow."""
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 15000))
    try:
        return ask(*args)
    except RecursionError:
        return otherwise
    finally:
        sys.setrecursionlimit(limit)


def smaller(codes: Any, rings: Any) -> Any:
    return deeply(follow.rings, as_list(0 for _ in items(rings)), codes, rings)


def erasable(defs: Any, bad: Any, shapes: Any) -> Any:
    return deeply(follow.erasable, as_list((n, ((0, (9, 0)), 0)) for n, _ in items(defs)), defs, bad, shapes)


# ------------------------------------------------------------ from here on also in Chyp
# ---------- a definition as a program
def number(label):
    if label[0] == 'called':
        return 3 * label[1][1] + 2
    if label[0] == 'then':
        return 3 * label[1]
    if label[0] == 'else':
        return 3 * label[1] + 1
    return 1


# a constant as it is: a number, a word or a program (a pair is drawn from its halves). The name of a definition that is not here has no number, so nothing is known about it
def plain(v):
    if type(v) is tuple:
        if v[0] == 'quote':
            return (v[1][0], ('name', 0))
        return v[1]
    return v


def meaning(label):
    if type(label) is not tuple:
        return (label, 0) if label == 'copy' or label == 'del' else ('prim', label)
    if label[0] == 'value':
        return ('const', plain(label[1]))
    if label[0] == 'quoted':
        c = ('call', ('name', number(label[1])))
        return ('quoted', (c, c))
    return ('call', ('call', ('name', number(label))))


def coded(boxes):
    out = 0
    while type(boxes) is tuple:
        b = boxes[0]
        out = ((meaning(b[0]), (b[1][0], (b[1][1], 0))), out)
        boxes = boxes[1]
    return onto(out, 0)


# what the definition gives in this wire
def program_of(d, wire):
    c = copies(d[1][0], d[1][1][0], wire, 0)
    return code(coded(c[1][1]), c[0], (c[1][0], 0))


# ---------- the boxes whose results are erased, and that may do something else than give a result
def matters(label):
    if type(label) is tuple:
        return 0 if label[0] == 'value' or label[0] == 'quoted' else 1
    return 1 if label == 'run' or label == 'stop' else 0


def thrown(d):
    used = needed(d[1][1][0], marked((d[1][1][1][0], 0)))[1]
    l = d[1][1][0]
    out = 0
    while type(l) is tuple:
        if matters(l[0][0]):
            if get(l[0][1][1][0], used) == 0:
                out = (l[0][1][1][0], out)
        l = l[1]
    return out


def all_of(d, wires):
    c = 0
    while type(wires) is tuple:
        p = program_of(d, wires[0])
        c = ('fork', (p, c)) if type(c) is tuple else p
        wires = wires[1]
    return c


# (its number, (its program, one that also gives what it erases, or 0)) for each
def programs(defs):
    out = 0
    while type(defs) is tuple:
        d = defs[0]
        c = program_of(d, d[1][1][1][0])
        h = all_of(d, thrown(d))
        out = ((number(d[0]), (c, ('fork', (c, h)) if type(h) is tuple else 0)), out)
        defs = defs[1]
    return onto(out, 0)


# ---------- which ones end
def has(x, l):
    while type(l) is tuple:
        if l[0] == x:
            return 1
        l = l[1]
    return 0


# all that a definition runs. It may erase a call to itself
def whole_code(d):
    return d[1][1] if type(d[1][1]) is tuple else d[1][0]


# the definitions that a program calls or names
def names(c, out):
    while type(c) is tuple:
        if c[0] == 'name':
            if type(c[1]) is not tuple:
                if c[1] == 0 or has(c[1], out):
                    return out
                return (c[1], out)
        out = names(c[0], out)
        c = c[1]
    return out


def calls_of(defs):
    out = 0
    while type(defs) is tuple:
        out = ((defs[0][0], names(whole_code(defs[0]), 0)), out)
        defs = defs[1]
    return onto(out, 0)


def codes_of(defs):
    out = 0
    while type(defs) is tuple:
        out = ((defs[0][0], whole_code(defs[0])), out)
        defs = defs[1]
    return onto(out, 0)


# the circles, each a list of numbers: `found` says for each definition in which one it is
def grouped(calls, found):
    t = 0
    order = 0
    while type(calls) is tuple:
        if found[0][1]:
            r = found[0][0]
            if get(r, t) == 0:
                order = (r, order)
            t = put(r, (calls[0][0], get(r, t)), t)
        calls = calls[1]
        found = found[1]
    out = 0
    while type(order) is tuple:
        out = (get(order[0], t), out)
        order = order[1]
    return out


# (n, why) for each in a circle that may go round for ever
def endless(groups, ends):
    out = 0
    while type(groups) is tuple:
        l = groups[0]
        while type(l) is tuple:
            if ends[0] == 0:
                out = ((l[0], (0, (1, 0))), out)
            l = l[1]
        groups = groups[1]
        ends = ends[1]
    return out


# the numbers of those that end whatever they get
def that_end(defs):
    calls = calls_of(defs)
    groups = grouped(calls, circles(calls))
    bad = endless(groups, smaller(codes_of(defs), groups)) if type(groups) is tuple else 0
    l = erasable(defs, bad, (0, 0))
    out = 0
    while type(l) is tuple:
        if l[0][1][0] == 0 and l[0][1][1] == 0:
            out = (l[0][0], out)
        l = l[1]
    return out


# the functions of the program whose definitions are among these
def functions_that_end(defs):
    good = marked(that_end(programs(defs)))
    out = 0
    while type(defs) is tuple:
        from_ = defs[0][1][1][1][1][1]
        if type(from_) is tuple:
            if from_[0] == 'call' and get(number(defs[0][0]), good):
                out = (from_[1][0], out)
        defs = defs[1]
    return out


# ---------- all together
def anything_new(l, old):
    while type(l) is tuple:
        if has(l[0], old) == 0:
            return 1
        l = l[1]
    return 0


# (why it can't be written or 0, the definitions)
def finished(program, drop, ends):
    r = made(without(program, ends) if drop else program, 0)
    if r[0][1]:
        return (r[0][1], 0)
    if r[0][0] == 0:
        return (0, r[1])
    found = functions_that_end(r[1])
    if drop:
        if anything_new(found, ends):              # what only these calls needed may be unread now
            return finished(program, drop, onto(found, ends))
    r = made(without(program, ends) if drop else program, found)
    return (r[0][1], r[1])


def boxes_of(defs):
    n = 0
    while type(defs) is tuple:
        d = defs[0][1]
        n = n + length(copies(d[0], d[1][0], d[1][1][0], d[1][1][1][0])[1][1])
        defs = defs[1]
    return n


# with `drop`, what nobody reads is left out, if that makes the program smaller
@backed(FILE, 'finish.definitions', AS_IS)
def definitions(program, drop):
    whole = finished(program, 0, 0)
    if drop == 0 or whole[0]:
        return whole
    small = finished(program, 1, 0)
    if small[0]:
        return small
    return small if boxes_of(small[1]) < boxes_of(whole[1]) else whole
