"""What has to come before each box of a piece of code, so that whatever looks at the memory or the output comes before the box that changes it.
select.py asks, and puts the boxes in that order.

Wires are numbers from 1 on. A box is (kind, (the wires it takes, (those it gives, rest))). The kinds are
  'n'      a constant                            'sum'    + or -
  'store'  a write, its memory comes last        'dev'    a device: the last wire that it gives is the world
  'own'    code of someone else, that gives a number and the memory
  'read', 'write'  these system calls            'heap'   the memory at the start
  'call'   a function, 'checked' one that says if it stopped. Their rest is a list: 1 for each wire that is a world, 0 for a number
and 'x' for all others. Lists end in 0. Each box comes after those that make what it takes.

prelude/compiler/lineup.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows. For tables see unread.py: what is not there is 0, and an older form of a table is never used again.
"""
from __future__ import annotations

from ..backed import backed
from ..unread import get, put

FILE = '../prelude/compiler/lineup.chyp'
AS_IS = (lambda v: v), (lambda v: v)
TWICE = 'twice'


# ------------------------------------------------------------ from here on also in Chyp
def has(x, l):
    while type(l) is tuple:
        if l[0] == x:
            return 1
        l = l[1]
    return 0


def onto(l, rest):
    while type(l) is tuple:
        rest = (l[0], rest)
        l = l[1]
    return rest


def marked(l, x, t):
    while type(l) is tuple:
        t = put(l[0], x, t)
        l = l[1]
    return t


def last(l):
    while type(l[1]) is tuple:
        l = l[1]
    return l[0]


# ---------- which wires are the memory or the output?
def as_said(outs, said, t):
    while type(outs) is tuple and type(said) is tuple:
        t = put(outs[0], said[0], t)
        outs = outs[1]
        said = said[1]
    return t


def gives_world(kind, p, t):
    outs = p[1][0]
    if kind == 'dev':
        return put(last(outs), 1, t)
    if kind == 'own' or kind == 'write':
        return put(outs[1][0], 1, t)
    if kind == 'read':
        return put(outs[1][1][0], 1, put(outs[1][0], 1, t))
    if kind == 'store':
        return put(outs[0], 1, t)
    return as_said(outs, p[1][1], t)


# whether this box may change the world
def touches(kind, p):
    if kind == 'call':
        return has(1, p[1][1])
    if kind == 'store' or kind == 'dev' or kind == 'own':
        return 1
    return 1 if kind == 'read' or kind == 'write' or kind == 'checked' else 0


# which world box n changes, in a table: world -> box. 0 if there is one that is used already
def taken(n, kind, p, world, ends, changed):
    l = p[0]
    looks = l[1][1][1][0] if kind == 'write' else 0             # it only reads the memory
    end = last(l) if kind == 'store' else 0
    while type(l) is tuple:
        w = l[0]
        if w != looks:
            if get(w, world) or w == end:
                if get(w, changed) or has(w, ends):
                    return 0
                changed = put(w, n, changed)
        l = l[1]
    return (changed, 0)


def heaps(boxes, t):
    while type(boxes) is tuple:
        if boxes[0][0] == 'heap':
            t = marked(boxes[0][1][1][0], 1, t)
        boxes = boxes[1]
    return t


# (which wires are a world, which box changes each one), or 0
def worlds(boxes, ends, world):
    changed = 0
    n = 1
    while type(boxes) is tuple:
        kind = boxes[0][0]
        p = boxes[0][1]
        if touches(kind, p):
            c = taken(n, kind, p, world, ends, changed)
            if type(c) is not tuple:
                return 0
            changed = c[0]
            world = gives_world(kind, p, world)
        n = n + 1
        boxes = boxes[1]
    return (world, changed)


# ---------- wire -> (the kind of the box that gives it, (its number, what it takes))
def makers(boxes):
    t = 0
    n = 1
    while type(boxes) is tuple:
        t = marked(boxes[0][1][1][0], (boxes[0][0], (n, boxes[0][1][0])), t)
        n = n + 1
        boxes = boxes[1]
    return t


# wire -> the boxes that take it, the last one first
def takers(boxes):
    t = 0
    n = 1
    while type(boxes) is tuple:
        l = 0 if boxes[0][0] == 'n' else boxes[0][1][0]
        while type(l) is tuple:
            t = put(l[0], (n, get(l[0], t)), t)
            l = l[1]
        n = n + 1
        boxes = boxes[1]
    return t


# worlds first, so that few numbers have to be kept meanwhile, and then the results of calls
def rank(w, world, made):
    m = get(w, made)
    called = 0
    if type(m) is tuple:
        called = 1 if m[0] == 'call' or m[0] == 'checked' else 0
    return (0 if get(w, world) else 2) + 1 - called


# whether this is only a number that came in, plus or minus a constant. As the last step it can take the place of the old one
def counts(w, made):
    m = get(w, made)
    if type(m) is not tuple:
        return 0
    if m[0] != 'sum':
        return 0
    l = m[1][1]
    while type(l) is tuple:
        m = get(l[0], made)
        if type(m) is tuple:
            if m[0] != 'n':
                return 0
        l = l[1]
    return 1


def rank_at_end(w, world, made):
    return (0 if get(w, world) else 2) + counts(w, made)


# the wires in the order of these ranks, the last one first
def ranked(l, ranks):
    out = 0
    k = 0
    while k < 4:
        a = l
        b = ranks
        while type(a) is tuple:
            if b[0] == k:
                out = (a[0], out)
            a = a[1]
            b = b[1]
        k = k + 1
    return out


def others(l, n, out):
    while type(l) is tuple:
        if l[0] != n:
            out = (l[0], out)
        l = l[1]
    return out


# the boxes before box n
def before(n, takes, world, changed, made, users):
    ranks = 0
    l = onto(takes, 0)
    while type(l) is tuple:
        ranks = (rank(l[0], world, made), ranks)
        l = l[1]
    l = onto(ranked(takes, ranks), 0)
    out = 0
    while type(l) is tuple:
        if type(get(l[0], made)) is tuple:
            out = (get(l[0], made)[1][0], out)
        if get(l[0], changed) == n:
            out = onto(others(get(l[0], users), n, 0), out)
        l = l[1]
    return onto(out, 0)


def all_before(boxes, world, changed, made, users):
    out = 0
    n = 1
    while type(boxes) is tuple:
        out = ((n, before(n, boxes[0][1][0], world, changed, made, users)), out)
        n = n + 1
        boxes = boxes[1]
    return onto(out, 0)


# a call that nobody uses is only there if it may never end, so it comes before anything can be seen
def unused(boxes, ends, users, out):
    n = 1
    while type(boxes) is tuple:
        if boxes[0][0] == 'call':
            l = boxes[0][1][1][0]
            free = 1
            while type(l) is tuple:
                if has(l[0], ends) or type(get(l[0], users)) is tuple:
                    free = 0
                l = l[1]
            if free:
                out = (n, out)
        n = n + 1
        boxes = boxes[1]
    return out


# (where to start, (what comes before each box, the wires that are a world)). `given` are the wires that come in, with 1 for a world, `ends`
# the wires that go out, and `more` what else has to be there in the end. 'twice' if a world is used twice
@backed(FILE, 'lineup.lineup', AS_IS)
def lineup(boxes, given, ends, more):
    world = 0
    wires = 0
    l = given
    while type(l) is tuple:
        world = put(l[0][0], l[0][1], world)
        l = l[1]
    c = worlds(boxes, ends, heaps(boxes, world))
    if type(c) is not tuple:
        return 'twice'
    world = c[0]
    made = makers(boxes)
    users = takers(boxes)
    ranks = 0
    l = onto(ends, 0)
    while type(l) is tuple:
        ranks = (rank_at_end(l[0], world, made), ranks)
        l = l[1]
    l = onto(ranked(ends, ranks), more)
    start = unused(boxes, l, users, 0)
    while type(l) is tuple:
        if type(get(l[0], made)) is tuple:
            start = (get(l[0], made)[1][0], start)
        l = l[1]
    needs = all_before(boxes, world, c[1], made, users)
    l = given
    while type(l) is tuple:
        if get(l[0][0], world):
            wires = (l[0][0], wires)
        l = l[1]
    while type(boxes) is tuple:
        l = boxes[0][1][1][0]
        while type(l) is tuple:
            if get(l[0], world):
                wires = (l[0], wires)
            l = l[1]
        boxes = boxes[1]
    return (onto(start, 0), (needs, wires))
