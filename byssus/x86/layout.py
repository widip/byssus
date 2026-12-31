"""In which order the pieces of a function are written, how one gets to the next, and in which registers each one wants its inputs.
write.py asks after each piece, and writes the text.

The pieces are numbered from 1. A register is a number, as in placing.py, and what a piece hands on is ('r', register) or ('n', constant). A list
of moves has (register, what goes there). A place to jump to is ('at', piece), or ('go', piece): the moves on the second way out of that piece,
which are written later. Lists end in 0. The rest is said at `after`.

prelude/compiler/layout.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows.
"""
from __future__ import annotations

from ..backed import backed

FILE = '../prelude/compiler/layout.chyp'
AS_IS = (lambda v: v), (lambda v: v)
MANY = 'many'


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


# what a list of pairs says about k, as (that, 0), or 0
def said(k, l):
    while type(l) is tuple:
        if l[0][0] == k:
            return (l[0][1], 0)
        l = l[1]
    return 0


def registers(l):
    out = 0
    while type(l) is tuple:
        if l[0][0] == 'r':
            out = (l[0][1], out)
        l = l[1]
    return out


def free(r, busy):
    while r < 16:
        if has(r, busy) == 0:
            return r
        r = r + 1
    return 0


# A register for each of these: the one where it is, but a new one for a constant, and for a value that is there twice. 0 is for none left
def homes(l):
    busy = registers(l)
    out = 0
    while type(l) is tuple:
        r = l[0][1] if l[0][0] == 'r' else 0
        if r == 0 or has(r, out):
            r = free(1, busy)
            busy = (r, busy)
        out = (r, out)
        l = l[1]
    return onto(out, 0)


# what is not in its register yet
def moves(regs, l):
    out = 0
    while type(regs) is tuple and type(l) is tuple:
        if l[0] != ('r', regs[0]):
            out = ((regs[0], l[0]), out)
        regs = regs[1]
        l = l[1]
    return onto(out, 0)


# ---------- s is (what to write so far, the last one first; (where the inputs of the pieces are, (what waits, (which are written, tests))))
def tell(word, x, s):
    return (((word, x), s[0]), s[1])


# The first way to a piece decides where it wants its inputs
def known(k, given, s):
    if type(said(k, s[1][0])) is tuple:
        return s
    return ((('name', k), s[0]), (((k, homes(given)), s[1][0]), s[1][1]))


def later(what, s):
    w = s[1][1]
    return (s[0], (s[1][0], (onto(onto(w[0], 0), (what, 0)), w[1])))


def tested(k, way, s):
    w = s[1][1]
    return (s[0], (s[1][0], (w[0], (w[1][0], ((k, way), w[1][1])))))


def moving(l, s):
    return tell('all', l, s) if type(l) is tuple else s


# go to a piece: (whether it is written next, s)
def enter(k, s):
    w = s[1][1][1]
    if has(k, w[0]) == 0:
        return (1, s)
    way = said(k, w[1])
    if type(way) is tuple:
        return (0, tell('again', (k, way[0]), s))
    return (0, tell('jump', ('at', k), s))


# piece k is next
def begins(k, s):
    w = s[1][1]
    return (onto(s[0], 0), ((s[1][0], (w[0], ((k, w[1][0]), w[1][1]))), (k, said(k, s[1][0])[0])))


# what waits, until there is a piece to write
def waits(s):
    while type(s[1][1][0]) is tuple:
        w = s[1][1]
        what = w[0][0]
        s = (s[0], (s[1][0], (w[0][1], w[1])))
        if type(what) is tuple:
            c = enter(what[1][0], moving(what[1][1], tell('label', ('go', what[0]), s)))
            s = c[1]
            if c[0]:
                return begins(what[1][0], s)
        else:
            if has(what, w[1][0]) == 0:
                return begins(what, s)
    return (onto(s[0], 0), (s[1], 0))


def follows(k, s):
    c = enter(k, s)
    return begins(k, c[1]) if c[0] else waits(c[1])


def regs_of(k, s):
    return said(k, s[1][0])[0]


def full(placed):
    while type(placed) is tuple:
        if has(0, placed[0][1]):
            return 1
        placed = placed[1]
    return 0


def branches(k, ways, bare, s):
    yes = ways[0][0]
    no = ways[1][0][0]
    s = known(no, ways[1][0][1], s)
    l = moves(regs_of(no, s), ways[1][0][1])
    if type(l) is tuple:
        way = ('go', k)
        s = later((k, (no, l)), tell('name', way, s))
    else:
        way = ('at', no)
        if has(no, s[1][1][1][0]) == 0:
            s = later(no, s)
    s = known(yes, ways[0][1], tell('unless', way, s))
    l = moves(regs_of(yes, s), ways[0][1])
    if bare and type(l) is not tuple:
        s = tested(k, way, s)
    return follows(yes, moving(l, s))


# What to write after piece k, (then the new state, (the next piece, where its inputs are)). The last one is 0 at the end, and all is 'many' if
# there are not enough registers. ways has (piece, what it gets) for each way out of piece k: none, one, or two if it ends with a test. bare says
# if it is nothing but that test. Then a jump there is not needed: the test itself is written once more. State is (where the inputs of each
# piece are, (what waits, (the pieces that are written, those that are bare)))
# To write: ('name', a piece or a place): it needs a label now. ('label', place): it is here. ('all', moves). ('jump', place).
# ('unless', place): go there if the test says no. ('again', (piece, place)): that test once more, with a jump there if it says no
@backed(FILE, 'layout.after', AS_IS)
def after(k, ways, bare, state):
    s = (0, state)
    if type(ways) is not tuple:
        return waits(s)
    if type(ways[1]) is tuple:
        c = branches(k, ways, bare, s)
    else:
        s = known(ways[0][0], ways[0][1], s)
        c = follows(ways[0][0], moving(moves(regs_of(ways[0][0], s), ways[0][1]), s))
    return 'many' if full(c[1][0][0]) else c
