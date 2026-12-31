"""Which register, or place on the stack, each number is in, and the instructions that this takes, for `compile` and for `optimize`.

write.py asks for one piece of a function at a time, with `straight`: calls, pairs and system calls are in it, and layout.py says how the pieces go
together. emit.py asks for a whole function with its loops, with `written`, many times with other choices, and keeps the best. The choices are
numbers in a table, so that the same try can be made again. The two share everything below that.

A register is a number: 1 to 15 are those of lines.NAMES, from rax on, and 17 to 32 the wide ones. 0 and 33 say that there is none left.
From 101 on it is a place on the stack. A value is a number from 1 on. What an instruction works on is ('v', value), ('n', constant), or
('m', (address, distance)), a place in memory, where those two are again such operands, or the distance is 0. In the answer it is ('r', register)
in place of ('v', value). Lists end in 0. The rest is said at `straight` and `written`.

prelude/compiler/placing.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows. For tables see unread.py: what is not there is 0, and an older form of a table is never used again.
"""
from __future__ import annotations

from ..backed import as_list, backed, items
from ..unread import get, put
from . import moves as several

FILE = '../prelude/compiler/placing.chyp'
AS_IS = (lambda v: v), (lambda v: v)
OTHERS = {'order': ('moves.order', 1)}


def order(l):
    """moves.order, for lists that end in 0."""
    return as_list(several.order(items(l)))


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


# the first of these that is not in use, or 0
def free(l, busy):
    while type(l) is tuple:
        if has(l[0], busy) == 0:
            return l[0]
        l = l[1]
    return 0


def places(l, t, rest):
    while type(l) is tuple:
        rest = (get(l[0], t), rest)
        l = l[1]
    return rest


def size(l):
    n = 0
    while type(l) is tuple:
        n = n + 1
        l = l[1]
    return n


def among(l, m):
    out = 0
    while type(l) is tuple:
        if has(l[0], m):
            out = (l[0], out)
        l = l[1]
    return out


def said(k, l):
    while type(l) is tuple:
        if l[0][0] == k:
            return l[0][1]
        l = l[1]
    return 0


def short(n):
    if n < 0 - (1 << 31):
        return 0
    return 1 if n < (1 << 31) else 0


# ---------- s is (the lines so far, the last one first; (the registers in use, (how many choices were made, value -> register))).
# d is (whether there are choices, (the choices, (the registers in the order in which they are taken, limit: see `most`))).
# A line is (what it does to the flags, (the register that it sets or -1, (word, rest))). Flags: 1 if they say something about that register
# afterwards, 2 if they stay as they are, 0 for all others, and 3 if it may also change other registers
def line(c, r, word, x, s):
    return (((c, (r, (word, x))), s[0]), s[1])


def busy_too(r, s):
    return (s[0], ((r, s[1][0]), s[1][1]))


def at(v, s):
    return get(v, s[1][1][1])


# Choices come in two kinds, a number below 2 ** 53, and 0 or 4
def chosen(kind, s, d):
    return get(2 * s[1][1][0] + kind, d[1][0])


def once_more(s):
    return (s[0], (s[1][0], (s[1][1][0] + 1, s[1][1][1])))


# (whether a choice is below this, s). Without choices, it is `else_`
def chance(below, else_, s, d):
    if d[0] == 0:
        return (else_, s)
    return (1 if chosen(0, s, d) < below else 0, once_more(s))


def fresh(s, d):
    return free(d[1][1][0], s[1][0])


def fresh_but(l, s, d):
    return free(d[1][1][0], places(l, s[1][1][1], s[1][0]))


def moved_to(v, r, s):
    return (s[0], (s[1][0], (s[1][1][0], put(v, r, s[1][1][1]))))


# the register that has this large constant already, or 0
def still(n, l, busy):
    while type(l) is tuple:
        r = l[0][1][0]
        if l[0][0] == 3 or r == 0:
            return 0
        if l[0][1][1] == ('mov', ('n', n)):
            if has(r, busy) == 0 and r < 16:
                return r
        busy = (r, busy)
        l = l[1]
    return 0


# the register that an operand is in, after putting it in one if it is a constant: (register, s)
def held(o, s, d):
    if o[0] == 'v':
        return (at(o[1], s), s)
    r = 0 if short(o[1]) else still(o[1], s[0], s[1][0])
    if r:
        return (r, busy_too(r, s))
    r = fresh(s, d)
    return (r, busy_too(r, line(2, r, 'mov', o, s)))


# a register, a place in memory, or a constant that fits in an instruction
def operand(o, s, d):
    if o[0] == 'm':
        h = held(o[1][0], s, d)
        r = h[0]
        if type(o[1][1]) is tuple:
            h = operand(o[1][1], h[1], d)
            return (('m', (r, h[0])), h[1])
        return (('m', (r, 0)), h[1])
    if o[0] == 'n':
        if short(o[1]):
            return (o, s)
    h = held(o, s, d)
    return (('r', h[0]), h[1])


def operands(l, s, d):
    out = 0
    while type(l) is tuple:
        h = operand(l[0], s, d)
        out = (h[0], out)
        s = h[1]
        l = l[1]
    return (onto(out, 0), s)


# a register with this value that may be overwritten. If keeps is 1, then the copy may be what is kept
def owned(o, later, keeps, s, d):
    if o[0] == 'v':
        if has(o[1], later) == 0:
            return (at(o[1], s), s)
    if o[0] == 'n':
        if short(o[1]) == 0:
            return held(o, s, d)
    h = operand(o, s, d)
    s = h[1]
    r = fresh(s, d)
    s = busy_too(r, line(2, r, 'mov', h[0], s))
    if o[0] == 'v' and keeps:
        c = chance(4503599627370496, 0, s, d)
        s = c[1]
        if c[0]:
            old = at(o[1], s)
            return (old, moved_to(o[1], r, s))
    return (r, s)


# a register for a result that leaves this value as it is: its own, if it is not needed again
def another(v, later, s, d):
    if has(v, later) == 0:
        c = chance(4503599627370496, 0, s, d)
        s = c[1]
        if c[0] == 0:
            return (at(v, s), s)
    return (fresh_but(later, s, d), s)


# which operand's register to reuse: one that is free after this, best of all rax
def score(v, later, s, d):
    n = (0 if has(v, later) else 2) + (1 if at(v, s) == 1 else 0)
    if d[0] == 0:
        return (n, s)
    return (n + chosen(1, s, d), once_more(s))


# whether b is the better one to write over. Without choices, not if it is needed again
def turned(a, b, later, s, d):
    if b[0] != 'v':
        return (0, s)
    if d[0] == 0:
        if has(b[1], later):
            return (0, s)
    if a[0] == 'n':
        return (1, s)
    two = score(b[1], later, s, d)
    one = score(a[1], later, two[1], d)
    return (1 if one[0] < two[0] else 0, one[1])


# ---------- comparisons. c is (which one, (0, 1 if it is with 0, 2 for the carry of a sum; (left, right)))
# whether the flags already say if this register is 0 or negative
def told(r, l):
    while type(l) is tuple:
        if l[0][0] == 1:
            return 1 if l[0][1][0] == r else 0
        if l[0][0] != 2 or l[0][1][0] == r:
            return 0
        l = l[1]
    return 0


# whether the sum of these two has just been worked out
def summed(a, b, l):
    while type(l) is tuple:
        if l[0][0] == 2:
            l = l[1]
        else:
            if l[0][1][1][0] != 'sum':
                return 0
            x = l[0][1][1][1][1][1]
            if x[0] == a and x[1] == b:
                return 1
            return 1 if x[0] == b and x[1] == a else 0
    return 0


def compared(c, s, d):
    a = c[1][1][0]
    b = c[1][1][1]
    if c[1][0] == 2:
        if summed(a, b, s[0]):
            return s
        r = fresh(s, d)
        h = operand(a, s, d)
        s = line(2, r, 'mov', h[0], h[1])
        h = operand(b, busy_too(r, s), d)
        return line(1, r, 'carry', (c[0], h[0]), (h[1][0], s[1]))
    h = held(a, s, d)
    r = h[0]
    if c[1][0] == 1:
        if told(r, h[1][0]):
            return h[1]
        return line(0, 0 - 1, 'zero', (c[0], r), h[1])
    h = operand(b, h[1], d)
    return line(0, 0 - 1, 'cmp', (c[0], (r, h[0])), h[1])


# 1 or 0 from the flags: (register, s)
def flagged(i, r, s):
    return (r, line(0, r, 'wide', 0, line(0, r, 'set', i, s)))


# the lines after an instruction that say how the number goes on
def widened(i, l, r, s):
    n = 1
    while type(l) is tuple:
        s = line(l[0], r, 'widen', (i, n), s)
        n = n + 1
        l = l[1]
    return s


# ---------- what is still needed has to leave the registers that an instruction uses by itself
# the first of these values that is in this register, or 0
def found_in(r, l, s):
    while type(l) is tuple:
        if at(l[0], s) == r:
            return l[0]
        l = l[1]
    return 0


# move what is still needed out of these registers
def cleared(regs, now, keep, s, d):
    s = (s[0], (onto(regs, s[1][0]), s[1][1]))
    while type(now) is tuple:
        r = at(now[0], s)
        if has(r, regs):
            if has(now[0], keep):
                new = fresh(s, d)
                s = busy_too(new, moved_to(now[0], new, line(2, new, 'mov', ('r', r), s)))
        now = now[1]
    return s


# constants need a register too, so they are values from here on
def valued(o, s, d):
    if o[0] == 'v':
        return (o[1], s)
    h = held(o, s, d)
    v = (1 << 30) + h[0]
    return (v, moved_to(v, h[0], h[1]))


# rax times another one. A constant is put in a register of its own
def product(i, p, now, later, s, d):
    a = p[0][0]
    b = p[0][1][0]
    if a[0] == 'n':
        b = a
        a = p[0][1][0]
    else:
        if b[0] == 'v':
            if at(b[1], s) == 1:
                b = a
                a = p[0][1][0]
    h = valued(b, s, d)
    b = h[0]
    there = at(a[1], h[1])
    s = cleared((1, (3, 0)), now, later, h[1], d)
    by = at(b, s)
    r = at(a[1], s)
    if there != 1:
        if by == 1:
            by = r
        else:
            s = line(2, 1, 'mov', ('r', r), s)
    return (p[1], line(3, 0 - 1, 'box', (i, by), s))


def divided(i, p, now, later, s, d):
    h = valued(p[0][0], s, d)
    a = h[0]
    h = valued(p[0][1][0], h[1], d)
    b = h[0]
    there = at(a, h[1])
    s = cleared((1, (3, 0)), (a, (b, now)), (b, later), h[1], d)
    if there != 1:
        s = line(2, 1, 'mov', ('r', at(a, s)), s)
    return (p[1], line(3, 0 - 1, 'box', (i, at(b, s)), line(0, 3, 'sign', i, s)))


# ---------- a choice between two numbers. p is ((left, right) in rest, a, b)
def chooses(i, p, later, s, d):
    a = p[0][0]
    b = p[0][1][0]
    c = chance(4503599627370496, 0, s, d)
    s = c[1]
    if c[0]:
        b = a
        a = p[0][1][0]
    if a == b and a[0] == 'v':
        later = (a[1], later)
    h = held(b, s, d)
    other = h[0]
    h = owned(a, later, 0, h[1], d)
    r = h[0]
    s = compared(p[1], busy_too(r, busy_too(other, h[1])), d)
    return (r, line(0, r, 'cmov', (i, (c[0], other)), s))


# the same for a number that says yes or no. p is (test, a, b)
def chooses_by(i, p, later, s, d):
    test = p[0][0]
    a = p[0][1][0]
    b = p[0][1][1][0]
    h = held(test, s, d)
    t = h[0]
    h = held(b, h[1], d)
    other = h[0]
    if a[0] == 'v':
        if a == b or a == test:
            later = (a[1], later)
    h = owned(a, later, 0, h[1], d)
    r = h[0]
    return (r, line(0, r, 'cmov', (i, (1, other)), line(0, 0 - 1, 'test', (('r', t), ('r', t)), h[1])))


# ---------- with the carry flag. rest is (0 if both numbers are 0, 1 if they may change places, 2 for the borrow alone, 3 for all others; what gives
# the carry: ('bit', a number) or ('from', a comparison))
def with_carry(c, s, d):
    if c[0] == 'bit':
        h = held(c[1], s, d)
        return line(0, 0 - 1, 'bit', h[0], h[1])
    return compared(c[1], s, d)


def carries(i, p, now, later, s, d):
    a = p[0][0]
    b = p[0][1][0]
    kind = p[1][0]
    if kind == 0:
        s = with_carry(p[1][1], s, d)
        r = free(d[1][1][0], places(among(now, later), s[1][1][1], 0))
        return (r, line(0, r, 'ins', (i, ('r', r)), s))
    if kind == 1:
        c = turned(a, b, later, s, d)
        s = c[1]
        if c[0]:
            b = a
            a = p[0][1][0]
    h = operand(b, s, d)
    other = h[0]
    h = owned(a, later, 1, h[1], d)
    r = h[0]
    s = h[1]
    if other == ('r', r) and a != b:
        s = line(0, 0, 'ret', 0, s)
    s = line(0, r, 'ins', (i, other), with_carry(p[1][1], busy_too(r, s), d))
    return flagged(i, r, s) if kind == 2 else (r, s)


# ---------- an instruction that writes over its first operand. rest is (1 if they may change places, (1 if it may be written as an address,
# (1 for a difference, (1 for a sum, (what it does to the flags, those of the lines that widen it)))))
def works(i, p, later, s, d):
    a = p[0][0]
    b = p[0][1][0]
    x = p[1]
    if x[0]:
        c = turned(a, b, later, s, d)
        s = c[1]
        if c[0]:
            b = a
            a = p[0][1][0]
    x = x[1]
    if x[0]:
        if apart(a, b, x[1][0]):
            stays = has(a[1], later)
            c = chance(6305039478318694 if stays else 2702159776422298, stays, s, d)
            s = c[1]
            if c[0]:
                r = fresh_but(later, s, d)
                h = operand(b, s, d)
                return (r, line(2, r, 'lea', (i, (at(a[1], s), h[0])), s))
    x = x[1][1]
    h = operand(b, s, d)
    other = h[0]
    h = owned(a, later, 1, h[1], d)
    r = h[0]
    flags = 0 if other == ('n', 0) else x[1][0]
    s = line(flags, r, 'sum' if x[0] else 'ins', (i, (other, (a, b))) if x[0] else (i, other), h[1])
    return (r, widened(i, x[1][1], r, s))


# whether this may be written as an address
def apart(a, b, minus):
    if a[0] != 'v':
        return 0
    if b[0] == 'v':
        return 0 if minus or a == b else 1
    if b[0] == 'm':
        return 0
    if b[1] == 0 - (1 << 31):
        return 0
    return short(b[1])


# rest is (1 if it may be written as an address, (flags, those of the lines that widen it))
def shifts(i, p, later, s, d):
    a = p[0][0]
    if p[1][0] and a[0] == 'v':
        stays = has(a[1], later)
        c = chance(6305039478318694 if stays else 2702159776422298, stays, s, d)
        s = c[1]
        if c[0]:
            r = fresh_but(later, s, d)
            return (r, line(2, r, 'lea', (i, (at(a[1], s), 0)), s))
    h = owned(a, later, 1, s, d)
    return (h[0], widened(i, p[1][1][1], h[0], line(p[1][1][0], h[0], 'ins', (i, 0), h[1])))


# a new number from memory, or from none or one register. rest is (what it does to the flags, 1 if it is only a move)
def loads(i, p, later, s, d):
    r = free(d[1][1][0], places(later, s[1][1][1], 0))
    if type(p[0]) is not tuple:
        return (r, line(p[1][0], r, 'ins', (i, 0), s))
    a = p[0][0]
    h = operand(a, s, d)
    if a[0] == 'n':
        h = held(a, s, d)
        h = (('r', h[0]), h[1])
    return (r, line(p[1][0], r, 'mov' if p[1][1] else 'ins', h[0] if p[1][1] else (i, h[0]), h[1]))


# ---------- several registers at once
# whether one instruction can put this there. One operand at most is in memory
def one_step(to, x):
    if to < 100:
        return 1
    if x[0] == 'r':
        return 1 if x[1] < 100 else 0
    return short(x[1])


def moves(regs, given, s):
    l = 0
    while type(regs) is tuple and type(given) is tuple:
        l = ((('r', regs[0]), given[0]), l)
        regs = regs[1]
        given = given[1]
    l = order(onto(l, 0))
    while type(l) is tuple:
        to = l[0][1][0][1]
        x = l[0][1][1]
        if l[0][0] == 'swap':
            s = line(3, 0 if 100 < to or 100 < x[1] else to, 'swap', x[1], s)
        else:
            s = line(2, to if one_step(to, x) else 0, 'mov', x, s)
        l = l[1]
    return s


def is_at(l, s):
    out = 0
    while type(l) is tuple:
        out = (('r', at(l[0][1], s)) if l[0][0] == 'v' else l[0], out)
        l = l[1]
    return onto(out, 0)


# ---------- what only `compile` has: calls, system calls, and instructions with registers of their own. What it hands to them goes there first
def results(outs, regs, s):
    while type(outs) is tuple and type(regs) is tuple:
        s = moved_to(outs[0], regs[0], s)
        outs = outs[1]
        regs = regs[1]
    return s


def first_of(l, n):
    out = 0
    while type(l) is tuple and 0 < n:
        out = (l[0], out)
        l = l[1]
        n = n - 1
    return onto(out, 0)


# a call. What is needed after it is on the stack in the meantime. checked is 1 if it says first whether it stopped
def calls(i, p, outs, later, s, d):
    checked = p[1]
    keep = 0
    r = 1
    while r < 16:
        v = found_in(r, later, s)
        if v:
            keep = (v, keep)
            s = line(3, 0 - 1, 'push', r, s)
        r = r + 1
    s = line(3, 0 - 1, 'ins', (i, 0), moves((5, (4, (3, (2, (6, (7, (8, (9, 0)))))))), is_at(p[0], s), s))
    given = outs[1] if checked else outs
    regs = (1, (2, (4, (5, (6, (7, 0))))))
    busy = (3, first_of(regs, size(given)))
    while type(keep) is tuple:
        if has(at(keep[0], s), busy):
            s = moved_to(keep[0], free(d[1][1][0], places(keep, s[1][1][1], busy)), s)
        busy = (at(keep[0], s), busy)
        s = line(3, at(keep[0], s), 'pop', 0, s)
        keep = keep[1]
    s = results(given, regs, line(3, 0 - 1, 'then', i, s))
    return moved_to(outs[0], 3, s) if checked else s


# the inputs have to be in these registers, and those in `lost` are lost
def fixed(i, p, regs, lost, now, later, s, d):
    s = cleared(lost, now, later, s, d)
    return line(3, 0 - 1, 'ins', (i, 0), moves(regs, is_at(p[0], s), s))


# whether it is negative goes to every place of rdx, for the division after it
def signs(i, p, now, later, s, d):
    a = p[0][0]
    s = cleared((3, 0), now, now, busy_too(1, s), d)
    alone = 1
    if a[0] == 'v':
        if at(a[1], s) == 1:
            alone = 0
    if alone:
        s = cleared((1, 0), now, later, s, d)
        s = moves((1, 0), is_at(p[0], s), s)
        if a[0] == 'v':
            if has(a[1], later):
                s = moved_to(a[1], 1, s)
    return line(3, 0 - 1, 'ins', (i, 0), s)


# rdx and rax by a number: p has the number, and what goes to rax and to rdx
def divides(i, p, now, later, s, d):
    by = p[0][0]
    s = cleared((1, (3, 0)), now, (by[1], later) if by[0] == 'v' else later, s, d)
    h = held(by, s, d)
    return line(3, 0 - 1, 'box', (i, h[0]), moves((1, (3, 0)), is_at(p[0][1], h[1]), h[1]))


def own_registers(kind):
    if kind == 'call' or kind == 'small' or kind == 'sys':
        return 1
    return 1 if kind == 'lib' or kind == 'dev' or kind == 'signs' or kind == 'divides' else 0


# one of those, with its results in their registers
def handed(i, kind, p, outs, now, later, s, d):
    if kind == 'call':
        return calls(i, p, outs, later, s, d)
    if kind == 'signs':
        return results(outs, (3, 0), signs(i, p, now, later, s, d))
    if kind == 'divides':
        return results(outs, (1, (3, 0)), divides(i, p, now, later, s, d))
    if kind == 'sys':
        regs = (1, (5, (4, (3, (8, (6, (7, 0)))))))
        n = size(p[0])
        return results(outs, (1, 0), fixed(i, p, regs, (2, (9, first_of(regs, n if 4 < n else 4))), now, later, s, d))
    if kind == 'lib':
        return results(outs, (1, 0), fixed(i, p, (5, (4, (3, (2, (6, (7, 0)))))), (1, (2, (3, (4, (5, (6, (7, (8, (9, 0))))))))), now, later, s, d))
    if kind == 'dev':
        return results(outs, (1, 0), fixed(i, p, p[1], p[1], now, later, s, d))
    return fixed(i, p, (5, (4, (3, (2, (6, (7, (8, (9, 0)))))))), p[1], now, later, s, d)


# two numbers that have to be equal: the answer is either of them
def alike(i, p, later, s, d):
    s = line(3, 0 - 1, 'ins', (i, 0), compared((i, (0, (p[0][0], p[0][1][0]))), s, d))
    return owned(p[0][0] if p[0][0][0] == 'v' else p[0][1][0], later, 0, s, d)


# p has a comparison, and the number whose last byte is written over
def says(i, p, later, s, d):
    s = compared(p[1], s, d)
    r = free(d[1][1][0], places(later, s[1][1][1], 0))
    return (r, line(3, r, 'ins', (i, 0), line(2, r, 'mov', p[0][0], s)))


# ---------- wide registers
def wide(busy):
    r = 17
    while r < 33:
        if has(r, busy) == 0:
            return r
        r = r + 1
    return r


# the operands may change places
def wide_two(i, p, later, s):
    a = p[0][0][1]
    b = p[0][1][0][1]
    if has(a, later):
        a = b
        b = p[0][0][1]
    r = at(a, s)
    if has(a, later):
        r = wide(s[1][0])
        s = line(3, r, 'wmov', at(a, s), s)
    return (r, line(3, r, 'ins', (i, ('r', at(b, s))), s))


def wide_new(i, p, later, s, d):
    h = operands(p[0], s, d)
    r = wide(places(later, s[1][1][1], 0))
    return (r, line(3, r, 'ins', (i, h[0]), h[1]))


# ---------- one operation: (the register of its result, s)
def operation(i, kind, p, now, later, s, d):
    a = p[0][0] if type(p[0]) is tuple else 0
    if kind == 'big':
        r = free(onto(d[1][1][0], 0), places(later, s[1][1][1], 0))
        return (r, line(2, r, 'mov', a, s))
    if kind == 'low':
        return (1, s)
    if kind == 'two':
        return works(i, p, later, s, d)
    if kind == 'shift':
        return shifts(i, p, later, s, d)
    if kind == 'load':
        return loads(i, p, later, s, d)
    if kind == 'store':
        h = operand(p[0][1][0], s, d)
        place = h[0]
        h = operand(a, h[1], d)
        return (0, line(p[1], 0 - 1, 'store', (i, (h[0], place)), h[1]))
    if kind == 'part':
        h = held(a, s, d)
        r = h[0]
        s = h[1]
        if a[0] == 'v' and has(a[1], later):
            return (fresh(s, d), line(p[1], fresh(s, d), 'ins', (i, ('r', r)), s))
        c = chance(2702159776422298, 0, s, d)
        s = c[1]
        to = fresh(s, d) if c[0] else r
        return (to, line(p[1], to, 'ins', (i, ('r', r)), s))
    if kind == 'pick':
        return chooses(i, p, later, s, d)
    if kind == 'pickby':
        return chooses_by(i, p, later, s, d)
    if kind == 'same':
        return alike(i, p, later, s, d)
    if kind == 'set':
        return says(i, p, later, s, d)
    if kind == 'wtwo':
        return wide_two(i, p, later, s)
    if kind == 'wnew':
        return wide_new(i, p, later, s, d)
    if kind == 'flag':
        s = compared(p[1], s, d)
        return flagged(i, fresh(s, d), s)
    if kind == 'carry':
        return carries(i, p, now, later, s, d)
    if kind == 'mul':
        return product(i, p, now, later, s, d)
    if kind == 'div':
        return divided(i, p, now, later, s, d)
    if kind == 'times':
        r = at(a[1], s)
        h = another(a[1], later, s, d)
        return (h[0], line(2, h[0], 'lea', (i, (r, 0)), h[1]))
    if kind == 'neg':
        h = owned(a, later, 1, s, d)
        return (h[0], line(1, h[0], 'ins', (i, 0), h[1]))
    if kind == 'count':
        h = held(a, s, d)
        r = h[0]
        h = another(a[1], later, h[1], d) if a[0] == 'v' else (fresh(h[1], d), h[1])
        return (h[0], widened(i, p[1], h[0], line(0, h[0], 'ins', (i, ('r', r)), h[1])))
    if kind == 'andn':
        h = held(a, s, d)
        a = h[0]
        h = held(p[0][1][0], h[1], d)
        r = free(d[1][1][0], places(among(now, later), h[1][1][1][1], 0))
        return (r, line(0, r, 'andn', (i, (h[0], a)), h[1]))
    if kind == 'over':
        h = held(a, s, d)
        r = h[0]
        h = owned(p[0][1][0], later, 1, h[1], d)
        return (h[0], widened(i, p[1], h[0], line(0, h[0], 'ins', (i, ('r', r)), h[1])))
    h = owned(a, later, 1, s, d)
    return (h[0], widened(i, p[1], h[0], line(0, h[0], 'ins', (i, 0), h[1])))


# ---------- places on the stack, when there are too many numbers. limit is 0 if none may go there, 1 if it depends on the operation, or how many
# registers may be in use before an operation
def most(kind, limit):
    if 1 < limit:
        return limit
    if kind == 'lib':
        return 6
    if own_registers(kind):
        return 8
    return 11


def spot(busy):
    r = 101
    while has(r, busy):
        r = r + 1
    return r


# how many operations until it is used
def until(v, ops):
    n = 0
    while type(ops) is tuple:
        if has(v, ops[0][1][1][1][1][0]):
            return n
        n = n + 1
        ops = ops[1]
    return n


# which of the values in registers is needed last, but not now. 0 if there is none
def needed_last(now, need, ops, s):
    best = 0
    far = 0
    while type(now) is tuple:
        if has(now[0], need) == 0 and at(now[0], s) < 16:
            n = until(now[0], ops)
            if far <= n:
                best = now[0]
                far = n
        now = now[1]
    return best


def in_registers(now, need, s):
    n = 0
    while type(now) is tuple:
        if has(now[0], need) == 0 and at(now[0], s) < 16:
            n = n + 1
        now = now[1]
    return n


# what is needed is in registers, and not more than `limit` of them are in use. The number that is needed last goes to the stack
def room(need, now, limit, ops, s, d):
    n = in_registers(now, need, s) + size(need)
    while limit < n:
        v = needed_last(now, need, ops, s)
        if v == 0:
            n = 0
        else:
            r = spot(places(now, s[1][1][1], 0))
            s = moved_to(v, r, line(2, r, 'mov', ('r', at(v, s)), s))
            n = n - 1
    while type(need) is tuple:
        if 100 < at(need[0], s):
            r = free(d[1][1][0], places(now, s[1][1][1], 0))
            s = moved_to(need[0], r, line(2, r, 'mov', ('r', at(need[0], s)), s))
        need = need[1]
    return s


# ---------- blocks
def steps(ops, s, d):
    while type(ops) is tuple:
        o = ops[0]
        kind = o[1][0]
        p = o[1][1][0]
        outs = o[1][1][1][0]
        x = o[1][1][1][1]
        now = x[1][0]
        later = x[1][1]
        if d[1][1][1]:
            s = room(x[0], now, most(kind, d[1][1][1]), ops, s, d)
        s = (s[0], (places(now, s[1][1][1], 0), s[1][1]))
        if own_registers(kind):
            s = handed(o[0], kind, p, outs, now, later, s, d)
        else:
            h = operation(o[0], kind, p, now, later, s, d)
            s = moved_to(outs[0], h[0], h[1]) if type(outs) is tuple else h[1]
        ops = ops[1]
    return s


def bind(l, regs, s):
    while type(l) is tuple:
        if l[0][0] == 'v':
            s = moved_to(l[0][1], regs[0], s)
        l = l[1]
        regs = regs[1]
    return s


def in_any(l, regs, s):
    while type(l) is tuple:
        if has(at(l[0], s), regs):
            return 1
        l = l[1]
    return 0


# whether one of these values would go to the stack
def sent_away(l, regs, these):
    while type(l) is tuple:
        if 100 < regs[0] and l[0][0] == 'v':
            if has(l[0][1], these):
                return 1
        l = l[1]
        regs = regs[1]
    return 0


# Before the test at the end of a loop, move what the next round needs to its place, if the test and the way out find what they need there too.
# Then one jump goes round. What is tested stays in a register. l has (loop, (what it gets, what else is needed)) for the ways that only go to a loop
def early(l, g, tested, s):
    while type(l) is tuple:
        loop = said(l[0][0], g[0])
        if type(loop) is tuple:
            if in_any(l[0][1][1], loop[1], s) == 0 and sent_away(l[0][1][0], loop[1], tested) == 0:
                return bind(l[0][1][0], loop[1], moves(loop[1], is_at(l[0][1][0], s), s))
        l = l[1]
    return s


# the label of the loop that such a way goes to, if nothing has to be moved, or 0
def direct(way, g, s):
    if type(way) is not tuple:
        return 0
    loop = said(way[0], g[0])
    if type(loop) is not tuple:
        return 0
    regs = loop[1]
    l = way[1][0]
    while type(l) is tuple:
        if l[0][0] == 'n':
            return 0
        if at(l[0][1], s) != regs[0]:
            return 0
        l = l[1]
        regs = regs[1]
    return loop[0]


# only whether it is 0 matters: `testq` compares without a copy. r is the register that is tested
def fused(r, c, s):
    if type(s[0]) is not tuple:
        return 0
    l = s[0][0][1]
    if l[0] != r or l[1][0] != 'ins':
        return 0
    if l[1][1][0] != c:
        return 0
    s = (s[0][1], s[1])
    by = l[1][1][1]
    source = ('r', r)
    alone = 1 if by == source else 0
    if type(s[0]) is tuple:
        l = s[0][0][1]
        if l[0] == r and l[1][0] == 'mov':
            n = l[1][1]
            if n[0] != 'n':
                if one_step(101, n):             # not from the stack: the other one may be in memory
                    source = n
                    s = (s[0][1], s[1])
            else:
                if short(n[1]):
                    source = n
                    s = (s[0][1], s[1])
    return line(0, 0 - 1, 'test', (source, source if alone else by), s)


# whether a block goes round a loop once more
def rounds(b):
    if b[1][0] == 'goes':
        return 1
    if b[1][0] == 'gives':
        return 0
    x = b[1][1][1][1]
    return 1 if rounds(x[0]) or rounds(x[1][0]) else 0


# about how long until a loop uses this. What only the way out uses counts as far away
def far_in(v, b):
    n = until(v, b[0])
    if n < size(b[0]):
        return n
    if b[1][0] != 'asks':
        return n + 200
    x = b[1][1][1]
    if ('v', v) == x[0][1][1][0] or ('v', v) == x[0][1][1][1]:
        return n
    yes = far_in(v, x[1][0]) + (0 if rounds(x[1][0]) else 100)
    no = far_in(v, x[1][1][0]) + (0 if rounds(x[1][1][0]) else 100)
    return n + (yes if yes < no else no)


# the input of a loop that is needed last, of those that have a register, and its place: (input, register)
def farthest(inputs, regs, b):
    best = 0
    far = 0
    while type(inputs) is tuple:
        if regs[0] < 100:
            n = far_in(inputs[0][1], b)
            if far <= n:
                best = (inputs[0][1], regs[0])
                far = n
        inputs = inputs[1]
        regs = regs[1]
    return best


def instead(l, r, new):
    out = 0
    while type(l) is tuple:
        out = (new if l[0] == r else l[0], out)
        l = l[1]
    return onto(out, 0)


# not more than `limit` inputs of a loop in registers. busy is where numbers are now
def fewer(regs, inputs, b, limit, busy):
    n = 0
    l = regs
    while type(l) is tuple:
        if l[0] < 100:
            n = n + 1
        l = l[1]
    while limit < n:
        r = spot(onto(regs, busy))
        regs = instead(regs, farthest(inputs, regs, b)[1], r)
        n = n - 1
    return regs


# where the inputs of a loop will be: where they are, but another place for a constant, for a value that is there twice, and sometimes just so
def homes(l, s, d):
    busy = 0
    have = 0
    out = 0
    n = l
    while type(n) is tuple:
        r = at(n[0][1], s) if n[0][0] == 'v' else 0
        busy = (r, busy)
        n = n[1]
    n = l
    while type(n) is tuple:
        c = chance(6305039478318694, 1, s, d)
        s = c[1]
        have = (at(n[0][1], s) if c[0] and n[0][0] == 'v' else 0, have)
        n = n[1]
    n = onto(have, 0)
    while type(n) is tuple:
        r = n[0]
        if r == 0 or has(r, out):
            r = free(d[1][1][0], busy)
            if r == 0 and d[1][1][1]:
                r = spot(busy)
            busy = (r, busy)
        out = (r, out)
        n = n[1]
    return (onto(out, 0), s)


def kept(l, t):
    out = 0
    while type(l) is tuple:
        out = ((l[0], get(l[0], t)), out)
        l = l[1]
    return out


def again(l, s):
    t = 0
    while type(l) is tuple:
        t = put(l[0][0], l[0][1], t)
        l = l[1]
    return (s[0], (0, (s[1][1][0], t)))


def places_of(l, s):
    out = 0
    while type(l) is tuple:
        if l[0][0] == 'v':
            out = (at(l[0][1], s), out)
        l = l[1]
    return out


# the values of a comparison
def values(a, b):
    out = (a[1], 0) if a[0] == 'v' else 0
    if b[0] == 'v' and a != b:
        out = (b[1], out)
    return out


# go to a loop, which is written here if this is the first way to it: (g, s)
def goes(loop, given, g, s, loops, d):
    x = said(loop, g[0])
    if type(x) is tuple:
        return (g, line(3, 0 - 1, 'jump', x[0], moves(x[1], is_at(given, s), s)))
    h = homes(given, s, d)
    regs = h[0]
    s = h[1]
    n = g[1] + 1
    if has(0, regs):
        return (g, line(0, 0, 'ret', 0, s))
    x = said(loop, loops)
    if 1 < d[1][1][1]:
        regs = fewer(regs, x[0], x[1], d[1][1][1], places_of(given, s))
    s = line(3, 0 - 1, 'label', n, moves(regs, is_at(given, s), s))
    return block(x[1], (((loop, (n, regs)), g[0]), n), bind(x[0], regs, again(0, s)), loops, d)


def asks(x, g, s, loops, d):
    i = x[0]
    c = x[1][0]
    yes = x[1][1][0]
    no = x[1][1][1][0]
    x = x[1][1][1][1]
    tested = values(c[1][1][0], c[1][1][1])
    if d[1][1][1]:
        s = room(tested, x[0], d[1][1][1], 0, s, d)
    h = chance(7205759403792794, 1, s, d)
    s = early(x[1][0], g, tested, h[1]) if h[0] else h[1]
    s = (s[0], (places(x[0], s[1][1][1], 0), s[1][1]))
    x = x[1][1]
    h = fused(at(x[0][0], s), x[0][1], s) if type(x[0]) is tuple else 0
    which = 1 if type(h) is tuple else 0
    s = h if which else compared(c, s, d)
    n = direct(x[1][0], g, s)
    if n:
        return block(no, g, line(0, 0 - 1, 'if', (i, (which, n)), s), loops, d)
    n = direct(x[1][1][0], g, s)
    if n:
        return block(yes, g, line(0, 0 - 1, 'unless', (i, (which, n)), s), loops, d)
    n = g[1] + 1
    was = kept(x[1][1][1], s[1][1][1])
    h = block(no, (g[0], n), line(0, 0 - 1, 'if', (i, (which, n)), s), loops, d)
    return block(yes, h[0], line(3, 0 - 1, 'label', n, again(was, h[1])), loops, d)


def block(b, g, s, loops, d):
    s = steps(b[0], s, d)
    x = b[1][1]
    if b[1][0] == 'goes':
        return goes(x[0], x[1], g, s, loops, d)
    if b[1][0] == 'asks':
        return asks(x, g, s, loops, d)
    if type(x) is tuple:
        if x[0] == 'n' or at(x[1], s) != 1:
            h = operand(x, (s[0], (0, s[1][1])), d)
            s = line(2, 1, 'mov', h[0], h[1])
    return (g, line(3, 0 - 1, 'ret', 0, s))


# whether there was always a register left
def fine(l):
    while type(l) is tuple:
        if l[0][1][0] == 0:
            return 0
        l = l[1]
    return 1


def function(main, loops, d):
    s = (0, (0, (0, 0)))
    l = block(main[1], (0, 1), bind(main[0], (5, (4, (3, (2, (6, (7, 0)))))), s), loops, d)[1][0]
    return l if fine(l) else 0


def table_of(l):
    t = 0
    while type(l) is tuple:
        t = put(l[0][0], l[0][1], t)
        l = l[1]
    return t


# how many places on the stack are used
def deepest(l):
    n = 0
    while type(l) is tuple:
        if 100 + n < l[0][1][0]:
            n = l[0][1][0] - 100
        l = l[1]
    return n


# An operation is (its number, (kind, ((what it works on, rest), (its results, (the values it uses, (what is needed before it, and after it))))))

# One piece of a function: (its lines, the last one first, (where in the end each operand of `ends` is, how many places on the stack it takes)), or
# 0 if there are not enough registers. start is (value, register), end has the values that are needed at the end, test is a comparison that the piece ends
# with, or 0. registers is the order in which registers are taken, and spill is 1 if there are too many numbers for them
@backed(FILE, 'placing.straight', AS_IS)
def straight(ops, start, end, test, ends, registers, spill):
    d = (0, (0, (registers, spill)))
    s = (0, (0, (0, 0)))
    while type(start) is tuple:
        s = moved_to(start[0][0], start[0][1], s)
        start = start[1]
    s = steps(ops, s, d)
    if spill:
        s = room(end, end, 15, 0, s, d)
    if type(test) is tuple:
        s = compared(test, (s[0], (places(end, s[1][1][1], 0), s[1][1])), d)
    if fine(s[0]) == 0:
        return 0
    out = 0
    while type(ends) is tuple:
        out = (is_at(ends[0], s), out)
        ends = ends[1]
    return (s[0], (onto(out, 0), deepest(s[0])))


# (The lines of a function, the last one first, or 0 if there are not enough registers.) main is (the inputs, block), loops has (loop, (inputs,
# block)), registers is the order in which registers are taken. choices is 0, or has the choices: (2 * how many before + the kind, choice).
# limit is 0 if all numbers have to be in registers, or how many registers may be in use before others go to the stack.
# A block is (operations, (how it ends, x)). Ends: ('gives', an operand or 0), ('goes', (loop, what it gets)), and ('asks', (its number, (comparison,
# (block if yes, (block if no, (what is needed, (l for `early`, ((value, the `and` before it) for `fused` or 0, (the ways that only go
# to a loop, yes and no, or 0; what both blocks need)))))))))
@backed(FILE, 'placing.written', AS_IS)
def written(main, loops, registers, choices, limit):
    return function(main, loops, (1 if type(choices) is tuple else 0, (table_of(choices), (registers, limit))))


# ---------- an order of operations in which few numbers are needed at the same time
def in_use(l, t):
    while type(l) is tuple:
        t = put(l[0], get(l[0], t) + 1, t)
        l = l[1]
    return t


def no_longer(l, t):
    while type(l) is tuple:
        t = put(l[0], get(l[0], t) - 1, t)
        l = l[1]
    return t


def can_go(l, waiting):
    while type(l) is tuple:
        if get(l[0], waiting):
            return 0
        l = l[1]
    return 1


# how many numbers nobody needs after this
def ending(l, t):
    n = 0
    while type(l) is tuple:
        if get(l[0], t) == 1:
            n = n + 1
        l = l[1]
    return n


# the first one that ends the most numbers, of those that can go now
def next_one(l, t, waiting):
    best = 0
    most_so_far = 0
    while type(l) is tuple:
        if can_go(l[0][1][1], waiting):
            n = 1 + ending(l[0][1][1], t)
            if most_so_far < n:
                best = l[0]
                most_so_far = n
        l = l[1]
    return best


def without_one(l, i):
    out = 0
    while type(l) is tuple:
        if l[0][0] != i:
            out = (l[0], out)
        l = l[1]
    return onto(out, 0)


# The numbers of the operations, in that order. One is (its number, (what it makes, the values that it uses, each of them once)), and `last` has the
# values that are needed after all of them
@backed(FILE, 'placing.frugal', AS_IS)
def frugal(ops, last):
    t = in_use(last, 0)
    waiting = 0
    l = ops
    while type(l) is tuple:
        t = in_use(l[0][1][1], t)
        waiting = put(l[0][1][0], 1, waiting)
        l = l[1]
    out = 0
    while type(ops) is tuple:
        o = next_one(ops, t, waiting)
        if type(o) is not tuple:
            return 0
        t = no_longer(o[1][1], t)
        waiting = put(o[1][0], 0, waiting)
        out = (o[0], out)
        ops = without_one(ops, o[0])
    return onto(out, 0)
