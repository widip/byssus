"""Which register each number of an optimized function is in, and the instructions that this takes. emit.py asks, and writes the text.

emit.py tries this many times with other choices, and keeps the best. The choices are numbers in a table, so that the same try can be made again.

A register is a number: 1 to 9 are those of emit.FREE, from rax on, and 0 says that there is none left. A value is a number from 1 on. What an
instruction works on is ('v', value), ('n', constant) or ('m', (value, distance)), a place in memory. In the answer it is ('r', register) in place
of ('v', value), and ('m', (register, distance)). Lists end in 0. The rest is said at `written`.

prelude/compiler/placing.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows. For tables see unread.py: what is not there is 0, and an older form of a table is never used again.
"""
from __future__ import annotations

from ..backed import backed
from ..unread import get, put

FILE = '../prelude/compiler/placing.chyp'
AS_IS = (lambda v: v), (lambda v: v)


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
# d is (whether there are choices, (the choices, the registers in the order in which they are taken)).
# A line is (what it does to the flags, (the register that it sets or -1, (word, rest))). Flags: 1 if they say something about that register
# afterwards, 2 if they stay as they are, 0 for all others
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
    return free(d[1][1], s[1][0])


def fresh_but(l, s, d):
    return free(d[1][1], places(l, s[1][1][1], s[1][0]))


def moved_to(v, r, s):
    return (s[0], (s[1][0], (s[1][1][0], put(v, r, s[1][1][1]))))


# the register that an operand is in, after putting it in one if it is a constant: (register, s)
def held(o, s, d):
    if o[0] == 'v':
        return (at(o[1], s), s)
    r = fresh(s, d)
    return (r, busy_too(r, line(2, r, 'mov', o, s)))


# a register, a place in memory, or a constant that fits in an instruction
def operand(o, s, d):
    if o[0] == 'm':
        return (('m', (at(o[1][0], s), o[1][1])), s)
    if o[0] == 'n':
        if short(o[1]):
            return (o, s)
    h = held(o, s, d)
    return (('r', h[0]), h[1])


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


# whether b is the better one to write over
def turned(a, b, later, s, d):
    if b[0] != 'v':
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
        if l[0][0] == 0 or l[0][1][0] == r:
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


# ---------- what is still needed has to leave rax and rdx: (the old and the new places, s)
def value_in(r, l, m, s):
    while type(l) is tuple:
        if at(l[0], s) == r:
            if has(l[0], m):
                return l[0]
        l = l[1]
    return 0


def leaves(r, now, keep, s):
    v = value_in(r, now, keep, s)
    if v == 0:
        return (0, s)
    new = free((4, (5, (6, (7, (8, (9, (2, 0))))))), s[1][0])
    return (new, busy_too(new, moved_to(v, new, line(2, new, 'mov', ('r', r), s))))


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
    h = held(b, s, d)
    by = h[0]
    one = leaves(1, now, later, h[1])
    two = leaves(3, now, later, one[1])
    if by == 1 and one[0]:
        by = one[0]
    else:
        if by == 3 and two[0]:
            by = two[0]
    s = two[1]
    r = at(a[1], s)
    if r != 1:
        if by == 1:
            by = r
        else:
            s = line(2, 1, 'mov', ('r', r), s)
    return (p[1], line(0, 0 - 1, 'box', (i, by), s))


# constants need a register too, so they are values from here on
def valued(o, s, d):
    if o[0] == 'v':
        return (o[1], s)
    h = held(o, s, d)
    v = (1 << 30) + h[0]
    return (v, moved_to(v, h[0], h[1]))


def divided(i, p, now, later, s, d):
    h = valued(p[0][0], s, d)
    a = h[0]
    h = valued(p[0][1][0], h[1], d)
    b = h[0]
    now = (a, (b, now))
    one = leaves(1, now, (b, later), h[1])
    two = leaves(3, now, (b, later), one[1])
    s = two[1]
    if at(a, s) != 1:
        s = line(2, 1, 'mov', ('r', at(a, s)), s)
    return (p[1], line(0, 0 - 1, 'box', (i, at(b, s)), line(0, 3, 'sign', i, s)))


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
        r = free(d[1][1], places(among(now, later), s[1][1][1], 0))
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
    h = owned(a, later, 1, s, d)
    r = h[0]
    h = (('r', r), h[1]) if a == b else operand(b, h[1], d)
    flags = 0 if h[0] == ('n', 0) else x[1][0]
    s = line(flags, r, 'sum' if x[0] else 'ins', (i, (h[0], (a, b))) if x[0] else (i, h[0]), h[1])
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


# ---------- one operation: (the register of its result, s)
def operation(i, kind, p, now, later, s, d):
    a = p[0][0] if type(p[0]) is tuple else 0
    if kind == 'big':
        r = free((9, (8, (7, (6, (5, (4, (3, (2, (1, 0))))))))), places(later, s[1][1][1], 0))
        return (r, line(2, r, 'mov', a, s))
    if kind == 'low':
        return (1, s)
    if kind == 'two':
        return works(i, p, later, s, d)
    if kind == 'shift':
        return shifts(i, p, later, s, d)
    if kind == 'load':
        r = free(d[1][1], places(later, s[1][1][1], 0))
        h = operand(a, s, d)
        return (r, line(p[1][0], r, 'mov' if p[1][1] else 'ins', h[0] if p[1][1] else (i, h[0]), s))
    if kind == 'store':
        h = operand(a, s, d)
        return (0, line(2 if p[1] else 0, 0 - 1, 'store', (i, (h[0], operand(p[0][1][0], h[1], d)[0])), h[1]))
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
        r = free(d[1][1], places(among(now, later), h[1][1][1][1], 0))
        return (r, line(0, r, 'andn', (i, (h[0], a)), h[1]))
    if kind == 'over':
        h = held(a, s, d)
        r = h[0]
        h = owned(p[0][1][0], later, 1, h[1], d)
        return (h[0], widened(i, p[1], h[0], line(0, h[0], 'ins', (i, ('r', r)), h[1])))
    h = owned(a, later, 1, s, d)
    return (h[0], widened(i, p[1], h[0], line(0, h[0], 'ins', (i, 0), h[1])))


# ---------- several registers at once, as `order` in moves.py
def reads(r, l):
    while type(l) is tuple:
        if l[0][1] == ('r', r):
            return 1
        l = l[1]
    return 0


# the first move whose register nobody reads any more, or 0
def ready_move(l):
    m = l
    while type(l) is tuple:
        if reads(l[0][0], m) == 0:
            return l[0]
        l = l[1]
    return 0


def without(x, l):
    out = 0
    while type(l) is tuple:
        if l[0] != x:
            out = (l[0], out)
        l = l[1]
    return onto(out, 0)


# after two registers have changed places: who wanted a finds it in b
def swapped(l, a, b):
    out = 0
    while type(l) is tuple:
        o = l[0][1]
        if o == ('r', a):
            o = ('r', b)
        if o != ('r', l[0][0]):
            out = ((l[0][0], o), out)
        l = l[1]
    return onto(out, 0)


def moves(regs, given, s):
    l = 0
    while type(regs) is tuple:
        if given[0] != ('r', regs[0]):
            l = ((regs[0], given[0]), l)
        regs = regs[1]
        given = given[1]
    l = onto(l, 0)
    while type(l) is tuple:
        m = ready_move(l)
        if type(m) is tuple:
            s = line(2, m[0], 'mov', m[1], s)
            l = without(m, l)
        else:
            m = l[0]
            s = line(0, m[0], 'swap', m[1][1], s)
            l = swapped(l[1], m[0], m[1][1])
    return s


def is_at(l, s):
    out = 0
    while type(l) is tuple:
        out = (('r', at(l[0][1], s)) if l[0][0] == 'v' else l[0], out)
        l = l[1]
    return onto(out, 0)


# ---------- blocks
def straight(ops, s, d):
    while type(ops) is tuple:
        o = ops[0]
        now = o[1][1][1][1][0]
        later = o[1][1][1][1][1]
        h = operation(o[0], o[1][0], o[1][1][0], now, later, (s[0], (places(now, s[1][1][1], 0), s[1][1])), d)
        s = moved_to(o[1][1][1][0], h[0], h[1]) if o[1][1][1][0] else h[1]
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


# Before the test at the end of a loop, move what the next round needs to its place, if the test and the way out find what they need there too.
# Then one jump goes round. l has (loop, (what it gets, what else is needed)) for the ways that only go to a loop
def early(l, g, s):
    while type(l) is tuple:
        loop = said(l[0][0], g[0])
        if type(loop) is tuple:
            if in_any(l[0][1][1], loop[1], s) == 0:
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
                source = n
                s = (s[0][1], s[1])
            else:
                if short(n[1]):
                    source = n
                    s = (s[0][1], s[1])
    return line(0, 0 - 1, 'test', (source, source if alone else by), s)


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
            r = free(d[1][1], busy)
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


# go to a loop, which is written here if this is the first way to it: (g, s)
def goes(loop, given, g, s, loops, d):
    x = said(loop, g[0])
    if type(x) is tuple:
        return (g, line(0, 0 - 1, 'jump', x[0], moves(x[1], is_at(given, s), s)))
    h = homes(given, s, d)
    regs = h[0]
    s = h[1]
    n = g[1] + 1
    if has(0, regs):
        return (g, line(0, 0, 'ret', 0, s))
    s = line(0, 0 - 1, 'label', n, moves(regs, is_at(given, s), s))
    x = said(loop, loops)
    return block(x[1], (((loop, (n, regs)), g[0]), n), bind(x[0], regs, again(0, s)), loops, d)


def asks(x, g, s, loops, d):
    i = x[0]
    c = x[1][0]
    yes = x[1][1][0]
    no = x[1][1][1][0]
    x = x[1][1][1][1]
    h = chance(7205759403792794, 1, s, d)
    s = early(x[1][0], g, h[1]) if h[0] else h[1]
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
    return block(yes, h[0], line(0, 0 - 1, 'label', n, again(was, h[1])), loops, d)


def block(b, g, s, loops, d):
    s = straight(b[0], s, d)
    x = b[1][1]
    if b[1][0] == 'goes':
        return goes(x[0], x[1], g, s, loops, d)
    if b[1][0] == 'asks':
        return asks(x, g, s, loops, d)
    if type(x) is tuple:
        if x[0] == 'n' or at(x[1], s) != 1:
            h = operand(x, (s[0], (0, s[1][1])), d)
            s = line(2, 1, 'mov', h[0], h[1])
    return (g, line(0, 0 - 1, 'ret', 0, s))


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


# (The lines of a function, the last one first, or 0 if there are not enough registers.) main is (the inputs, block), loops has (loop, (inputs,
# block)), registers is the order in which registers are taken. choices is 0, or has the choices: (2 * how many before + the kind, choice).
# A block is (operations, (how it ends, x)). An operation is (its number, (kind, (p, (its result, (what is needed before it, and after it)))))
# with p = (what it works on, rest). Ends: ('gives', an operand or 0), ('goes', (loop, what it gets)), and ('asks', (its number, (comparison,
# (block if yes, (block if no, (what is needed, (l for `early`, ((value, the `and` before it) for `fused` or 0, (the ways that only go
# to a loop, yes and no, or 0; what both blocks need)))))))))
@backed(FILE, 'placing.written', AS_IS)
def written(main, loops, registers, choices):
    return function(main, loops, (1 if type(choices) is tuple else 0, (table_of(choices), registers)))
