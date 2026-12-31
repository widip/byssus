"""Which register, or place on the stack, each number of a piece of code is in, and the instructions that move them. write.py asks, and writes the text.

A register is a number: 1 to 15 are those of write.POOL, from rax on, and 17 to 32 the wide ones. 16 and 33 say that there is none left.
From 101 on it is a place on the stack. What an instruction works on is ('v', value) or ('n', constant), and in the answer ('r', register)
or ('n', constant). Lists end in 0. The rest is said at `straight`.

prelude/compiler/allot.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the
translator from Python to Chyp knows. For tables see unread.py: what is not there is 0, and an older form of a table is never used again.
"""
from __future__ import annotations

from ..backed import backed
from ..unread import get, put

FILE = '../prelude/compiler/allot.chyp'
AS_IS = (lambda v: v), (lambda v: v)


# ------------------------------------------------------------ from here on also in Chyp
def has(x, l):
    while type(l) is tuple:
        if l[0] == x:
            return 1
        l = l[1]
    return 0


def size(l):
    n = 0
    while type(l) is tuple:
        n = n + 1
        l = l[1]
    return n


def onto(l, rest):
    while type(l) is tuple:
        rest = (l[0], rest)
        l = l[1]
    return rest


# the first register from r on that is not in use, or `end` if there is none
def free(r, end, busy):
    while r < end:
        if has(r, busy) == 0:
            return r
        r = r + 1
    return end


def places(l, t, rest):
    while type(l) is tuple:
        rest = (get(l[0], t), rest)
        l = l[1]
    return rest


def short(n):
    if n < 0 - (1 << 31):
        return 0
    return 1 if n < (1 << 31) else 0


# ---------- s is (the instructions so far, the last one first; the registers in use).
# An instruction is (word, (register, rest)). The register is 0 if `still` can't look past it
def still(n, l, busy):
    while type(l) is tuple:
        r = l[0][1][0]
        if r == 0:
            return 0
        if l[0][0] == 'put':
            if l[0][1][1] == n:
                if has(r, busy) == 0:
                    return r
        busy = (r, busy)
        l = l[1]
    return 0


# the register that an operand is in, after putting it in one if it is a constant: (register, s)
def held(o, t, s):
    if o[0] == 'v':
        return (get(o[1], t), s)
    r = 0 if short(o[1]) else still(o[1], s[0], s[1])
    if r:
        return (r, (s[0], (r, s[1])))
    r = free(1, 16, s[1])
    return (r, ((('put', (r, o[1])), s[0]), (r, s[1])))


# an operand that is only read
def taken(o, t, s):
    if o[0] == 'n':
        if short(o[1]):
            return (o, s)
    h = held(o, t, s)
    return (('r', h[0]), h[1])


# a place in memory: an address, and perhaps a distance from there, put before the operands so far
def address(l, t, s, given):
    h = held(l[0], t, s)
    given = (('r', h[0]), given)
    if type(l[1]) is tuple:
        h = taken(l[1][0], t, h[1])
        given = (h[0], given)
    return (given, h[1])


# a register with this value that may be overwritten
def owned(o, later, t, s):
    if o[0] == 'v':
        if has(o[1], later) == 0:
            return (get(o[1], t), s)
    r = free(1, 16, s[1])
    if o[0] == 'v':
        return (r, ((('mov', (r, get(o[1], t))), s[0]), (r, s[1])))
    return (r, ((('put', (r, o[1])), s[0]), (r, s[1])))


# (instructions, the registers in use), after a comparison
def compared(l, t, s):
    h = held(l[1][0], t, s)
    r = h[0]
    h = taken(l[0], t, h[1])
    return ((('cmp', (r, h[0])), h[1][0]), h[1][1])


def moved(regs, l, t):
    out = 0
    while type(regs) is tuple and type(l) is tuple:
        out = ((regs[0], ('r', get(l[0][1], t)) if l[0][0] == 'v' else l[0]), out)
        regs = regs[1]
        l = l[1]
    return ('all', (0, onto(out, 0)))


# move what is still needed out of these registers: (where everything is, instructions)
def cleared(regs, now, keep, avoid, t, l):
    busy = places(now, t, onto(regs, avoid))
    while type(now) is tuple:
        if has(get(now[0], t), regs):
            if has(now[0], keep):
                r = free(1, 16, busy)
                busy = (r, busy)
                l = (('mov', (r, get(now[0], t))), l)
                t = put(now[0], r, t)
        now = now[1]
    return (t, l)


# ---------- the instruction itself: (word, (register that `still` may look past, (which step, (what it works on, what it sets))))
def itself(i, seen, given, r):
    return ('box', (r if seen else 0, (i, (onto(given, 0), r))))


# give the first result this register
def gives(outs, r, t, l):
    return (put(outs[0], r, t), l)


def calls_small(i, p, now, later, t, l):
    c = cleared(p[1][1], now, later, 0, t, l)
    return (c[0], (itself(i, 0, 0, 0), (moved((5, (4, (3, (2, (6, (7, (8, (9, 0)))))))), p[0], c[0]), c[1])))


def found_in(r, l, t):
    while type(l) is tuple:
        if get(l[0], t) == r:
            return l[0]
        l = l[1]
    return 0


def results(outs, regs, t):
    while type(outs) is tuple and type(regs) is tuple:
        t = put(outs[0], regs[0], t)
        outs = outs[1]
        regs = regs[1]
    return t


def first_of(l, n):
    out = 0
    while type(l) is tuple and 0 < n:
        out = (l[0], out)
        l = l[1]
        n = n - 1
    return onto(out, 0)


# a call. What is needed after it is on the stack in the meantime
def calls(i, p, later, t, l):
    outs = p[1][0]
    keep = 0
    r = 1
    while r < 16:
        v = found_in(r, later, t)
        if v:
            keep = (v, keep)
            l = (('push', (0, r)), l)
        r = r + 1
    l = (itself(i, 0, 0, 0), (moved((5, (4, (3, (2, (6, (7, (8, (9, 0)))))))), p[0], t), l))
    checked = p[1][1]
    given = outs[1] if checked else outs
    regs = (1, (2, (4, (5, (6, (7, 0))))))
    busy = (3, first_of(regs, size(given)))
    while type(keep) is tuple:
        if has(get(keep[0], t), busy):
            t = put(keep[0], free(1, 16, places(keep, t, onto(busy, 0))), t)
        busy = (get(keep[0], t), busy)
        l = (('pop', (0, get(keep[0], t))), l)
        keep = keep[1]
    t = results(given, regs, t)
    return (put(outs[0], 3, t) if checked else t, (('then', (0, i)), l))


# the inputs have to be in these registers, and those are lost
def fixed(i, p, regs, lost, now, later, t, l):
    c = cleared(lost, now, later, 0, t, l)
    l = (itself(i, 0, 0, 0), (moved(regs, p[0], c[0]), c[1]))
    return (put(p[1][0][0], 1, c[0]) if type(p[1][0]) is tuple else c[0], l)


def signs(i, p, now, later, t, l):
    a = p[0][0]
    c = cleared((3, 0), now, now, (1, 0), t, l)
    t = c[0]
    l = c[1]
    if a[0] == 'n' or get(a[1], t) != 1:
        c = cleared((1, 0), now, later, (3, 0), t, l)
        t = c[0]
        l = (moved((1, 0), p[0], t), c[1])
        if a[0] == 'v':
            if has(a[1], later):
                t = put(a[1], 1, t)
    return (put(p[1][0][0], 3, t), (itself(i, 0, 0, 0), l))


def divides(i, p, now, later, t, l):
    by = p[0][0]
    c = cleared((1, (3, 0)), now, (by[1], later) if by[0] == 'v' else later, 0, t, l)
    t = c[0]
    h = held(by, t, (c[1], (1, (3, places(now, t, 0)))))
    l = (itself(i, 0, (('r', h[0]), 0), 0), (moved((1, (3, 0)), p[0][1], t), h[1][0]))
    t = put(p[1][0][0], 1, t)
    return (put(p[1][0][1][0], 3, t), l)


# ---------- one instruction with its own registers
def loads(i, p, later, t, s):
    a = address(p[0], t, s, 0)
    r = free(1, 16, places(later, t, 0))
    return gives(p[1][0], r, t, (itself(i, p[1][1], a[0], r), a[1][0]))


def saves(i, p, t, s):
    a = address(p[0][1], t, s, 0)
    h = taken(p[0][0], t, a[1])
    return (t, (itself(i, 0, onto(onto(a[0], 0), (h[0], 0)), 0), h[1][0]))


def alike(i, p, later, t, s):
    s = compared(p[0], t, s)
    c = p[0][1][0]
    h = owned(c if c[0] == 'v' else p[0][0], later, t, ((itself(i, 0, 0, 0), s[0]), s[1]))
    return gives(p[1][0], h[0], t, h[1][0])


def part(i, p, later, t, s):
    h = held(p[0][0], t, s)
    r = free(1, 16, places(later, t, 0))
    return gives(p[1][0], r, t, (itself(i, 0, (('r', h[0]), 0), r), h[1][0]))


def says(i, p, later, t, s):
    l = compared(p[0], t, s)[0]
    r = free(1, 16, places(later, t, 0))
    return gives(p[1][0], r, t, (itself(i, 0, 0, r), (('put', (r, p[0][1][1][0][1])), l)))


def values(l, rest):
    while type(l) is tuple:
        if l[0][0] == 'v':
            rest = (l[0][1], rest)
        l = l[1]
    return rest


def chooses(i, p, later, t, s):
    h = held(p[0][1][1][0], t, s)
    a = h[0]
    h = owned(p[0][1][1][1][0], values(first_of(p[0], 3), later), t, h[1])
    r = h[0]
    l = compared(p[0], t, (h[1][0], (a, (r, h[1][1]))))[0]
    return gives(p[1][0], r, t, (itself(i, 0, (('r', a), 0), r), l))


# whether to work in the register of the first operand instead
def turned(a, b, later, t):
    if a[0] == 'n':
        return 0
    if has(a[1], later):
        return 0
    if b[0] == 'n':
        return 1
    if has(b[1], later):
        return 1
    return 1 if get(b[1], t) != 1 and get(a[1], t) == 1 else 0


# rest is (whether the operands may change places, whether `still` may look past it)
def works(i, p, later, t, s):
    a = p[0][0]
    b = p[0][1][0]
    if p[1][1][0]:
        if turned(a, b, later, t):
            b = a
            a = p[0][1][0]
    h = taken(a, t, s)
    c = h[0]
    h = owned(b, later, t, h[1])
    return gives(p[1][0], h[0], t, (itself(i, p[1][1][1], (c, 0), h[0]), h[1][0]))


# ---------- wide registers
def wide_two(i, p, later, t, s):
    a = p[0][0][1]
    b = p[0][1][0][1]
    if has(b, later):
        b = a
        a = p[0][1][0][1]
    r = get(b, t)
    l = s[0]
    if has(b, later):
        r = free(17, 33, s[1])
        l = (('wide', (0, (r, get(b, t)))), l)
    return gives(p[1][0], r, t, (itself(i, 0, (('r', get(a, t)), 0), r), l))


def wide_new(i, p, later, t, l):
    given = 0
    todo = p[0]
    while type(todo) is tuple:
        given = (('r', get(todo[0][1], t)), given)
        todo = todo[1]
    r = free(17, 33, places(later, t, 0))
    return gives(p[1][0], r, t, (itself(i, 0, given, r), l))


# rest is 1 if the first operand is a wide register
def wide_load(i, p, later, t, s):
    a = address(p[0][1] if p[1][1] else p[0], t, s, (('r', get(p[0][0][1], t)), 0) if p[1][1] else 0)
    r = free(17, 33, places(later, t, 0))
    return gives(p[1][0], r, t, (itself(i, 0, a[0], r), a[1][0]))


# ---------- one step
def step(i, kind, p, now, later, t, l):
    if kind == 'call':
        return calls(i, p, later, t, l)
    if kind == 'small':
        return calls_small(i, p, now, later, t, l)
    if kind == 'sys':
        regs = (1, (5, (4, (3, (8, (6, (7, 0)))))))
        n = size(p[0])
        return fixed(i, p, regs, (2, (9, first_of(regs, n if 4 < n else 4))), now, later, t, l)
    if kind == 'lib':
        return fixed(i, p, (5, (4, (3, (2, (6, (7, 0)))))), (1, (2, (3, (4, (5, (6, (7, (8, (9, 0))))))))), now, later, t, l)
    if kind == 'dev':
        return fixed(i, p, p[1][1], p[1][1], now, later, t, l)
    if kind == 'signs':
        return signs(i, p, now, later, t, l)
    if kind == 'div':
        return divides(i, p, now, later, t, l)
    if kind == 'none':
        return (t, l)
    if kind == 'place':
        r = free(1, 16, places(later, t, 0))
        return gives(p[1][0], r, t, (itself(i, 1, 0, r), l))
    if kind == 'wnew':
        return wide_new(i, p, later, t, l)
    s = (l, places(now, t, 0))
    if kind == 'load':
        return loads(i, p, later, t, s)
    if kind == 'save':
        return saves(i, p, t, s)
    if kind == 'same':
        return alike(i, p, later, t, s)
    if kind == 'part':
        return part(i, p, later, t, s)
    if kind == 'set':
        return says(i, p, later, t, s)
    if kind == 'choose':
        return chooses(i, p, later, t, s)
    if kind == 'wtwo':
        return wide_two(i, p, later, t, s)
    if kind == 'wload':
        return wide_load(i, p, later, t, s)
    return works(i, p, later, t, s)


# ---------- room for a step: what it uses is in registers, and not more than `most` of them are in use
def most(kind):
    if kind == 'lib':
        return 6
    if kind == 'call' or kind == 'small' or kind == 'sys':
        return 8
    if kind == 'dev' or kind == 'signs' or kind == 'div':
        return 8
    return 11


# how many steps until it is used
def until(v, steps):
    n = 0
    while type(steps) is tuple:
        if has(v, steps[0][0]):
            return n
        n = n + 1
        steps = steps[1]
    return n


# which of the values in registers is needed last, but not now. 0 if there is none
def needed_last(now, need, steps, t):
    best = 0
    far = 0
    while type(now) is tuple:
        if has(now[0], need) == 0 and get(now[0], t) < 16:
            n = until(now[0], steps)
            if far <= n:
                best = now[0]
                far = n
        now = now[1]
    return best


def in_registers(now, need, t):
    n = 0
    while type(now) is tuple:
        if has(now[0], need) == 0 and get(now[0], t) < 16:
            n = n + 1
        now = now[1]
    return n


# frame is how many places on the stack are used
def room(need, now, limit, steps, t, l, frame):
    n = in_registers(now, need, t) + size(need)
    while limit < n:
        v = needed_last(now, need, steps, t)
        if v == 0:
            n = 0
        else:
            r = free(101, 101 + size(now), places(now, t, 0))
            l = (('store', (0, (get(v, t), r))), l)
            t = put(v, r, t)
            if frame < r - 100:
                frame = r - 100
            n = n - 1
    while type(need) is tuple:
        if 100 < get(need[0], t):
            r = free(1, 16, places(now, t, 0))
            l = (('back', (r, get(need[0], t))), l)
            t = put(need[0], r, t)
        need = need[1]
    return (t, (l, frame))


def is_at(l, t):
    out = 0
    while type(l) is tuple:
        out = (('r', get(l[0][1], t)) if l[0][0] == 'v' else l[0], out)
        l = l[1]
    return onto(out, 0)


def all_at(l, t):
    out = 0
    while type(l) is tuple:
        out = (is_at(l[0], t), out)
        l = l[1]
    return onto(out, 0)


def begin(l, t):
    while type(l) is tuple:
        t = put(l[0][0], l[0][1], t)
        l = l[1]
    return t


# The instructions of a piece, where in the end each operand of `ends` is, and how many places on the stack it takes:
# (instructions, (ends, places)). A step is (the values it uses, (kind, (what it works on, (what it makes, rest)))), and the kinds are those
# in `step`. nows has the values that are needed before each step and at the end, start is (value, register), test is what the piece compares
# in the end, or 0, and spill says if there are too many numbers for the registers
@backed(FILE, 'allot.straight', AS_IS)
def straight(steps, nows, start, test, ends, spill):
    t = begin(start, 0)
    l = 0
    i = 0
    frame = 0
    while type(steps) is tuple:
        p = steps[0]
        if spill:
            c = room(p[0], nows[0], most(p[1][0]), steps, t, l, frame)
            t = c[0]
            l = c[1][0]
            frame = c[1][1]
        c = step(i, p[1][0], p[1][1], nows[0], nows[1][0], t, l)
        t = c[0]
        l = c[1]
        i = i + 1
        steps = steps[1]
        nows = nows[1]
    if spill:
        c = room(nows[0], nows[0], 15, 0, t, l, frame)
        t = c[0]
        l = c[1][0]
        frame = c[1][1]
    if type(test) is tuple:
        l = compared(test, t, (l, places(nows[0], t, 0)))[0]
    return (onto(l, 0), (all_at(ends, t), frame))
