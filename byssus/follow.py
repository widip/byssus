"""Follows a program without running it, to see whether it ends. ends.py says what is looked for, and turns names into numbers and back.

A value here is ('in', path), a part of the input; ('k', constant); ('p', (a, b)); ('op', (name, (a, b))); ('unknown', n), which is the
same as itself only; ('either', (a, b)), one of the two; ('recursion', (which, (shapes, v))) and ('made', (shape, v)), see folds.py.
A path is a list of 0 and 1, the last step first. A definition is ('name', n) inside code, and n elsewhere.

What was seen so far is handed on: (steps, (gave up, (a program was given to itself, (calls, (needs, why))))).
Where this is: (room, the definitions that we are inside of). `w` is what stays the same: (codes, (1, (ring, head))) to see whether calls
to `head` get a smaller input, or (codes, (0, (bad, (known, (shape of lists, shape of numbers))))) to see what else has to end.
A reason is (n, (which, name)): a call of n, if n is not 0, for which this is the reason.

prelude/compiler/follow.chyp is made from the functions below the line, by a translator that isn't published. So they only use what the translator from
Python to Chyp knows: whole numbers, pairs, words, `if`, `while` and functions. For tables see unread.py.
"""
from __future__ import annotations

from .backed import backed
from .unread import get, put

FILE = 'prelude/compiler/follow.chyp'
AS_IS = (lambda v: v), (lambda v: v)
AFTER = 'unread'          # see make.py


# ------------------------------------------------------------ from here on also in Chyp
# how many steps may still be taken. After that nothing is known
def steps_left(m):
    return 200000 - m[0]


def has(x, l):
    while type(l) is tuple:
        if l[0] == x:
            return 1
        l = l[1]
    return 0


def add(x, l):
    if has(x, l):
        return l
    return (x, l)


def join(a, b):
    while type(a) is tuple:
        b = add(a[0], b)
        a = a[1]
    return b


def size(l):
    n = 0
    while type(l) is tuple:
        n = n + 1
        l = l[1]
    return n


# ---------- values
def part(v, i):
    if v[0] == 'p':
        return v[1][1] if i else v[1][0]
    if v[0] == 'in':
        return ('in', (i, v[1]))
    if v[0] == 'k':
        if type(v[1]) is tuple:
            if v[1][0] == 'name':
                return ('k', 0)
            return ('k', v[1][1] if i else v[1][0])
        return ('k', 0)
    if v[0] == 'either':
        return ('either', (part(v[1][0], i), part(v[1][1], i)))
    return ('op', ('snd' if i else 'fst', (v, ('k', 0))))


def at(v, path):
    if type(path) is tuple:
        return part(at(v, path[1]), path[0])
    return v


# the definition that a value is as a program, or 0
def quoted(v):
    if v[0] == 'k':
        if type(v[1]) is tuple:
            if type(v[1][1]) is tuple:
                if v[1][1][0] == 'name':
                    return v[1][1][1]
    return 0


# is the place `long` inside the place `short`, or the same?
def inside(long, short):
    while type(long) is tuple:
        if long == short:
            return 1
        long = long[1]
    return 1 if short == 0 else 0


# is x in v? An input holds all its parts
def contains(v, x):
    if v == x:
        return 1
    if v[0] == 'p':
        if contains(v[1][0], x):
            return 1
        return contains(v[1][1], x)
    if v[0] == 'in':
        if x[0] == 'in':
            return inside(x[1], v[1])
    return 0


# looks for the definitions of the ring in a value. How many steps are left, or 0 if there is one, or no step is left
def without(v, ring, left):
    if left < 2:
        return 0
    if type(v) is tuple:
        if v[0] == 'name':
            if type(v[1]) is int:
                return 0 if get(v[1], ring) else left - 1
        left = without(v[0], ring, left - 1)
        if left == 0:
            return 0
        return without(v[1], ring, left)
    return left - 1


# unknown, if no definition of the ring is in this value. Otherwise it would be run later where nobody sees it
def hidden(v, w, m):
    if type(w[1][1][0]) is int:
        return unknown(m)
    left = without(v, w[1][1][0], steps_left(m))
    if left:
        return unknown((200000 - left, m[1]))
    return give_up(m)


def number(v):
    return v[1] if type(v[1]) is int else 0


# ---------- what is known where a test is not 0: ('some', path), that the input there is not 0, ('above0', path), and ('less', (a, b))
def some(v, facts):
    if v[0] == 'in':
        path = v[1]
        while type(path) is tuple:
            facts = add(('some', path), facts)
            path = path[1]
        return add(('some', 0), facts)
    return facts


def learn_less(a, b, facts):
    facts = add(('less', (a, b)), facts)
    if a[0] == 'k':
        if number(a) < 0 or b[0] != 'in':
            return facts
        return some(b, add(('above0', b[1]), facts))
    if b[0] == 'k':
        if number(b) < 1:
            return some(a, facts)
    return facts


def learn(t, facts):
    if t[0] == 'in':
        return some(t, facts)
    if t[0] == 'op':
        a = t[1][1][0]
        b = t[1][1][1]
        if t[1][0] == 'pairp':
            return some(a, facts)
        if t[1][0] == 'lt':
            return learn_less(a, b, facts)
        if t[1][0] == 'eq':
            if a[0] == 'k':
                if a[1] != 0:
                    facts = some(b, facts)
            if b[0] == 'k':
                if b[1] != 0:
                    facts = some(a, facts)
            return facts
        if t[1][0] == 'band' or t[1][0] == 'mul':
            return learn(b, learn(a, facts))
    return facts


# ---------- does the input get smaller?
# (1, c) if v is base + c, or 0
def plus(v, base):
    c = 0
    while v != base:
        if v[0] != 'op':
            return 0
        a = v[1][1][0]
        b = v[1][1][1]
        if v[1][0] == 'add':
            if a[0] == 'k':
                a = v[1][1][1]
                b = v[1][1][0]
            if b[0] != 'k':
                return 0
            c = c + number(b)
        elif v[1][0] == 'sub':
            if b[0] != 'k':
                return 0
            c = c - number(b)
        else:
            return 0
        v = a
    return (1, c)


# 2 if the number at p goes up and stays below q, 1 if it is the same, or 0
def goes_up(new, old, q, arg, facts):
    if q[0] == 'in':
        if at(arg, q[1]) != q:
            return 0
    c = plus(new, old)
    if c == 0:
        return 0
    if c[1] == 0:
        return 1
    if 0 < c[1]:
        if has(('less', (old, q)), facts):
            return 2
    return 0


# pairs count their parts, a number is as large as without its sign
def smaller_size(new, old, p, facts):
    if has(('some', p), facts):
        if new[0] == 'in':
            return 2 if inside(new[1], p) else 0
        if new[0] == 'op':
            if new[1][0] == 'mod':
                if new[1][1][1] == old:
                    return 2
    return 0


def smaller_number(new, old, p, facts):
    if has(('above0', p), facts):
        c = plus(new, old)
        if type(c) is tuple:
            if c[1] < 0:
                return 2
        if new[0] == 'op':
            if new[1][1][0] == old:
                b = new[1][1][1]
                if b[0] == 'k':
                    if new[1][0] == 'div':
                        return 2 if 1 < number(b) else 0
                    if new[1][0] == 'shr':
                        return 2 if 0 < number(b) else 0
    return 0


# 2 if the input gets smaller, 1 if it is the same, 0 if neither is known. A way to measure it is (which, (path, q))
def compare(way, call):
    p = way[1][0]
    old = ('in', p)
    new = at(call[0], p)
    if way[0] == 3:
        return goes_up(new, old, way[1][1], call[0], call[1])
    if new == old:
        return 1
    if way[0] == 2:
        return smaller_size(new, old, p, call[1])
    return smaller_number(new, old, p, call[1])


def add_all(path, found):
    while type(path) is tuple:
        found = add(path, found)
        path = path[1]
    return add(0, found)


def leaves(v, path, found):
    if v[0] == 'p':
        return leaves(v[1][1], (1, path), leaves(v[1][0], (0, path), found))
    return add_all(path, found)


def fact_places(facts, found):
    while type(facts) is tuple:
        f = facts[0]
        if f[0] == 'less':
            if f[1][0][0] == 'in':
                found = add(f[1][0][1], found)
            if f[1][1][0] == 'in':
                found = add(f[1][1][1], found)
        else:
            found = add(f[1], found)
        facts = facts[1]
    return found


def places(calls):
    found = (0, 0)
    while type(calls) is tuple:
        found = fact_places(calls[0][1], leaves(calls[0][0], 0, found))
        calls = calls[1]
    return found


def fact_ways(facts, ways):
    while type(facts) is tuple:
        f = facts[0]
        if f[0] == 'less':
            if f[1][0][0] == 'in':
                if f[1][1][0] == 'in' or f[1][1][0] == 'k':
                    ways = add((3, (f[1][0][1], f[1][1])), ways)
        facts = facts[1]
    return ways


def all_ways(calls):
    ways = 0
    spots = places(calls)
    while type(calls) is tuple:
        ways = fact_ways(calls[0][1], ways)
        calls = calls[1]
    while type(spots) is tuple:
        ways = ((1, (spots[0], 0)), ((2, (spots[0], 0)), ways))
        spots = spots[1]
    return ways


# (1, the calls where it is only the same), if this way never gets larger, and smaller at least once. Or 0
def try_way(way, calls):
    left = 0
    helps = 0
    while type(calls) is tuple:
        s = compare(way, calls[0])
        if s == 0:
            return 0
        if s == 2:
            helps = 1
        else:
            left = (calls[0], left)
        calls = calls[1]
    return (1, left) if helps else 0


def first_way(ways, calls):
    while type(ways) is tuple:
        r = try_way(ways[0], calls)
        if type(r) is tuple:
            return r
        ways = ways[1]
    return 0


def gets_smaller(calls):
    ways = all_ways(calls)
    while type(calls) is tuple:
        r = first_way(ways, calls)
        if r == 0:
            return 0
        calls = r[1]
    return 1


# ---------- what was seen
def give_up(m):
    return (('k', 0), (m[0], (1, m[1][1])))


def unknown(m):
    return (('unknown', m[0]), (m[0] + 1, m[1]))


def blame(why, m):
    rest = m[1][1][1]
    if rest[1][1] == 0:
        return unknown((m[0], (m[1][0], (m[1][1][0], (rest[0], (rest[1][0], why))))))
    return unknown(m)


def need(path, m):
    rest = m[1][1][1]
    return (m[0], (m[1][0], (m[1][1][0], (rest[0], (add(path, rest[1][0]), rest[1][1])))))


def called(v, facts, m):
    rest = m[1][1][1]
    return unknown((m[0], (m[1][0], (m[1][1][0], (((v, facts), rest[0]), rest[1])))))


def given_to_itself(m):
    return (m[0], (m[1][0], (1, m[1][1][1])))


# ---------- the programs. Each gives (value, what was seen)
def either(yes, no, w, m):
    if yes == no:
        return (yes, m)
    if w[1][0]:
        return hidden(('p', (yes, no)), w, m)
    return (('either', (yes, no)), m)


def go(c, v, facts, stack, w, m):
    if stack[0] == 0:
        return give_up(m)
    inner = (stack[0] - 1, stack[1])
    while type(c) is tuple:
        if m[1][0]:
            return (v, m)
        if steps_left(m) < 1:
            return give_up(m)
        m = (m[0] + 1, m[1])
        a = c[1]
        if c[0] == 'seq':
            r = go(a[0], v, facts, inner, w, m)
            v = r[0]
            m = r[1]
            c = a[1]
        elif c[0] == 'if':
            r = go(a[0], v, facts, inner, w, m)
            m = r[1]
            if r[0][0] == 'k':
                c = a[1][1] if r[0][1] == 0 else a[1][0]
            else:
                x = go(a[1][0], v, learn(r[0], facts) if w[1][0] else 0, inner, w, m)
                y = go(a[1][1], v, facts, inner, w, x[1])
                return either(x[0], y[0], w, y[1])
        else:
            return step(c, v, facts, inner, w, m)
    return give_up(m)


def step(c, v, facts, stack, w, m):
    a = c[1]
    if c[0] == 'op':
        if w[1][0]:
            return op(a, v, facts, stack, w, m)
        return op_runs(a, v, stack, w, m)
    if c[0] == 'call' or c[0] == 'mcall':
        return enter(a[1], v, facts, stack, w, m)
    if c[0] == 'id':
        return (v, m)
    if c[0] == 'const':
        return (('k', a), m)
    if c[0] == 'fork':
        x = go(a[0], v, facts, stack, w, m)
        y = go(a[1], v, facts, stack, w, x[1])
        return (('p', (x[0], y[0])), y[1])
    if c[0] == 'recursion':
        if w[1][0]:
            return hidden(v, w, m)
        if a[0] == 3:
            return recursion(3, a[1], v, 0, stack, w, m)
        return (('recursion', (a[0], (a[1], v))), m)
    return give_up(m)


def enter(n, v, facts, stack, w, m):
    code = get(n, w[0])
    if w[1][0]:
        if n == w[1][1][1]:
            return called(v, facts, m)
        if code == 0:
            return hidden(v, w, m)
        if has(n, stack[1]):
            if get(n, w[1][1][0]):
                return give_up(m)                # a second recursion inside this one
            return hidden(v, w, m)               # another recursion, judged by itself
        return go(code, v, facts, (stack[0], (n, stack[1])), w, m)
    why = get(n, w[1][1][0])
    if why:
        return blame(why if why[0] else (n, why[1]), m)
    if code == 0:
        return blame((0, (3, n)), m)
    if has(n, stack[1]) == 0:
        if size(stack[1]) < 40:
            return go(code, v, facts, (stack[0], (n, stack[1])), w, m)
    return unknown(runs_places(get(n, w[1][1][1][0]), v, stack, w, m))


def op(name, v, facts, stack, w, m):
    if name == 'fst':
        return (part(v, 0), m)
    if name == 'snd':
        return (part(v, 1), m)
    if name == 'dyn':
        return (v, m)
    if name == 'pairp':
        return (('k', 1) if v[0] == 'p' else ('op', (name, (v, ('k', 0)))), m)
    a = part(v, 0)
    b = part(v, 1)
    if name == 'run' or name == 'pev':
        if a[0] != 'k':
            if contains(b, a):
                m = given_to_itself(m)
    if name == 'run':
        if quoted(a):
            return enter(quoted(a), b, facts, stack, w, m)
    if type(w[1][1][0]) is not int:
        left = without(v, w[1][1][0], steps_left(m))
        if left == 0:
            return give_up(m)                    # the program itself is handed on as a value
        m = (200000 - left, m[1])
    if name == 'ite':
        return either(part(b, 0), part(b, 1), w, m)
    return (('op', (name, (a, b))), m)


# ---------- what has to end for a program to end: the places in the input that it runs as a program, and what can't be followed
def op_runs(name, v, stack, w, m):
    if name == 'stop':
        return blame((0, (8, 0)), m)
    if name == 'run':
        return runs(part(v, 0), part(v, 1), stack, w, m)
    if name == 'checked':                        # what it gives also says whether the program stopped
        return unknown(runs(part(v, 0), part(v, 1), stack, w, m)[1])
    if name == 'ite':
        b = part(v, 1)
        return either(part(b, 0), part(b, 1), w, m)
    if name == 'fst':
        return (part(v, 0), m)
    if name == 'snd':
        return (part(v, 1), m)
    if name == 'dyn':
        return (v, m)
    if name == 'pairp':
        return (('k', 1) if v[0] == 'p' else ('op', (name, (v, ('k', 0)))), m)
    return (('op', (name, (part(v, 0), part(v, 1)))), m)


def runs_places(paths, v, stack, w, m):
    while type(paths) is tuple:
        m = runs(at(v, paths[0]), 0, stack, w, m)[1]
        paths = paths[1]
    return m


# program f gets input x. 0 is an input that nothing is known about
def runs(f, x, stack, w, m):
    if m[1][0]:
        return (f, m)
    if stack[0] == 0:
        return give_up(m)
    if f[0] == 'either':
        inner = (stack[0] - 1, stack[1])
        a = runs(f[1][0], x, inner, w, m)
        b = runs(f[1][1], x, inner, w, a[1])
        return either(a[0], b[0], w, b[1])
    if f[0] == 'in':
        m = need(f[1], m)
        if 12 < size(f[1]):
            return blame((0, (4, 0)), m)
        return unknown(m)
    if f[0] == 'recursion':
        return recursion(f[1][0], f[1][1][0], f[1][1][1], x, stack, w, m)
    if f[0] == 'k':
        if type(f[1]) is not tuple:
            return unknown(m)                    # a number or a symbol is no program, and running it stops at once
        if f[1][0] == 'name':
            return unknown(m)
    if x == 0:
        r = unknown(m)
        return runs_on(f, r[0], stack, w, r[1])
    return runs_on(f, x, stack, w, m)


def runs_on(f, x, stack, w, m):
    if quoted(f):
        return enter(quoted(f), x, 0, stack, w, m)
    if f[0] == 'op':
        inner = (stack[0] - 1, stack[1])
        a = f[1][1][0]
        b = f[1][1][1]
        if f[1][0] == 'pev':
            return runs(a, ('p', (b, x)), inner, w, m)
        if f[1][0] == 'comp':
            r = runs(a, x, inner, w, m)
            return runs(b, r[0], inner, w, r[1])
        if f[1][0] == 'strange':                 # from a box without a meaning: what is said about it says whether this ends
            return unknown(m)
    return blame((0, (5, 0)), m)


# is this one of the shapes? If it comes from outside, whoever calls has to say
def right(s, shapes, m):
    if s[0] == 'in':
        return need(s[1], m)
    if has(quoted(s), shapes):
        return m
    return blame((0, (6, 0)), m)[1]


# runs a recursion of lib/pure/ on x. It ends if x was made to its shape, and the programs that it is given end on every input.
# 1 is type.of, 2 is fold.of or recr.of, 3 is foldl, 4 is induct.program, 5 is recur.program
def recursion(which, shapes, v, x, stack, w, m):
    if x == 0:
        r = unknown(m)
        x = r[0]
        m = r[1]
    if which == 1:                               # gets the shape. It ends on every value
        r = unknown(right(v, shapes, m))
        return (('made', (v, r[0])), r[1])
    named = w[1][1][1][1]
    if which == 2:                               # shape, z, step
        return recursion_over(part(v, 0), x, (part(part(v, 1), 1), 0), shapes, stack, w, m)
    if which == 3:                               # step, s, list
        return recursion_over(('k', ('call', ('name', named[0]))), part(part(v, 1), 1), (part(v, 0), 0), shapes, stack, w, m)
    shape = ('k', ('call', ('name', named[1])))
    if which == 4:                               # ((b . step) . n)
        return recursion_over(shape, part(x, 1), (part(part(x, 0), 1), 0), shapes, stack, w, m)
    first = part(x, 0)                           # ((first . step) . (n . x))
    return recursion_over(shape, part(part(x, 1), 0), (part(first, 0), (part(first, 1), 0)), shapes, stack, w, m)


def made_to(over, shape):
    if over[0] == 'made':
        if over[1][0] == shape:
            return 1
        if quoted(shape):
            return 1 if quoted(over[1][0]) == quoted(shape) else 0
    return 0


def recursion_over(shape, over, steps, shapes, stack, w, m):
    m = right(shape, shapes, m)
    if over[0] == 'in':
        m = need(over[1], m)                     # its first half is run, so whoever calls has to say that it is made to the shape
    elif made_to(over, shape) == 0:
        return blame((0, (7, 0)), m)
    inner = (stack[0] - 1, stack[1])
    while type(steps) is tuple:
        m = runs(steps[0], 0, inner, w, m)[1]
        steps = steps[1]
    return unknown(m)


# ---------- what ends.py asks
def filled(l):
    t = 0
    while type(l) is tuple:
        t = put(l[0][0], l[0][1], t)
        l = l[1]
    return t


def ones(l):
    t = 0
    while type(l) is tuple:
        t = put(l[0], 1, t)
        l = l[1]
    return t


def start(c, n, w):
    return go(c, ('in', 0), 0, (2500, (n, 0) if n else 0), w, (1, (0, (0, (0, (0, 0))))))


def ring_ends(codes, ring, head):
    m = start(get(head, codes), head, (codes, (1, (ring, head))))[1]
    if m[1][0] or m[1][1][0]:
        return 0
    return gets_smaller(m[1][1][1][0])


# Is each call of a definition of the ring written in the ring, so that it is seen? Not if one of them gets or gives another as a value.
# No definition is known here, so none is gone into
def all_seen(codes, ring, heads):
    while type(heads) is tuple:
        r = start(get(heads[0], codes), 0, (0, (1, (ring, 0))))
        if r[1][1][0]:
            return 0
        if without(r[0], ring, steps_left(r[1])) == 0:
            return 0
        heads = heads[1]
    return 1


# those of `rest` that may still go round for ever. The others mention only definitions that don't
def still_open(codes, rest):
    these = ones(rest)
    left = 0
    while type(rest) is tuple:
        if without(get(rest[0], codes), these, 200000) == 0:
            left = (rest[0], left)
        rest = rest[1]
    return left


# `rest` without one whose calls to itself all get a smaller input, by whatever way through the ring. 1 if there is none
def less_one(codes, ring, rest):
    others = 0
    while type(rest) is tuple:
        if ring_ends(codes, ring, rest[0]):
            return join(others, rest[1])
        others = (rest[0], others)
        rest = rest[1]
    return 1


# every way round has to pass by a definition whose input gets smaller. That one of them does is not enough: another may go round without it
def all_end(codes, ring, heads):
    if all_seen(codes, ring, heads) == 0:
        return 0
    while type(heads) is tuple:
        left = still_open(codes, heads)
        if size(left) == size(heads):
            left = less_one(codes, ring, left)
        heads = left
    return 1 if heads == 0 else 0


def every_ring(codes, groups):
    if type(groups) is tuple:
        return (all_end(codes, ones(groups[0]), groups[0]), every_ring(codes, groups[1]))
    return 0


# for each ring, a list of definitions that call each other, 1 if it is known to end
@backed(FILE, 'follow.rings', AS_IS)
def rings(codes, groups):
    return every_ring(filled(codes), groups)


# for each program, 1 if it gives a program to itself
@backed(FILE, 'follow.selves', AS_IS)
def selves(codes):
    if type(codes) is tuple:
        return (start(codes[0], 0, (0, (1, (0, 0))))[1][1][1][0], selves(codes[1]))
    return 0


# what was seen, as (needs, why)
def seen(m):
    if m[1][0]:
        return (0, (0, (9, 0)))
    return m[1][1][1][1]


# what has to end for this code to end. With `run`, its result is a program, and is run on something unknown
@backed(FILE, 'follow.look', AS_IS)
def look(code, run, codes, bad, known, shapes):
    w = (filled(codes), (0, (filled(bad), (filled(known), shapes))))
    r = start(code, 0, w)
    if run:
        return seen(runs(r[0], 0, (2500, 0), w, r[1])[1])
    return seen(r[1])


# t is (bad, (known, whether something is new))
def judge(n, code, name, codes, shapes, t):
    if code == 0:
        return t
    if get(n, t[0]):
        return t
    s = seen(start(code, name, (codes, (0, (t[0], (t[1][0], shapes)))))[1])
    old = get(n, t[1][0])
    needs = join(s[0], old)
    if s[1] == 0:
        if size(needs) == size(old):
            return t
        return (t[0], (put(n, needs, t[1][0]), 1))
    return (put(n, s[1], t[0]), (put(n, needs, t[1][0]), 1))


def judge_all(left, codes, shapes, t):
    while type(left) is tuple:
        n = left[0][0]
        t = judge(n, left[0][1][1], 0, codes, shapes, judge(n, left[0][1][0], n, codes, shapes, t))
        left = left[1]
    return t


def until_nothing_is_new(defs, codes, shapes, t):
    while t[1][1]:
        t = judge_all(defs, codes, shapes, (t[0], (t[1][0], 0)))
    return t


def answers(defs, t):
    if type(defs) is tuple:
        n = defs[0][0]
        return ((n, (get(n, t[0]), get(n, t[1][0]))), answers(defs[1], t))
    return 0


def first_codes(defs):
    t = 0
    while type(defs) is tuple:
        t = put(defs[0][0], defs[0][1][0], t)
        defs = defs[1]
    return t


# defs has (n, (code, what it throws away or 0)) for each definition. The same list, with (why it is not known to end, needs)
@backed(FILE, 'follow.erasable', AS_IS)
def erasable(defs, bad, shapes):
    return answers(defs, until_nothing_is_new(defs, first_codes(defs), shapes, (filled(bad), (0, 1))))
