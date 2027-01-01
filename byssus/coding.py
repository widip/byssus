"""From a diagram to a program. loader.py turns the boxes into what is used here: each box is

    (what it is, (the wires that go in, (the wires that come out, whether it has to run although nobody uses its result)))

in the order in which they are drawn, and what it is is ('copy', 0), ('del', 0), ('const', value), ('quoted', (program, how a choice
calls it)), ('call', program), ('strange', name) for a box without a meaning, or ('prim', name). Lists end in 0.

What a wire carries is written down as ('in', which input), a part of the program that is worked out once, ('let', which), or a box and
what goes in: ('prim', (name, inputs)), ('call', (program, inputs)), ('if', (test, (yes, (no, input)))). So nothing is worked out twice, and
the program has a place only for what is used more than once.

prelude/compiler/coding.chyp is made from the functions below the line, by a translator that isn't published, as follow.py says.
"""
from __future__ import annotations

from .backed import backed
from .unread import get, put

FILE = 'prelude/compiler/coding.chyp'
AS_IS = (lambda v: v), (lambda v: v)
AFTER = 'rings'          # see make.py


# ------------------------------------------------------------ from here on also in Chyp
def seq(f, g):
    if f == ('id', 0):
        return g
    if g == ('id', 0):
        return f
    return ('seq', (f, g))


# ---------- what the wires carry. The state is (wires, (how many are worked out once, (those, the ones that have to run)))
def cheap(x):
    while x[0] == 'prim':
        if x[1][0] == 'fst' or x[1][0] == 'snd':
            x = x[1][1][0]
        else:
            return 0
    return 1 if x[0] == 'in' or x[0] == 'let' or x[0] == 'const' or x[0] == 'quoted' else 0


# the value, to be used more than once, and the state
def share(x, s):
    if cheap(x):
        return (x, s)
    n = s[1][0]
    return (('let', n), (s[0], (n + 1, (put(n, x, s[1][1][0]), s[1][1][1]))))


def carry(wire, x, s):
    return (put(wire, x, s[0]), s[1])


def has_to_run(x, s):
    return (s[0], (s[1][0], (s[1][1][0], (x, s[1][1][1]))))


def carried(l, wires):
    if type(l) is tuple:
        return (get(l[0], wires), carried(l[1], wires))
    return 0


# the wire carries this, which also has to run if `stays` says so
def one_out(wire, x, stays, s):
    if stays:
        r = share(x, s)
        return carry(wire, r[0], has_to_run(r[0], r[1]))
    return carry(wire, x, s)


# several results are a list without an end: (first, (second, third))
def many_out(l, x, s):
    while type(l[1]) is tuple:
        s = carry(l[0], ('prim', ('fst', (x, 0))), s)
        x = ('prim', ('snd', (x, 0)))
        l = l[1]
    return carry(l[0], x, s)


def called(program, args, out, stays, s):
    x = ('call', (program, args))
    if type(out) is tuple:
        if out[1] == 0:
            return one_out(out[0], x, stays, s)
        r = share(x, s)
        return many_out(out, r[0], has_to_run(r[0], r[1]) if stays else r[1])
    if stays:                                    # it gives nothing, and runs all the same
        r = share(x, s)
        return has_to_run(r[0], r[1])
    return s


def same_out(l, x, s):
    while type(l) is tuple:
        s = carry(l[0], x, s)
        l = l[1]
    return s


def is_choice(x):
    if x[0] == 'prim':
        return 1 if x[1][0] == 'ite' else 0
    return 0


def prim(name, args, out, stays, s):
    if name == 'run':
        if is_choice(args[0]):
            sides = args[0][1][1]
            r = share(args[1][0], s)
            return one_out(out[0], ('if', (sides[0], (sides[1][0], (sides[1][1][0], r[0])))), stays, r[1])
    return one_out(out[0], ('prim', (name, args)), stays, s)


def box(b, s):
    what = b[0][0]
    args = carried(b[1][0], s[0])
    out = b[1][1][0]
    if what == 'call':
        return called(b[0][1], args, out, b[1][1][1], s)
    if what == 'const' or what == 'quoted':
        return carry(out[0], b[0], s)
    if what == 'del':
        return s
    if what == 'copy' or what == 'strange':
        r = share(args[0] if what == 'copy' else ('prim', (b[0][1], args)), s)
        return same_out(out, r[0], r[1])
    return prim(b[0][1], args, out, b[1][1][1], s)


def first_state(inputs):
    s = (0, (0, (0, 0)))
    i = 0
    while type(inputs) is tuple:
        s = carry(inputs[0], ('in', i), s)
        i = i + 1
        inputs = inputs[1]
    return s


def all_boxes(boxes, s):
    while type(boxes) is tuple:
        s = box(boxes[0], s)
        boxes = boxes[1]
    return s


# ---------- which of those that are worked out once does anybody use?
def visit(x, lets, used):
    if x[0] == 'let':
        if get(x[1], used):
            return used
        return visit(get(x[1], lets), lets, put(x[1], 1, used))
    if x[0] == 'prim' or x[0] == 'call':
        return visit_all(x[1][1], lets, used)
    if x[0] == 'if':
        a = x[1][1]
        return visit(a[1][1], lets, visit(a[1][0], lets, visit(a[0], lets, visit(x[1][0], lets, used))))
    return used


def visit_all(l, lets, used):
    while type(l) is tuple:
        used = visit(l[0], lets, used)
        l = l[1]
    return used


# the numbers of those that are used, the last first, and how many
def in_use(n, used):
    l = 0
    k = 0
    i = 0
    while i < n:
        if get(i, used):
            l = (i, l)
            k = k + 1
        i = i + 1
    return (l, k)


def slots(l, k):
    t = 0
    while type(l) is tuple:
        k = k - 1
        t = put(l[0], k, t)
        l = l[1]
    return t


# ---------- the program. Its input is ((inputs . first) . second), with what is worked out once so far: `depth` of them
def times(name, n, c):
    while 0 < n:
        c = seq(c, ('op', name))
        n = n - 1
    return c


def input_part(i, depth, many):
    c = times('snd', i, times('fst', depth, ('id', 0)))
    return seq(c, ('op', 'fst')) if i + 1 < many else c


def render(x, depth, many, slot):
    a = x[1]
    if x[0] == 'in':
        return input_part(a, depth, many)
    if x[0] == 'let':
        return seq(times('fst', depth - 1 - get(a, slot), ('id', 0)), ('op', 'snd'))
    if x[0] == 'const':
        return x
    if x[0] == 'quoted':
        return ('const', a[0])
    if x[0] == 'call':
        return seq(together(a[1], depth, many, slot), a[0])
    if x[0] == 'prim':
        args = together(a[1], depth, many, slot)
        return args if a[0] == 'cons' else seq(args, ('op', a[0]))
    arg = render(a[1][1][1], depth, many, slot)
    return ('if', (render(a[0], depth, many, slot), (side(a[1][0], arg, depth, many, slot), side(a[1][1][0], arg, depth, many, slot))))


def side(f, arg, depth, many, slot):
    if f[0] == 'quoted':
        return seq(arg, f[1][1])
    return seq(('fork', (render(f, depth, many, slot), arg)), ('op', 'run'))


def together(l, depth, many, slot):
    if type(l) is tuple:
        c = render(l[0], depth, many, slot)
        if type(l[1]) is tuple:
            return ('fork', (c, together(l[1], depth, many, slot)))
        return c
    return ('const', 0)


def with_lets(l, k, lets, many, slot, c):
    while type(l) is tuple:
        k = k - 1
        c = seq(('fork', (('id', 0), render(get(l[0], lets), k, many, slot))), c)
        l = l[1]
    return c


def size(l):
    n = 0
    while type(l) is tuple:
        n = n + 1
        l = l[1]
    return n


def written(s, outputs, many):
    lets = s[1][1][0]
    results = carried(outputs, s[0])
    r = in_use(s[1][0], visit_all(results, lets, visit_all(s[1][1][1], lets, 0)))
    slot = slots(r[0], r[1])
    return with_lets(r[0], r[1], lets, many, slot, together(results, r[1], many, slot))


# the program of a diagram: its boxes, and the wires that it gets and gives
@backed(FILE, 'coding.code', AS_IS)
def code(boxes, inputs, outputs):
    return written(all_boxes(boxes, first_state(inputs)), outputs, size(inputs))


# ---------- the same, where everything runs that is drawn, to see whether it ends
def note_all(l, table):
    while type(l) is tuple:
        table = put(l[0], 1, table)
        l = l[1]
    return table


def one_noted(l, table):
    while type(l) is tuple:
        if get(l[0], table):
            return 1
        l = l[1]
    return 0


def is_one_of(name, names):
    while type(names) is tuple:
        if names[0] == name:
            return 1
        names = names[1]
    return 0


# is it a box of Chyp itself?
def has_a_meaning(name):
    if is_one_of(name, ('run', ('pev', ('comp', ('ite', ('body', ('dyn', ('cons', ('fst', ('snd', ('pairp', 0))))))))))):
        return 1
    if is_one_of(name, ('eq', ('lt', ('add', ('sub', ('mul', ('div', ('mod', ('assoc', ('stop', ('checked', 0))))))))))):
        return 1
    return is_one_of(name, ('band', ('bor', ('bxor', ('shl', ('shr', ('wrap', ('peek', ('poke', ('symsize', ('symbyte', 0)))))))))))


# a box without a meaning may do anything, so it is taken for `stop`, which doesn't count as something that ends
def what_runs(what):
    if what[0] != 'prim':
        return what
    return what if has_a_meaning(what[1]) else ('call', ('op', 'stop'))


# a box whose results nobody uses has to run
def made_to_run(b):
    return (b[0], (b[1][0], (b[1][1][0], 1)))


def all_to_run(boxes, outputs):
    back = 0
    while type(boxes) is tuple:
        back = (boxes[0], back)
        boxes = boxes[1]
    needed = note_all(outputs, 0)
    while type(back) is tuple:
        b = (what_runs(back[0][0]), back[0][1])
        if one_noted(b[1][1][0], needed):
            needed = note_all(b[1][0], needed)
        else:
            b = made_to_run(b)
        boxes = (b, boxes)
        back = back[1]
    return boxes


# the program of a diagram as `code` gives it, which also runs what the diagram erases
@backed(FILE, 'coding.whole', AS_IS)
def whole(boxes, inputs, outputs):
    return code(all_to_run(boxes, outputs), inputs, outputs)
