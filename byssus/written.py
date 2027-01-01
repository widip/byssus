"""From a program that the supercompiler made to the text of a chyp file. export.py asks.

A program is (functions, entry), as smix gives it, with its values and names said in a way that Chyp can tell apart (see `told` in export.py):

    a value       a number, ('symbol', it), ('quote', (`call` or `mcall`, name)), ('pair', (first, second)), or ('bad', name) for one that no constant stands for
    a shape       ('S', value), ('D', variable), ('P', (shape, shape))
    a function    ((its name or 0, its number), (the shape of its input, block))
    a block       (steps, the last one first; the shape of the result), and a step is (variable, what it does):
                  ('op', (which, shape)), ('call', ((0, number), shape)), ('if', (test, (block, (block, ((code, code), the shape of what they get))))

What comes out is one entry for each definition: (label, (how many inputs, (boxes, (the wire that goes out, (the wires that are made even if
nobody uses them, where it is from))))). A box is (label, (wires that go in, wires that come out)). A label is a box of byssus, or
('own', 0), ('called', (name, number)), ('then', number), ('else', number), ('quoted', label), ('value', value). Lists end in 0.

A text is the list of its characters. prelude/compiler/written.chyp is made from the functions below the line, by
a translator that isn't published. So they only use what the translator from Python to Chyp knows. For tables see unread.py.
"""
from __future__ import annotations

from .backed import backed
from .unread import get, put, stays

FILE = 'prelude/compiler/written.chyp'
AS_IS = (lambda v: v), (lambda v: v)
AFTER = 'follow'          # see make.py
OTHERS = {'stays': ('unread.stays', 2), 'symsize': ('symsize', 1), 'symbyte': ('symbyte', 2)}


def symsize(word: str) -> int:
    """How many characters a symbol has."""
    return len(word.encode()) if isinstance(word, str) else 0


def symbyte(word: str, i: int) -> int:
    return word.encode()[i]


# ------------------------------------------------------------ from here on also in Chyp
def spelled(word):
    if type(word) is tuple:              # the native program has names as characters already
        return word
    i = symsize(word)
    out = 0
    while 0 < i:
        i = i - 1
        out = (symbyte(word, i), out)
    return out


def onto(l, rest):
    while type(l) is tuple:
        rest = (l[0], rest)
        l = l[1]
    return rest


def has(x, l):
    while type(l) is tuple:
        if l[0] == x:
            return 1
        l = l[1]
    return 0


def length(l):
    n = 0
    while type(l) is tuple:
        n = n + 1
        l = l[1]
    return n


# ------------------------------------------------------------ which steps have to run
# s is (variable -> 1 if it is needed, those that are, the last one first)
def need(k, s):
    if get(k, s[0]):
        return s
    return (put(k, 1, s[0]), (k, s[1]))


def need_shape(x, s):
    while x[0] == 'P':
        s = need_shape(x[1][0], s)
        x = x[1][1]
    return need(x[1], s) if x[0] == 'D' else s


def need_all(l, s):
    while type(l) is tuple:
        s = need(l[0], s)
        l = l[1]
    return s


def need_step(what, s, ends):
    if what[0] == 'if':
        s = need_shape(what[1][0], s)
        s = need_all(outside(what[1][1][0], ends), s)
        return need_all(outside(what[1][1][1][0], ends), s)
    return need_shape(what[1][1], s)


# (the steps that have to run, the first one first: (variable, (what it does, whether it is needed)); the variables from outside)
def worked_out(block, ends):
    s = need_shape(block[1], (0, 0))
    l = block[0]
    out = 0
    made = 0
    while type(l) is tuple:
        k = l[0][0]
        used = get(k, s[0])
        if used or stays(l[0][1], ends):
            s = need_step(l[0][1], s, ends)
            out = ((k, (l[0][1], used)), out)
            made = put(k, 1, made)
        l = l[1]
    return (out, those_not(s[1], made))


def outside(block, ends):
    return worked_out(block, ends)[1]


def into(n, l):
    front = 0
    while type(l) is tuple and before_or_not(l, n):
        front = (l[0], front)
        l = l[1]
    return onto(front, (n, l))


def before_or_not(l, n):
    return 1 if l[0] < n else 0


# those that are not in the table, in order
def those_not(l, table):
    out = 0
    while type(l) is tuple:
        if get(l[0], table) == 0:
            out = into(l[0], out)
        l = l[1]
    return out


# ------------------------------------------------------------ what a branch of a choice was applied to
# (the name of the definition that a branch calls, the expression that it gets), or 0 if it is not that simple. An expression is a shape, or
# ('fst', it) or ('snd', it) of an unknown part
def comes_from(code, x):
    if code[0] == 'seq':
        x = walk(code[1][0], x)
        code = code[1][1]
    if x == 0 or code[0] != 'calls':
        return 0
    return (code[1], x)


def walk(code, x):
    if x == 0 or code[0] == 'id':
        return x
    if code[0] == 'const':
        return ('S', code[1])
    if code[0] == 'seq':
        return walk(code[1][1], walk(code[1][0], x))
    if code[0] == 'op':
        if code[1] == 'fst' or code[1] == 'snd':
            return half(x, code[1])
    return 0


def half(x, which):
    if x[0] == 'P':
        return x[1][0] if which == 'fst' else x[1][1]
    if x[0] == 'S':
        if type(x[1]) is tuple:
            if x[1][0] == 'pair':
                return ('S', x[1][1][0] if which == 'fst' else x[1][1][1])
            if x[1][0] == 'quote':
                return ('S', ('symbol', x[1][1][0]) if which == 'fst' else ('bad', x[1][1][1]))
        return ('S', 0)
    return (which, x)


# the variables in an expression, the last one first
def unknowns(x, out):
    while x[0] != 'S':
        if x[0] == 'D':
            return out if has(x[1], out) else (x[1], out)
        if x[0] == 'P':
            out = unknowns(x[1][0], out)
            x = x[1][1]
        else:
            x = x[1]
    return out


def variables(x, out):
    while x[0] == 'P':
        out = variables(x[1][0], out)
        x = x[1][1]
    return (x[1], out) if x[0] == 'D' else out


def all_in(l, others):
    while type(l) is tuple:
        if has(l[0], others) == 0:
            return 0
        l = l[1]
    return 1


def all_known(l, table):
    while type(l) is tuple:
        if get(l[0], table) == 0:
            return 0
        l = l[1]
    return 1


# ------------------------------------------------------------ drawing. d is (the next wire, (the boxes, (the wires that stay, g))), the last one
# first, and g is (number of a function -> its label, (how many have one, (their numbers, (how many choices, (the definitions that are done, (1 if
# something is erased, why it can't be written or 0)))))). A wire is a number from 1 on
def box(label, ins, d):
    return (d[0], (d[0] + 1, (((label, (ins, (d[0], 0))), d[1][0]), d[1][1])))


def with_g(g, d):
    return (d[0], (d[1][0], (d[1][1][0], g)))


def refused(why, d):
    g = d[1][1][1]
    if g[1][1][1][1][1][1]:
        return d
    return with_g((g[0], (g[1][0], (g[1][1][0], (g[1][1][1][0], (g[1][1][1][1][0], (g[1][1][1][1][1][0], why)))))), d)


def atoms(x, d):
    if type(x) is tuple:
        if x[0] == 'bad':
            return (1, refused('constant', d))
        if x[0] == 'pair':
            a = atoms(x[1][0], d)
            b = atoms(x[1][1], a[1])
            return box('cons', (a[0], (b[0], 0)), b[1])
    return box(('value', x), 0, d)


def shape(x, env, d):
    if x[0] == 'S':
        return atoms(x[1], d)
    if x[0] == 'D':
        return (get(x[1], env), d)
    a = shape(x[1][0], env, d)
    b = shape(x[1][1], env, a[1])
    return box('cons', (a[0], (b[0], 0)), b[1])


# the two halves of a shape: ((wire, wire), d)
def pair(x, env, d):
    if x[0] == 'D':
        w = get(x[1], env)
        a = box('fst', (w, 0), d)
        b = box('snd', (w, 0), a[1])
    else:
        a = shape(half(x, 'fst'), env, d)
        b = shape(half(x, 'snd'), env, a[1])
    return ((a[0], (b[0], 0)), b[1])


def pack(l, d):
    if type(l) is not tuple:
        return atoms(0, d)
    l = onto(l, 0)
    w = l[0]
    l = l[1]
    while type(l) is tuple:
        r = box('cons', (l[0], (w, 0)), d)
        w = r[0]
        d = r[1]
        l = l[1]
    return (w, d)


# variables -> their wires, taken out of the one that has them all
def unpack(l, w, env, d):
    while type(l) is tuple:
        if type(l[1]) is tuple:
            a = box('fst', (w, 0), d)
            b = box('snd', (w, 0), a[1])
            env = put(l[0], a[0], env)
            w = b[0]
            d = b[1]
        else:
            env = put(l[0], w, env)
        l = l[1]
    return (env, d)


def wires_of(l, env):
    out = 0
    while type(l) is tuple:
        out = (get(l[0], env), out)
        l = l[1]
    return onto(out, 0)


# ---------- one step: (its wire, d)
def one_input(which):
    if which == 'fst' or which == 'snd' or which == 'pairp' or which == 'body' or which == 'dyn' or which == 'stop' or which == 'symsize':
        return 1
    return 0


def operation(which, x, env, d):
    if one_input(which):
        a = shape(x, env, d)
        return box(which, (a[0], 0), refused('body', a[1]) if which == 'body' else a[1])
    if which == 'checked':
        return (1, refused('checked', d))
    if which == 'ite':
        if x[0] != 'P':
            return (1, refused('triple', d))
        a = shape(x[1][0], env, d)
        b = pair(x[1][1], env, a[1])
        return box('ite', (a[0], b[0]), b[1])
    b = pair(x, env, d)
    return box(which, b[0], b[1])


# (what the function n gets, the last one first; d)
def arguments(params, x, env, out, d):
    if params[0] == 'D':
        a = shape(x, env, d)
        return ((a[0], out), a[1])
    if params[0] == 'P':
        if x[0] == 'D':
            return (out, refused('fit', d))
        if x[0] == 'S':
            if type(x[1]) is not tuple:
                return (out, refused('fit', d))
            if x[1][0] != 'pair' and x[1][0] != 'quote':
                return (out, refused('fit', d))
        a = arguments(params[1][0], half(x, 'fst'), env, out, d)
        return arguments(params[1][1], half(x, 'snd'), env, a[0], a[1])
    return (out, d)


# the label of function n: (label, d). It gets one when it is called for the first time
def label_of(n, defs, d):
    g = d[1][1][1]
    old = get(n, g[0])
    if old:
        return (old, d)
    made = ('called', (get(n, defs)[0], g[1][0]))
    return (made, with_g((put(n, made, g[0]), (g[1][0] + 1, ((n, g[1][1][0]), g[1][1][1]))), d))


def called(n, x, defs, env, d):
    a = arguments(get(n, defs)[1][0], x, env, 0, d)
    b = label_of(n, defs, a[1])
    return box(b[0], onto(a[0], 0), b[1])


# a definition is done
def done(entry, g):
    return (g[0], (g[1][0], (g[1][1][0], (g[1][1][1][0], ((entry, g[1][1][1][1][0]), g[1][1][1][1][1])))))


# The definition for one side of a choice comes before those that it needs itself, so it leaves room for itself: ('room', label), and
# `filled` puts them there in the end
def side(label, block, source, order, e, g):
    r = unpack(order, 1, 0, (2, (0, (0, done(('room', label), g)))))
    r = block_of(block, e, r[0], r[1])
    d = r[1]
    from_ = ('branch', (source[0], (source[1], order))) if type(source) is tuple else 0
    return done((label, (1, (onto(d[1][0], 0), (r[0], (d[1][1][0], from_))))), d[1][1][1])


def choice(arg, e, env, d):
    x = arg[1][1][1][1]
    yes = comes_from(arg[1][1][1][0][0], x)
    no = comes_from(arg[1][1][1][0][1], x)
    free = both(outside(arg[1][0], e[1]), outside(arg[1][1][0], e[1]))
    order = onto(unknowns(yes[1], 0), 0) if type(yes) is tuple else 0
    fine = 1 if type(yes) is tuple and type(no) is tuple else 0
    if fine:
        fine = all_in(free, order)
    if fine:
        fine = all_known(order, env)
    if fine == 0:
        yes = 0                              # with --whole a branch also does what waits for its answer
        no = 0
        order = free
    g = d[1][1][1]
    n = g[1][1][1][0] + 1
    g = (g[0], (g[1][0], (g[1][1][0], (n, g[1][1][1][1]))))
    g = side(('then', n), arg[1][0], yes, order, e, g)
    g = side(('else', n), arg[1][1][0], no, order, e, g)
    a = shape(arg[0], env, with_g(g, d))
    b = box(('quoted', ('then', n)), 0, a[1])
    c = box(('quoted', ('else', n)), 0, b[1])
    r = box('ite', (a[0], (b[0], (c[0], 0))), c[1])
    p = pack(wires_of(order, env), r[1])
    return box('run', (r[0], (p[0], 0)), p[1])


def both(one, two):
    while type(one) is tuple:
        if has(one[0], two) == 0:
            two = into(one[0], two)
        one = one[1]
    return two


# e is (the definitions, the functions that are known to end)
def block_of(block, e, env, d):
    l = worked_out(block, e[1])[0]
    while type(l) is tuple:
        what = l[0][1][0]
        if what[0] == 'op':
            r = operation(what[1][0], what[1][1], env, d)
        elif what[0] == 'call':
            r = called(what[1][0][1], what[1][1], e[0], env, d)
        else:
            r = choice(what[1], e, env, d)
        env = put(l[0][0], r[0], env)
        d = r[1]
        if l[0][1][1] == 0:
            d = erased(r[0], d)
        l = l[1]
    return shape(block[1], env, d)


def erased(w, d):
    g = d[1][1][1]
    g = (g[0], (g[1][0], (g[1][1][0], (g[1][1][1][0], (g[1][1][1][1][0], (1, g[1][1][1][1][1][1]))))))
    return (d[0], (d[1][0], ((w, d[1][1][0]), g)))


def numbered(l, n, t):
    while type(l) is tuple:
        t = put(l[0], n, t)
        n = n + 1
        l = l[1]
    return (n, t)


def function(label, params, block, from_, e, g):
    r = numbered(onto(variables(params, 0), 0), 1, 0)
    n = r[0]
    r = block_of(block, e, r[1], (n, (0, (0, done(('room', label), g)))))
    d = r[1]
    return done((label, (n - 1, (onto(d[1][0], 0), (r[0], (d[1][1][0], from_))))), d[1][1][1])


# the entries, the first one first, each where it left room for itself
def filled(l):
    out = 0
    ready = 0
    while type(l) is tuple:
        if l[0][0] == 'room':
            out = (ready[0], out)
            ready = ready[1]
        else:
            ready = (l[0], ready)
        l = l[1]
    return out


# the entry may only call a function: then that is the main one. Its number, or -1
def main_one(entry, defs):
    steps = entry[1][0]
    if type(steps) is not tuple:
        return 0 - 1
    if type(steps[1]) is tuple:
        return 0 - 1
    if entry[1][1] != ('D', steps[0][0]) or steps[0][1][0] != 'call':
        return 0 - 1
    arg = steps[0][1][1]
    own = variables(entry[0], 0)
    if variables(arg[1], 0) != own:
        return 0 - 1
    return arg[0][1] if length(variables(get(arg[0][1], defs)[1][0], 0)) == length(own) else 0 - 1


def table_of(l):
    t = 0
    while type(l) is tuple:
        t = put(l[0][0][1], (l[0][0][0], l[0][1]), t)
        l = l[1]
    return t


def marked(l):
    t = 0
    while type(l) is tuple:
        t = put(l[0], 1, t)
        l = l[1]
    return t


def those_called(todo, e, g):
    while type(todo) is tuple:
        f = get(todo[0], e[0])
        g = function(get(todo[0], g[0]), f[1][0], f[1][1], ('call', (todo[0], (f[0], f[1][0]))), e, g)
        todo = todo[1]
    return g


def all_called(old, e, g):
    while g[1][0] != old:
        todo = since(g[1][1][0], g[1][0] - old)
        old = g[1][0]
        g = those_called(todo, e, g)
    return g


# the last n of a list that has the last one first, the first one first
def since(l, n):
    out = 0
    while 0 < n:
        out = (l[0], out)
        l = l[1]
        n = n - 1
    return out


# ((1 if something is erased that may never end, why it can't be written or 0), the definitions)
def definitions(program, ends):
    e = (table_of(program[0]), marked(ends))
    n = main_one(program[1], e[0])
    if n < 0:
        g = function(('own', 0), program[1][0], program[1][1], ('entry', 0), e, (0, (0, (0, (0, (0, (0, 0)))))))
        g = all_called(0, e, g)
    else:
        g = all_called(0, e, (put(n, ('own', 0), 0), (1, ((n, 0), (0, (0, (0, 0)))))))
    return (g[1][1][1][1][1], filled(g[1][1][1][1][0]))


# ------------------------------------------------------------ the text. Here a wire has two ends: a box for each copy is put in first
def count_uses(l, uses):
    while type(l) is tuple:
        uses = put(l[0], get(l[0], uses) + 1, uses)
        l = l[1]
    return uses


def any_in(l, table):
    while type(l) is tuple:
        if get(l[0], table):
            return 1
        l = l[1]
    return 0


# (the boxes that somebody needs, how often each wire is used)
def needed(boxes, uses):
    l = onto(boxes, 0)
    out = 0
    while type(l) is tuple:
        if any_in(l[0][1][1], uses):
            uses = count_uses(l[0][1][0], uses)
            out = (l[0], out)
        l = l[1]
    return (out, uses)


# a wire that is used n times: (where it starts, the state). The state is (the next end, (the boxes, the last one first; wire -> its free ends))
def starts(w, n, s):
    v = s[0]
    first = v
    s = (v + 1, s[1])
    if n == 0:
        return (first, (s[0], ((('del', ((v, 0), 0)), s[1][0]), s[1][1])))
    ends = 0
    while 1 < n:
        a = s[0]
        s = (a + 2, ((('copy', ((v, 0), (a, (a + 1, 0)))), s[1][0]), s[1][1]))
        ends = (a, ends)
        v = a + 1
        n = n - 1
    return (first, (s[0], (s[1][0], put(w, onto((v, ends), 0), s[1][1]))))


def start_all(l, uses, s):
    out = 0
    while type(l) is tuple:
        r = starts(l[0], get(l[0], uses), s)
        out = (r[0], out)
        s = r[1]
        l = l[1]
    return (onto(out, 0), s)


def take_ends(l, s):
    out = 0
    while type(l) is tuple:
        have = get(l[0], s[1][1])
        out = (have[0], out)
        s = (s[0], (s[1][0], put(l[0], have[1], s[1][1])))
        l = l[1]
    return (onto(out, 0), s)


def upto(n):
    out = 0
    while 0 < n:
        out = (n, out)
        n = n - 1
    return out


# a definition as (where its inputs start, (the end that it gives, its boxes)), each box with ends for its wires
def with_copies(n, boxes, result, stay):
    r = needed(boxes, marked((result, stay)))
    uses = count_uses((result, 0), 0)
    l = r[0]
    while type(l) is tuple:
        uses = count_uses(l[0][1][0], uses)
        l = l[1]
    a = start_all(upto(n), uses, (1, (0, 0)))
    s = a[1]
    l = r[0]
    while type(l) is tuple:
        b = take_ends(l[0][1][0], s)
        k = b[1][1][0]
        c = start_all(l[0][1][1], uses, (b[1][0], (0, b[1][1][1])))
        s = (c[1][0], (onto(onto(c[1][1][0], 0), ((l[0][0], (b[0], c[0])), k)), c[1][1][1]))
        l = l[1]
    b = take_ends((result, 0), s)
    return (a[0], (b[0][0], onto(b[1][1][0], 0)))


# ---------- in which row each box is drawn: as early as possible, but if less goes in than comes out, as late as possible
def highest(l, maker, rows):
    m = 0
    while type(l) is tuple:
        k = get(get(l[0], maker), rows)
        m = k if m < k else m
        l = l[1]
    return m


def lowest(l, user, rows, end):
    m = end
    while type(l) is tuple:
        k = get(l[0], user)
        if k:
            k = get(k, rows) - 1
            m = k if k < m else m
        l = l[1]
    return m


def tell_all(l, x, table):
    while type(l) is tuple:
        table = put(l[0], x, table)
        l = l[1]
    return table


# (row -> its boxes, (how many rows, end -> the box that takes it))
def in_rows(boxes):
    l = boxes
    i = 1
    maker = 0
    user = 0
    rows = 0
    end = 0
    late = 0
    while type(l) is tuple:
        m = highest(l[0][1][0], maker, rows) + 1
        rows = put(i, m, rows)
        end = m if end < m else end
        maker = tell_all(l[0][1][1], i, maker)
        user = tell_all(l[0][1][0], i, user)
        late = ((i, l[0]), late)
        i = i + 1
        l = l[1]
    out = 0
    while type(late) is tuple:
        i = late[0][0]
        b = late[0][1]
        if length(b[1][0]) < length(b[1][1]):
            rows = put(i, lowest(b[1][1], user, rows, end), rows)
        late = late[1]
    l = onto(boxes, 0)
    i = length(boxes)
    takes = 0
    while type(l) is tuple:
        m = get(i, rows)
        out = put(m, (l[0], get(m, out)), out)
        takes = tell_all(l[0][1][0], l[0], takes)
        i = i - 1
        l = l[1]
    return (out, (end, takes))


# ---------- one row. A part is ((sum of the places it takes from, how many), box)
def by_place(p, l):
    front = 0
    while type(l) is tuple and comes_later(p, l) == 0:
        front = (l[0], front)
        l = l[1]
    return onto(front, (p, l))


def comes_later(p, l):
    return 1 if p[0][0] * l[0][0][1] < l[0][0][0] * p[0][1] else 0


def sum_places(l, places):
    n = 0
    while type(l) is tuple:
        n = n + get(l[0], places)
        l = l[1]
    return n


def places_of(l):
    t = 0
    n = 1
    while type(l) is tuple:
        t = put(l[0], n, t)
        n = n + 1
        l = l[1]
    return t


def gives_one(l, table):
    return any_in(l[0][1][1][1], table)


# a constant goes after what comes before it where it is used, or else before what comes after it
def with_constant(b, parts, takes):
    user = get(b[1][1][0], takes)
    earlier = 0
    later = 0
    if type(user) is tuple:
        l = user[1][0]
        while l[0] != b[1][1][0]:
            earlier = put(l[0], 1, earlier)
            l = l[1]
        later = marked(l[1])
    front = 0
    best = 0
    found = 0
    l = parts
    while type(l) is tuple:
        if gives_one(l, earlier):
            found = 1
            best = ((l[0], front), l[1])
        elif found == 0:
            if gives_one(l, later):
                found = 2
                best = (front, l)
        front = (l[0], front)
        l = l[1]
    if found == 0:
        best = (front, 0)
    return onto(best[0], (((0, 1), b), best[1]))


# the parts of a row, from the left to the right
def row_of(ends, boxes, takes):
    places = places_of(ends)
    used = 0
    l = boxes
    while type(l) is tuple:
        used = tell_all(l[0][1][0], 1, used)
        l = l[1]
    parts = 0
    l = ends
    while type(l) is tuple:
        if get(l[0], used) == 0:
            parts = by_place(((get(l[0], places), 1), ('id', ((l[0], 0), (l[0], 0)))), parts)
        l = l[1]
    l = boxes
    while type(l) is tuple:
        if type(l[0][1][0]) is tuple:
            parts = by_place(((sum_places(l[0][1][0], places), length(l[0][1][0])), l[0]), parts)
        l = l[1]
    l = boxes
    while type(l) is tuple:
        if type(l[0][1][0]) is not tuple:
            parts = with_constant(l[0], parts, takes)
        l = l[1]
    return parts


def all_ends(parts, outs):
    out = 0
    while type(parts) is tuple:
        l = parts[0][1][1][1] if outs else parts[0][1][1][0]
        while type(l) is tuple:
            out = (l[0], out)
            l = l[1]
        parts = parts[1]
    return onto(out, 0)


# ---------- characters. In `out` the last one comes first
def say(l, out):
    while type(l) is tuple:
        out = (l[0], out)
        l = l[1]
    return out


def digits(n):
    out = 0
    if n == 0:
        return (48, 0)
    while 0 < n:
        out = (48 + n % 10, out)
        n = n // 10
    return out


def between(first, c, out):
    return out if first else (32, (c, (32, out)))


# how the ends `new` come out of `old`: the crossings, in groups that don't depend on each other
def cross(old, new, out):
    places = places_of(old)
    if same_order(new, places):
        return (0, out)
    before = 0
    n = 0
    first = 1
    while type(new) is tuple:
        most = 0
        many = 0
        group = 0
        while many == 0 or many < most:
            k = get(new[0], places) - n
            group = (k - 1, group)
            most = k if most < k else most
            many = many + 1
            new = new[1]
        n = n + many
        out = crossing(onto(group, 0), many, between(first, 42, out))
        first = 0
    return (1, out)


def same_order(l, places):
    n = 1
    while type(l) is tuple:
        if get(l[0], places) != n:
            return 0
        n = n + 1
        l = l[1]
    return 1


def crossing(group, many, out):
    if many == 1:
        return say(spelled('id'), out)
    out = say(spelled('sw'), out)
    if many == 2:
        return out
    out = say(digits(group[0]), (91, out))
    group = group[1]
    while type(group) is tuple:
        out = say(digits(group[0]), (32, (44, out)))
        group = group[1]
    return (93, out)


def with_low_lines(l):
    out = 0
    while type(l) is tuple:
        out = (95 if l[0] == 46 else l[0], out)
        l = l[1]
    return onto(out, 0)


# the name of a box or a definition, where `own` has the characters of the new name
def label_text(label, own, out):
    if type(label) is not tuple:
        return say(spelled(label), out)
    x = label[1]
    if label[0] == 'value':
        return constant(x, out)
    if label[0] == 'quoted':
        return label_text(x, own, (46, say(spelled('quote'), out)))
    if label[0] == 'def':                # a definition of the source, see proving.py
        return say(spelled(x[1]), out)
    if label[0] == 'val':
        return say(digits(x), say(spelled('val'), out))
    out = say(own, out)
    if label[0] == 'own':
        return out
    if label[0] == 'called':
        out = say(with_low_lines(spelled(x[0] if x[0] else 'made')), (95, out))
        return say(digits(x[1]), (95, out))
    return say(digits(x), say(spelled(label[0]), (95, out)))


def constant(x, out):
    if type(x) is not tuple:
        if x < 0:
            return say(digits(0 - x), (109, (46, (110, out))))
        return say(digits(x), (46, (110, out)))
    if x[0] == 'quote':
        return say(spelled(x[1][1]), (46, say(spelled('quote'), out)))
    return say(spelled(x[1]), (46, (115, out)))


def parts_text(parts, own, out):
    first = 1
    while type(parts) is tuple:
        out = label_text(parts[0][1][0], own, between(first, 42, out))
        first = 0
        parts = parts[1]
    return out


# a diagram as a term, one row of boxes after another
def term(g, own, out):
    if type(g[1][1]) is not tuple:
        return say(spelled('id'), out)
    r = in_rows(g[1][1])
    ends = g[0]
    first = 1
    i = 1
    while i <= r[1][0]:
        parts = row_of(ends, get(i, r[0]), r[1][1])
        c = cross(ends, all_ends(parts, 0), between(first, 59, out))
        out = parts_text(parts, own, between(0, 59, c[1]) if c[0] else c[1])
        ends = all_ends(parts, 1)
        first = 0
        i = i + 1
    return out


# ---------- the file
def less_text(a, b):
    while type(a) is tuple and type(b) is tuple:
        if a[0] != b[0]:
            return 1 if a[0] < b[0] else 0
        a = a[1]
        b = b[1]
    return 1 if type(b) is tuple else 0


def goes_after(l, x):
    return less_text(l[0], x)


def with_text(x, l):
    front = 0
    while type(l) is tuple and goes_after(l, x):
        front = (l[0], front)
        l = l[1]
    if type(l) is tuple:
        if l[0] == x:
            return onto(front, l)
    return onto(front, (x, l))


def for_bits(w):
    if w == 'band' or w == 'bor' or w == 'bxor' or w == 'shl' or w == 'shr' or w == 'wrap' or w == 'peek' or w == 'poke':
        return 1
    return 0


# (the constants, in the order of their names; (1 if a box is about bits, (1 if one is `stop`, (1 if one is `symsize`, 1 if one is `symbyte`))))
def looked_through(boxes, own, s):
    while type(boxes) is tuple:
        x = boxes[0][0]
        if type(x) is not tuple:
            t = s[1][1]
            t = (1 if x == 'stop' else t[0], (1 if x == 'symsize' else t[1][0], 1 if x == 'symbyte' else t[1][1]))
            s = (s[0], (1 if for_bits(x) else s[1][0], t))
        elif x[0] == 'value' or x[0] == 'quoted':
            s = (with_text(onto(label_text(x, own, 0), 0), s[0]), s[1])
        boxes = boxes[1]
    return s


def generator(name, n, out):
    out = say(name, (32, say(spelled('gen'), out)))
    out = say(digits(n), (32, (58, (32, out))))
    return (10, (49, (32, (62, (45, (32, out))))))


def line_import(name, out):
    out = (46, say(spelled('lib'), (32, say(spelled('import'), out))))
    return (10, say(spelled(name), out))


def drawn_all(found):
    out = 0
    while type(found) is tuple:
        f = found[0][1]
        out = ((found[0][0], (f[0], with_copies(f[0], f[1][0], f[1][1][0], f[1][1][1][0]))), out)
        found = found[1]
    return onto(out, 0)


# the text of the file after its first comment, for the definitions that `made_from` found and the characters of the new name
@backed(FILE, 'written.text', AS_IS)
def text(found, own):
    found = drawn_all(found)
    s = (0, (0, (0, (0, 0))))
    l = found
    while type(l) is tuple:
        s = looked_through(l[0][1][1][1][1], own, s)
        l = l[1]
    out = line_import('run', 0)
    if s[1][0]:
        out = line_import('bits', out)
    out = (10, out)
    l = s[0]
    while type(l) is tuple:
        out = generator(l[0], 0, out)
        l = l[1]
    if s[1][1][0]:
        out = generator(spelled('stop'), 1, out)
    if s[1][1][1][0]:
        out = generator(spelled('symsize'), 1, out)
    if s[1][1][1][1]:
        out = generator(spelled('symbyte'), 2, out)
    l = found
    while type(l) is tuple:
        out = generator(onto(label_text(l[0][0], own, 0), 0), l[0][1][0], out)
        l = l[1]
    out = (10, out)
    l = found
    while type(l) is tuple:
        out = label_text(l[0][0], own, (32, say(spelled('def'), out)))
        out = (10, term(l[0][1][1], own, (32, (61, (32, out)))))
        l = l[1]
    return onto(out, 0)
