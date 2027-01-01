"""Finds the proof that a specialized program does what the program it came from does, and writes it as a chyp file. cli.py asks.

Each function F of the new program stands for a call of a source definition f with a part of the input filled in. The file introduces F by
exactly that equation (F_spec), and proves that the body of F follows from it, from the definition of f and from the laws in lib/laws.chyp.
Nobody has to trust this search: it writes down steps, and Chyp checks every one of them.

The definitions of the new program come as in written.py, and labels too. Here a label may also be ('def', (number, name)) for a definition of the
source, ('arg', number) for the box that makes the input of both sides of a choice, and ('val', number) for a known pair, which gets a name.

A diagram is (the next number, (boxes, (the wires that come in, the wires that go out))), and a box (its number, (label, (wires in, wires out))).
Each wire starts in one place and ends in one, so what is used twice goes through a box `copy`. The boxes stand in the order of their numbers.
A step is (rule, the diagram after it). A rule says how its name is written, see `name_of`, with ('minus', rule) for one that is used backwards.

What the search knows is a table, `s`:  1 definitions of the source, number -> (name, (flags, (wires in, (wires out, boxes)))), where flags is
(it can call itself, (it can through choices only, it may never end)); 2 the characters of the new name; 3 the text so far, the last
character first; 4 the rules that are there; 5 the names of the rules that the source brings along; 6 the known pairs, (value, number);
7 how many; 8 the boxes that the file has to introduce, (label, how many inputs); 9 why there is no proof, or 0; 10 the definitions of the
new program, (label, (inputs, (boxes, (result, (wires that stay, origin))))); 11 the boxes that have a law for copying them, 12 for
erasing them; 13 (name, number) of each source definition.

prelude/compiler/proving.chyp is made from the functions below the line, by case-studies/python-to-chyp/make.py. So they only use what the
translator from Python to Chyp knows. For tables see unread.py.
"""
from __future__ import annotations

from typing import Any

from . import loader, runtime, written
from .backed import as_list, backed, items
from .unread import get, put

FILE = 'prelude/compiler/proving.chyp'
AS_IS = (lambda v: v), (lambda v: v)
AFTER = 'finish'          # see make.py
OTHERS = {'onto': ('written.onto', 2), 'length': ('written.length', 1), 'has': ('written.has', 2), 'marked': ('written.marked', 1), 'say': ('written.say', 2),
          'digits': ('written.digits', 1), 'spelled': ('written.spelled', 1), 'called': ('written.label_text', 3), 'copies': ('written.with_copies', 4),
          'rows': ('written.in_rows', 1), 'row': ('written.row_of', 3), 'ends': ('written.all_ends', 2), 'cross': ('written.cross', 3),
          'between': ('written.between', 3), 'texts': ('written.parts_text', 3), 'variables': ('written.variables', 2), 'draw': ('written.box', 3),
          'unpacked': ('written.unpack', 4), 'order': ('drawing.order', 2),
          'symsize': ('symsize', 1), 'symbyte': ('symbyte', 2), 'shl': ('shl', 2), 'shr': ('shr', 2), 'wrap': ('wrap', 2), 'band': ('band', 2),
          'bor': ('bor', 2), 'bxor': ('bxor', 2), 'peek': ('peek', 2), 'poke': ('poke', 2)}
onto, length, has, marked, say, digits, spelled = (written.onto, written.length, written.has, written.marked, written.say, written.digits, written.spelled)
called, copies, rows, row, ends, cross, between = (written.label_text, written.with_copies, written.in_rows, written.row_of, written.all_ends, written.cross,
                                                   written.between)
texts, variables, draw, unpacked, symsize, symbyte = (written.parts_text, written.variables, written.box, written.unpack, written.symsize, written.symbyte)
shl, shr, wrap, band, bor, bxor, peek, poke = (runtime.MORE[n] for n in ('shl', 'shr', 'wrap', 'band', 'bor', 'bxor', 'peek', 'poke'))


def order(boxes: Any, wires: Any) -> Any:
    return as_list(loader.drawing_order([(n, (items(a), items(b))) for n, (a, b) in items(boxes)], items(wires)))


# ------------------------------------------------------------ from here on also in Chyp
# ---------- lists
def first(l):
    return l[0]


def second(l):
    return l[1][0]


def third(l):
    return l[1][1][0]


def joined(a, b):
    return onto(onto(a, 0), b)


def same_text(a, b):
    while type(a) is tuple and type(b) is tuple:
        if a[0] != b[0]:
            return 0
        a = a[1]
        b = b[1]
    return 0 if type(a) is tuple or type(b) is tuple else 1


# ---------- diagrams
def boxes_of(g):
    return g[1][0]


def wires_in(g):
    return g[1][1][0]


def wires_out(g):
    return g[1][1][1]


def makers(l):
    t = 0
    while type(l) is tuple:
        w = l[0][1][1][1]
        while type(w) is tuple:
            t = put(w[0], l[0], t)
            w = w[1]
        l = l[1]
    return t


def users(l):
    t = 0
    while type(l) is tuple:
        w = l[0][1][1][0]
        while type(w) is tuple:
            t = put(w[0], l[0], t)
            w = w[1]
        l = l[1]
    return t


def renamed(l, t):
    out = 0
    while type(l) is tuple:
        w = get(l[0], t)
        out = (w if w else l[0], out)
        l = l[1]
    return onto(out, 0)


# without the boxes `gone`, with the boxes `new` as (label, (in, out)) at the end, and with other names for some wires
def changed(g, gone, new, names):
    l = boxes_of(g)
    drop = marked(gone)
    out = 0
    while type(l) is tuple:
        b = l[0]
        if get(b[0], drop) == 0:
            if type(names) is tuple:
                b = (b[0], (b[1][0], (other_names(b[1][1][0], names), b[1][1][1])))
            out = (b, out)
        l = l[1]
    n = g[0]
    while type(new) is tuple:
        out = ((n, (new[0][0], (other_names(new[0][1][0], names), new[0][1][1]))), out)
        n = n + 1
        new = new[1]
    return (n, (onto(out, 0), (wires_in(g), other_names(wires_out(g), names))))


# names is a list of (old, new)
def other_names(l, names):
    if type(names) is not tuple:
        return l
    out = 0
    while type(l) is tuple:
        w = l[0]
        k = names
        while type(k) is tuple:
            if k[0][0] == w:
                w = k[0][1]
                k = 0
            else:
                k = k[1]
        out = (w, out)
        l = l[1]
    return onto(out, 0)


def pairs(a, b, out):
    while type(a) is tuple:
        out = ((a[0], b[0]), out)
        a = a[1]
        b = b[1]
    return out


# one box, with n inputs and k outputs, as a diagram
def alone(label, n, k):
    a = numbers(1, n)
    b = numbers(n + 1, k)
    return (n + k + 2, (((n + k + 1, (label, (a, b))), 0), (a, b)))


def numbers(i, n):
    out = 0
    while 0 < n:
        n = n - 1
        out = (i + n, out)
    return out


# a diagram from (label, (in, out)) where a wire may be used any number of times
def linear(count, boxes, result):
    c = copies(count, boxes, result, 0)
    return from_boxes(c[0], (c[1][0], 0), c[1][1])


def from_boxes(ins, outs, l):
    n = 1 + highest(ins, 0)
    k = l
    while type(k) is tuple:
        n = 1 + highest(k[0][1][1], n)
        k = k[1]
    out = 0
    while type(l) is tuple:
        out = ((n, l[0]), out)
        n = n + 1
        l = l[1]
    return (n, (onto(out, 0), (ins, outs)))


def highest(l, n):
    while type(l) is tuple:
        n = l[0] if n < l[0] else n
        l = l[1]
    return n


# the box b is replaced by a diagram, given as (in, (out, boxes))
def opened(g, b, inside):
    n = g[0]
    t = 0
    l = inside[0]
    w = b[1][1][0]
    while type(l) is tuple:
        t = put(l[0], w[0], t)
        l = l[1]
        w = w[1]
    l = inside[1][1]
    out = 0
    while type(l) is tuple:
        w = l[0][1][1]
        while type(w) is tuple:
            t = put(w[0], n, t)
            n = n + 1
            w = w[1]
        l = l[1]
    l = inside[1][1]
    while type(l) is tuple:
        out = ((l[0][0], (renamed(l[0][1][0], t), renamed(l[0][1][1], t))), out)
        l = l[1]
    return changed((n, g[1]), (b[0], 0), onto(out, 0), pairs(b[1][1][1], renamed(inside[1][0], t), 0))


def parts_of(g):
    l = boxes_of(g)
    out = 0
    while type(l) is tuple:
        out = (l[0][1], out)
        l = l[1]
    return (wires_in(g), (wires_out(g), onto(out, 0)))


# ---------- are two diagrams the same? Both are walked in the same way, from the wires at the border
# (the numbers of the wires that the walk starts from and then what was seen, the last box first; box -> 1 if it was seen)
def walked(todo, m, u, seen):
    r = in_numbers(todo, 0, 1)
    number = r[1][0]
    n = r[1][1]
    out = ((0, r[0]), 0)
    back = 0
    while type(todo) is tuple or type(back) is tuple:
        if type(todo) is not tuple:
            todo = onto(back, 0)
            back = 0
        w = todo[0]
        todo = todo[1]
        two = (get(w, m), (get(w, u), 0))
        while type(two) is tuple:
            b = two[0]
            if type(b) is tuple:
                if get(b[0], seen) == 0:
                    seen = put(b[0], 1, seen)
                    l = joined(b[1][1][0], b[1][1][1])
                    back = onto(l, back)
                    r = in_numbers(l, number, n)
                    number = r[1][0]
                    n = r[1][1]
                    out = ((b[1][0], r[0]), out)
            two = two[1]
    return (out, seen)


def in_numbers(l, number, n):
    out = 0
    while type(l) is tuple:
        if get(l[0], number) == 0:
            number = put(l[0], n, number)
            n = n + 1
        out = (get(l[0], number), out)
        l = l[1]
    return (out, (number, n))


def not_seen(l, seen):
    out = 0
    while type(l) is tuple:
        if get(l[0][0], seen) == 0:
            out = (l[0], out)
        l = l[1]
    return onto(out, 0)


def same(g, h):
    if length(boxes_of(g)) != length(boxes_of(h)):
        return 0
    if length(wires_in(g)) != length(wires_in(h)):
        return 0
    m = makers(boxes_of(g))
    u = users(boxes_of(g))
    k = makers(boxes_of(h))
    v = users(boxes_of(h))
    a = walked(joined(wires_out(g), wires_in(g)), m, u, 0)
    b = walked(joined(wires_out(h), wires_in(h)), k, v, 0)
    if a[0] != b[0]:
        return 0
    return same_rest(not_seen(boxes_of(g), a[1]), not_seen(boxes_of(h), b[1]), (m, u), (k, v))


# what no wire joins to the border, one connected part after another
def same_rest(l, r, a, b):
    while type(l) is tuple:
        x = walked(joined(l[0][1][1][0], l[0][1][1][1]), a[0], a[1], 0)
        q = r
        found = 0
        while type(q) is tuple:
            y = 0
            if q[0][1][0] == l[0][1][0]:
                y = walked(joined(q[0][1][1][0], q[0][1][1][1]), b[0], b[1], 0)
                if y[0] == x[0]:
                    found = (q[0][0], y[1])
            q = 0 if type(found) is tuple else q[1]
        if type(found) is not tuple:
            return 0
        l = not_seen(l, put(l[0][0], 1, x[1]))               # a box without wires is not seen on a walk
        r = not_seen(r, put(found[0], 1, found[1]))
    return 1


# ---------- text. `own` is the new name, and in `out` the last character comes first
def in_order(g):
    l = boxes_of(g)
    t = 0
    k = 0
    while type(l) is tuple:
        t = put(l[0][0], l[0][1], t)
        k = ((l[0][0], l[0][1][1]), k)
        l = l[1]
    l = order(onto(k, 0), wires_in(g))
    k = 0
    while type(l) is tuple:
        k = (get(l[0], t), k)
        l = l[1]
    return onto(k, 0)


def term(g, own, out):
    now = wires_in(g)
    begun = 0
    if type(boxes_of(g)) is tuple:
        r = rows(in_order(g))
        i = 1
        while i <= r[1][0]:
            parts = row(now, get(i, r[0]), r[1][1])
            c = cross(now, ends(parts, 0), between(0, 59, out) if begun else out)
            out = texts(parts, own, between(0, 59, c[1]) if c[0] else c[1])
            now = ends(parts, 1)
            begun = 1
            i = i + 1
    elif type(now) is not tuple:
        return (48, say(spelled('id'), out))
    c = cross(now, wires_out(g), between(0, 59, out) if begun else out)
    if c[0]:
        return c[1]
    if begun:
        return out
    while type(now) is tuple:
        out = say(spelled('id'), out)
        now = now[1]
        if type(now) is tuple:
            out = between(0, 42, out)
    return out


def words(l, c, out):
    begun = 0
    while type(l) is tuple:
        out = say(spelled(l[0]), (c, out) if begun else out)
        begun = 1
        l = l[1]
    return out


# the name of a rule: ('law', words), ('spec', label), ('def', label), ('dup', label), ('drop', label), ('quoted', label) for running a quoted definition, ('taken', label)
# for that and opening it, ('true', label), ('fact', (box, labels)), ('choose', number)
def name_of(k, own, out):
    what = k[0]
    x = k[1]
    if what == 'minus':
        return name_of(x, own, (45, out))
    if what == 'law':
        return words(x, 95, out)
    if what == 'spec':
        if x[0] == 'quoted':
            out = called(x[1], own, (95, say(spelled('quote'), out)))
        else:
            out = called(x, own, out)
        return say(spelled('spec'), (95, out))
    if what == 'def':
        return say(spelled('def'), (95, called(x, own, out)))
    if what == 'dup' or what == 'drop' or what == 'true':
        return called(x, own, (95, say(spelled(what), out)))
    if what == 'quoted' or what == 'taken':
        out = called(x, own, (95, say(spelled('quote'), (95, say(spelled('run'), out)))))
        return say(spelled('def'), (95, out)) if what == 'taken' else out
    if what == 'choose':
        return called(('then', x), own, (95, say(spelled('choose'), out)))
    out = say(spelled(x[0]), out)
    x = x[1]
    while type(x) is tuple:
        out = called(x[0], own, (95, out))
        x = x[1]
    return out


# is it a rule that only erases?
def erases(k):
    if k[0] == 'drop':
        return 1
    if k[0] == 'law':
        if k[1][0] == 'del':
            return 1
        if k[1][0] == 'copy':
            return 1 if second(k[1]) == 'del' else 0
    return 0


# how many rewrites it takes at most to erase all that nobody uses
def erased(g):
    m = makers(boxes_of(g))
    l = boxes_of(g)
    dead = 0
    todo = 0
    while type(l) is tuple:
        if l[0][1][0] == 'del':
            dead = put(first(l[0][1][1][0]), 1, dead)
            todo = (first(l[0][1][1][0]), todo)
        l = l[1]
    seen = 0
    n = 0
    while type(todo) is tuple:
        b = get(todo[0], m)
        todo = todo[1]
        if type(b) is tuple:
            if get(b[0], seen) == 0:
                seen = put(b[0], 1, seen)
                n = n + 1
            if all_dead(b[1][1][1], dead):
                l = b[1][1][0]
                while type(l) is tuple:
                    if get(l[0], dead) == 0:
                        dead = put(l[0], 1, dead)
                        todo = (l[0], todo)
                    l = l[1]
    return n


def all_dead(l, dead):
    while type(l) is tuple:
        if get(l[0], dead) == 0:
            return 0
        l = l[1]
    return 1


def line(g, k, own, indent, out):
    out = (32, (61, onto(indent, (10, out))))
    return name_of(k, own, (32, say(spelled('by'), (32, term(g, own, out)))))


# steps, the first one first. Boxes that are erased one right after the other are erased in one step, by chyp's own `simp`. It stops
# after 255 rewrites, and doesn't say so
def lines(steps, own, indent, out):
    run = 0
    while type(steps) is tuple:
        if erases(steps[0][0]):
            run = (steps[0], run)
        else:
            out = line(steps[0][1], steps[0][0], own, indent, together(onto(run, 0), own, indent, out))
            run = 0
        steps = steps[1]
    return together(onto(run, 0), own, indent, out)


def together(run, own, indent, out):
    while type(run) is tuple:
        if type(run[1]) is tuple:
            if erased(run[0][1]) + 1 <= 250:
                return simplified(run, own, indent, out)
        out = line(run[0][1], run[0][0], own, indent, out)
        run = run[1]
    return out


def simplified(run, own, indent, out):
    names = 0
    g = 0
    while type(run) is tuple:
        g = run[0][1]
        names = names if has(run[0][0], names) else (run[0][0], names)
        run = run[1]
    out = term(g, own, (32, (61, onto(indent, (10, out)))))
    out = (40, say(spelled('simp'), (32, say(spelled('by'), (32, out)))))
    out = say(spelled('nobound'), (43, (32, (44, say(spelled('nodefs'), (43, out))))))
    names = onto(names, 0)
    while type(names) is tuple:
        out = name_of(names[0], own, (32, (44, out)))
        names = names[1]
    return (41, out)


# ---------- what the file has to introduce
def refused(why, s):
    return s if get(9, s) else put(9, why, s)


# is there a rule of this name already? If not, there is one now: (1 if it was there, s)
def known_rule(k, s):
    if has(k, get(4, s)):
        return (1, s)
    s = put(4, (k, get(4, s)), s)
    l = get(5, s)
    if type(l) is tuple:
        name = onto(name_of(k, get(2, s), 0), 0)
        while type(l) is tuple:
            if same_text(l[0], name):
                return (1, s)
            l = l[1]
    return (0, s)


def introduced(l, s):
    while type(l) is tuple:
        x = l[0][1][0]
        if type(x) is tuple:
            if x[0] != 'def' and x[0] != 'val':
                x = (x, length(l[0][1][1][0]))
                if has(x, get(8, s)) == 0:
                    s = put(8, (x, get(8, s)), s)
        l = l[1]
    return s


def in_file(g, s):
    return introduced(boxes_of(g), s)


def equation(kind, k, left, right, s):
    s = in_file(right, in_file(left, s))
    own = get(2, s)
    out = name_of(k, own, (32, say(spelled(kind), (10, get(3, s)))))
    out = term(left, own, (32, (58, (32, out))))
    return put(3, term(right, own, (32, (61, (32, out)))), s)


# a rule that is only stated. `byssus check` tests it
def stated(k, left, right, s):
    r = known_rule(k, s)
    return r[1] if r[0] else equation('rule', k, left, right, r[1])


def all_introduced(steps, s):
    while type(steps) is tuple:
        s = in_file(steps[0][1], s)
        steps = steps[1]
    return s


# a rule with a proof. The steps come with the first one first
def lemma(k, start, steps, s):
    s = all_introduced(steps, in_file(start, s))
    own = get(2, s)
    out = name_of(k, own, (32, say(spelled('rewrite'), (10, get(3, s)))))
    out = term(start, own, (32, (32, (10, (58, (32, out))))))
    return put(3, lines(steps, own, (32, (32, 0)), out), s)


# ---------- constants
def number_of(name, s):
    l = get(13, s)
    while type(l) is tuple:
        if l[0][0] == name:
            return l[0][1]
        l = l[1]
    return 0


# the value of a constant, as (1, value), or 0
def meant(label, s):
    if type(label) is not tuple:
        return 0
    if label[0] == 'value':
        return (1, label[1])
    if label[0] == 'val':
        l = get(6, s)
        while l[0][1] != label[1]:
            l = l[1]
        return (1, l[0][0])
    if label[0] == 'quoted':
        if label[1][0] == 'def':
            return (1, ('quote', ('call', label[1][1][1])))
    return 0


# (the box for a value, s). A pair gets a name
def box_for(v, s):
    if type(v) is not tuple:
        return (('value', v), s)
    if v[0] == 'quote':
        n = number_of(v[1][1], s)
        return (('quoted', ('def', (n, v[1][1]))), s if n else refused('constant', s))
    if v[0] == 'bad':
        return (('value', 0), refused('constant', s))
    if v[0] != 'pair':
        return (('value', v), s)
    v = plain(v)
    l = get(6, s)
    while type(l) is tuple:
        if l[0][0] == v:
            return (('val', l[0][1]), s)
        l = l[1]
    a = box_for(v[1][0], s)
    b = box_for(v[1][1], a[1])
    s = b[1]
    n = get(7, s) + 1
    r = known_rule(('def', ('val', n)), s)
    while r[0]:                                # the source has a name like this
        n = n + 1
        r = known_rule(('def', ('val', n)), s)
    x = ('val', n)
    whole = made_of(a[0], b[0])
    s = in_file(whole, put(7, n, put(6, ((v, n), get(6, s)), r[1])))
    out = called(x, get(2, s), (32, say(spelled('def'), (10, get(3, s)))))
    return (x, put(3, term(whole, get(2, s), (32, (61, (32, out)))), s))


# a program is the same whether it may call itself or not
def plain(v):
    if type(v) is tuple:
        if v[0] == 'pair':
            return ('pair', (plain(v[1][0]), plain(v[1][1])))
        if v[0] == 'quote':
            return ('quote', ('call', v[1][1]))
    return v


def made_of(a, b):
    return from_boxes(0, (3, 0), ((a, (0, (1, 0))), ((b, (0, (2, 0))), (('cons', ((1, (2, 0)), (3, 0))), 0))))


def as_number(v):
    return 0 if type(v) is tuple else v


# what a box gives on known values, as (1, value), or 0
def worked_out(op, a, b):
    if op == 'eq':
        return (1, 1 if plain(a) == plain(b) else 0)
    if op == 'assoc':
        return (1, looked_up(plain(a), b))
    if op == 'symsize':
        return (1, symsize(a[1]) if type(a) is tuple and a[0] == 'symbol' else 0)
    if op == 'pairp':
        return (1, 0) if type(a) is not tuple or a[0] == 'symbol' else (1, 1)
    if op == 'fst' or op == 'snd':
        return (1, 0) if type(a) is not tuple or a[0] == 'symbol' else 0
    x = as_number(a)
    y = as_number(b)
    if op == 'symbyte':
        if type(a) is not tuple or a[0] != 'symbol':
            return (1, 0)
        return (1, symbyte(a[1], y)) if 0 <= y and y < symsize(a[1]) else (1, 0)
    if op == 'lt':
        return (1, 1 if x < y else 0)
    if op == 'add':
        return (1, x + y)
    if op == 'sub':
        return (1, x - y)
    if op == 'mul':
        return (1, x * y)
    if op == 'div':
        return (1, x // y if y else 0)
    if op == 'mod':
        return (1, x % y if y else 0)
    if op == 'band':
        return (1, band(x, y))
    if op == 'bor':
        return (1, bor(x, y))
    if op == 'bxor':
        return (1, bxor(x, y))
    if op == 'shl':
        return (1, shl(x, y))
    if op == 'shr':
        return (1, shr(x, y))
    if op == 'wrap':
        return (1, wrap(x, y))
    if has_quote(a) or has_quote(b):
        return 0
    if op == 'peek':
        return (1, peek(untold(a), untold(b)))
    if op == 'poke':
        return (1, told(poke(untold(a), untold(b))))
    return (1, 0) if op == 'body' else 0


def has_quote(v):
    if type(v) is tuple:
        if v[0] == 'pair':
            return 1 if has_quote(v[1][0]) else has_quote(v[1][1])
        return 0 if v[0] == 'symbol' else 1
    return 0


# a value as the program itself has it, and back
def untold(v):
    if type(v) is tuple:
        return (untold(v[1][0]), untold(v[1][1])) if v[0] == 'pair' else v[1]
    return v


def told(v):
    if type(v) is tuple:
        return ('pair', (told(v[0]), told(v[1])))
    return ('symbol', v) if is_word(v) else v


def looked_up(key, l):
    while type(l) is tuple and l[0] == 'pair':
        e = l[1][0]
        if type(e) is tuple and e[0] == 'pair':
            if plain(e[1][0]) == key:
                return e[1][1]
        l = l[1][1]
    return 0


# ---------- the definitions
def source(n, s):
    return get(n, get(1, s))


def recurs(n, s):
    return source(n, s)[1][0][0]


def recurs_by_choice(n, s):
    return source(n, s)[1][0][1][0]


def inside_of(n, s):
    return source(n, s)[1][1]


def inputs_of(n, s):
    return length(inside_of(n, s)[0])


def is_new(label):
    if type(label) is not tuple:
        return 0
    return 1 if label[0] == 'own' or label[0] == 'called' or label[0] == 'then' or label[0] == 'else' else 0


def new_one(label, s):
    l = get(10, s)
    while l[0][0] != label:
        l = l[1]
    return l[0][1]


def origin_of(label, s):
    return new_one(label, s)[1][1][1][1]


# an expression, see written.py, where env has the wires of its variables: (its wire, (d, s))
def drawn(e, env, d, s):
    if e[0] == 'S':
        b = box_for(e[1], s)
        r = draw(b[0], 0, d)
        return (r[0], (r[1], b[1]))
    if e[0] == 'D':
        return (get(e[1], env), (d, s))
    if e[0] == 'P':
        a = drawn(e[1][0], env, d, s)
        b = drawn(e[1][1], env, a[1][0], a[1][1])
        r = draw('cons', (a[0], (b[0], 0)), b[1][0])
        return (r[0], (r[1], b[1][1]))
    a = drawn(e[1], env, d, s)
    r = draw(e[0], (a[0], 0), a[1][0])
    return (r[0], (r[1], a[1][1]))


def half(e, which):
    if e[0] == 'P':
        return e[1][0] if which == 'fst' else e[1][1]
    if e[0] == 'S':
        if type(e[1]) is tuple:
            if e[1][0] == 'pair':
                return ('S', e[1][1][0] if which == 'fst' else e[1][1][1])
        return ('S', 0)
    return (which, e)


# a call of the source definition n with this input, for a new function whose inputs are the variables in it: (diagram, s)
def source_call(n, e, count, env, s):
    k = inputs_of(n, s)
    d = (count + 1, (0, (0, 0)))
    args = 0
    while 1 < k:
        r = drawn(half(e, 'fst'), env, d, s)
        args = (r[0], args)
        d = r[1][0]
        s = r[1][1]
        e = half(e, 'snd')
        k = k - 1
    r = drawn(e, env, d, s)
    return packed(n, onto((r[0], args), 0), count, r[1][0], r[1][1])


# the outputs of the source definition as one: (diagram, s)
def packed(n, args, count, d, s):
    k = length(inside_of(n, s)[1][0])
    outs = numbers(d[0], k)
    d = (d[0] + k, (((('def', (n, source(n, s)[0])), (args, outs)), d[1][0]), d[1][1]))
    l = onto(outs, 0)
    w = l[0]
    l = l[1]
    while type(l) is tuple:
        r = draw('cons', (l[0], (w, 0)), d)
        w = r[0]
        d = r[1]
        l = l[1]
    return (linear(count, onto(d[1][0], 0), w), s)


# the box that makes the input of a branch out of the wires that it was given: (diagram, s)
def argument(e, wires, s):
    r = unpacked(wires, 1, 0, (2, (0, (0, 0))))
    r = drawn(e, r[0], r[1], s)
    return (linear(1, onto(r[1][0][1][0], 0), r[0]), r[1][1])


# what is said of a new function: F_spec
def meaning(label, s):
    o = origin_of(label, s)
    if o[0] == 'call':
        x = o[1][1][1]
        l = onto(variables(x, 0), 0)
        count = length(l)
        return source_call(number_of(o[1][1][0], s), x, count, places(l), s)
    n = number_of(o[1][0], s)
    b = (('arg', label[1]), ((1, 0), (2, 0)))
    return (from_boxes((1, 0), (3, 0), (b, ((('def', (n, o[1][0])), ((2, 0), (3, 0))), 0))), s)


def places(l):
    t = 0
    n = 1
    while type(l) is tuple:
        t = put(l[0], n, t)
        n = n + 1
        l = l[1]
    return t


# running a quoted definition, and what it is
def run_quoted(x):
    return from_boxes((1, 0), (3, 0), ((('quoted', x), (0, (2, 0))), (('run', ((2, (1, 0)), (3, 0))), 0)))


def runs_as(x, s):
    k = inputs_of(x[1][0], s) if x[0] == 'def' else 1
    if k < 2:
        return alone(x, 1, 1)
    r = unpacked(numbers(1, k), 1, 0, (2, (0, (0, 0))))
    args = 0
    l = numbers(1, k)
    while type(l) is tuple:
        args = (get(l[0], r[0]), args)
        l = l[1]
    b = draw(x, onto(args, 0), r[1])
    return linear(1, onto(b[1][1][0], 0), b[0])


def with_run_rule(x, s):
    return stated(('quoted', x), run_quoted(x), runs_as(x, s), s)


# (the diagram, s): the quoted definition, run and opened
def with_open_rule(x, s):
    s = with_run_rule(x, s)
    a = runs_as(x, s)
    l = boxes_of(a)
    while l[0][1][0] != x:
        l = l[1]
    b = opened(a, l[0], inside_of(x[1][0], s))
    r = known_rule(('taken', x), s)
    s = r[1]
    if r[0] == 0:
        s = lemma(('taken', x), run_quoted(x), ((('quoted', x), a), ((('def', x), b), 0)), s)
    return (b, s)


def quoted_program(a, b):
    return from_boxes(0, (3, 0), ((('quoted', a), (0, (1, 0))), ((('quoted', b), (0, (2, 0))), (('comp', ((1, (2, 0)), (3, 0))), 0))))


# the rules about one new function
def introduce(f, s):
    label = f[0]
    o = origin_of(label, s)
    if type(o) is not tuple:
        return refused('origin', s)
    if get(9, s):
        return s
    if number_of(o[1][1][0] if o[0] == 'call' else o[1][0], s) == 0:
        return refused('origin', s)
    r = meaning(label, s)
    left = alone(label, f[1][0], 1)
    if o[0] == 'call':
        return stated(('spec', label), left, r[0], r[1])
    n = number_of(o[1][0], s)
    x = ('def', (n, o[1][0]))
    if inputs_of(n, s) != 1:
        return refused('origin', s)
    a = ('arg', label[1])
    e = argument(o[1][1][0], o[1][1][1], r[1])
    s = stated(('def', a), alone(a, 1, 1), e[0], e[1])
    program = quoted_program(a, x)
    s = stated(('spec', ('quoted', label)), alone(('quoted', label), 0, 1), program, s)
    s = with_run_rule(x, with_run_rule(a, with_run_rule(label, s)))
    p = (('quoted', a), (0, (2, 0)))
    q = (('quoted', x), (0, (3, 0)))
    step3 = (p, (q, ((('comp', ((2, (3, 0)), (4, 0))), (('run', ((4, (1, 0)), (5, 0))), 0)))))
    step4 = (p, (q, ((('run', ((2, (1, 0)), (4, 0))), (('run', ((3, (4, 0)), (5, 0))), 0)))))
    step5 = (q, ((a, ((1, 0), (4, 0))), (('run', ((3, (4, 0)), (5, 0))), 0)))
    steps = ((('law', ('run', ('comp', 0))), from_boxes((1, 0), (5, 0), step4)), ((('quoted', a), from_boxes((1, 0), (5, 0), step5)), ((('quoted', x), r[0]), 0)))
    steps = ((('minus', ('quoted', label)), run_quoted(label)), ((('spec', ('quoted', label)), from_boxes((1, 0), (5, 0), step3)), steps))
    s = known_rule(('spec', label), s)[1]
    return lemma(('spec', label), left, steps, s)


# choosing between two new branches is choosing between the source branches
def chosen_right(n, s):
    o = origin_of(('then', n), s)
    p = origin_of(('else', n), s)
    x = ('quoted', ('arg', n))
    y = ('quoted', ('def', (number_of(o[1][0], s), o[1][0])))
    z = ('quoted', ('def', (number_of(p[1][0], s), p[1][0])))
    l = (('ite', ((1, (3, (4, 0))), (5, 0))), (('comp', ((2, (5, 0)), (6, 0))), 0))
    return from_boxes((1, 0), (6, 0), ((x, (0, (2, 0))), ((y, (0, (3, 0))), ((z, (0, (4, 0))), l))))


def choice_lemma(n, s):
    o = origin_of(('then', n), s)
    p = origin_of(('else', n), s)
    if type(o) is not tuple or type(p) is not tuple:
        return refused('origin', s)
    if o[1][1] != p[1][1]:
        return refused('origin', s)
    a = ('quoted', ('arg', n))
    s = with_copy_rule(a, 0, s)
    y = (('quoted', ('def', (number_of(o[1][0], s), o[1][0]))), (0, (4, 0)))
    z = (('quoted', ('def', (number_of(p[1][0], s), p[1][0]))), (0, (7, 0)))
    yes = ('quoted', ('then', n))
    no = ('quoted', ('else', n))
    last = (('ite', ((1, (2, (3, 0))), (9, 0))), 0)
    start = from_boxes((1, 0), (9, 0), ((yes, (0, (2, 0))), ((no, (0, (3, 0))), last)))
    one = (('comp', ((5, (4, 0)), (2, 0))), 0)
    two = (('comp', ((6, (7, 0)), (3, 0))), last)
    step1 = ((a, (0, (5, 0))), (y, joined(one, ((no, (0, (3, 0))), last))))
    step2 = ((a, (0, (5, 0))), (y, joined(one, ((a, (0, (6, 0))), (z, two)))))
    step3 = ((a, (0, (8, 0))), ((('copy', ((8, 0), (5, (6, 0)))), (y, joined(one, (z, two))))))
    copied = ('minus', copy_rule(a, s))
    steps = ((copied, from_boxes((1, 0), (9, 0), step3)), ((('minus', ('law', ('comp', ('ite', 0)))), chosen_right(n, s)), 0))
    steps = ((('spec', yes), from_boxes((1, 0), (9, 0), step1)), ((('spec', no), from_boxes((1, 0), (9, 0), step2)), steps))
    s = known_rule(('choose', n), s)[1]
    return lemma(('choose', n), start, steps, s)


# ---------- copying and erasing a box
def law_word(label):
    return ('assoc', ('op', 0)) if label == 'assoc' else (label, 0)


def copy_rule(label, s):
    if type(label) is not tuple:
        if has(label, get(11, s)):
            return ('law', ('copy', law_word(label)))
    return ('dup', label)


def with_copy_rule(label, n, s):
    k = copy_rule(label, s)
    if k[0] == 'law':
        return s
    return stated(k, copied_left(label, n), copied_right(label, n), s)


def copied_left(label, n):
    a = numbers(1, n)
    return from_boxes(a, (n + 2, (n + 3, 0)), ((label, (a, (n + 1, 0))), (('copy', ((n + 1, 0), (n + 2, (n + 3, 0)))), 0)))


def copied_right(label, n):
    a = numbers(1, n)
    l = twice(label, a, n + 1, n + 2, n + 3)
    return from_boxes(a, (n + 1, (n + 2, 0)), l)


# two boxes for one that is copied, and a copy for each of its inputs. The new wires begin with w
def twice(label, ins, x, y, w):
    out = 0
    a = 0
    b = 0
    while type(ins) is tuple:
        out = (('copy', ((ins[0], 0), (w, (w + 1, 0)))), out)
        a = (w, a)
        b = (w + 1, b)
        w = w + 2
        ins = ins[1]
    return onto(out, ((label, (onto(a, 0), (x, 0))), ((label, (onto(b, 0), (y, 0))), 0)))


def dels(l):
    out = 0
    while type(l) is tuple:
        out = (('del', ((l[0], 0), 0)), out)
        l = l[1]
    return onto(out, 0)


def drop_rule(label, s):
    if type(label) is not tuple:
        if has(label, get(12, s)):
            return ('law', ('del', law_word(label)))
    return ('drop', label)


def with_drop_rule(label, n, s):
    k = drop_rule(label, s)
    if k[0] == 'law' or has(k, get(4, s)):
        return s
    a = numbers(1, n)
    left = from_boxes(a, 0, ((label, (a, (n + 1, 0))), (('del', ((n + 1, 0), 0)), 0)))
    right = from_boxes(a, 0, dels(a))
    return stated(k, left, right, s)


# erases one constant that nobody uses: (rule, (diagram, s)), or 0
def unused(g, s):
    m = makers(boxes_of(g))
    l = boxes_of(g)
    while type(l) is tuple:
        if l[0][1][0] == 'del':
            b = get(first(l[0][1][1][0]), m)
            s = with_drop_rule(b[1][0], 0, s)
            return (drop_rule(b[1][0], s), (erased_box(g, b, l[0]), s))
        l = l[1]
    return 0


# a copy, and a `del` on one side of it
def which_copy(b, d):
    return ('law', ('copy', ('del', ('l' if first(b[1][1][1]) == first(d[1][1][0]) else 'r', 0))))


def not_copied(g, b, d):
    w = first(b[1][1][1])
    if w == first(d[1][1][0]):
        w = second(b[1][1][1])
    return changed(g, (b[0], (d[0], 0)), 0, ((w, first(b[1][1][0])), 0))


def erased_box(g, b, d):
    return changed(g, (b[0], (d[0], 0)), dels(b[1][1][0]), 0)


# ---------- one step: (rule, (diagram, (the runs whose program was chosen by a known test, s))), or 0
def outcome(k, g, chosen, s):
    return (k, (g, (chosen, s)))


def law(a, b):
    return ('law', (a, (b, 0)))


def step(g, all, chosen, s):
    l = boxes_of(g)
    m = makers(l)
    u = users(l)
    later = 0
    last = 0
    while type(l) is tuple:
        b = l[0]
        r = at_box(b, m, u, all, s)
        if r == 1:
            later = later if type(later) is tuple else b
        elif r == 2:
            last = last if type(last) is tuple else b
        elif r == 3:
            return done(g, b, m, u, chosen, s)
        l = l[1]
    if type(later) is tuple:
        n = later[1][0][1][0]
        return outcome(('def', later[1][0]), opened(g, later, inside_of(n, s)), chosen, s)
    if type(last) is tuple:
        return copied_box(g, get(first(last[1][1][0]), m), last, chosen, s)
    return 0


# is there something to do at this box? 0 no, 1 it can be opened, 2 its copy can go up, 3 yes
def at_box(b, m, u, all, s):
    x = b[1][0]
    if type(x) is tuple:
        if x[0] == 'def':
            return 1 if all or recurs(x[1][0], s) == 0 else 0
        return 0 if x[0] == 'value' or x[0] == 'val' or x[0] == 'quoted' else 3
    if x == 'dyn':
        return 3
    ins = b[1][1][0]
    p = get(first(ins), m)
    if x == 'copy':
        if is_box(get(first(b[1][1][1]), u), 'del') or is_box(get(second(b[1][1][1]), u), 'del'):
            return 3
    if x == 'copy' or x == 'del':
        return goes_up(x, p, all, s)
    y = p[1][0] if type(p) is tuple else 0
    if x == 'fst' or x == 'snd' or x == 'pairp':
        if y == 'cons':
            return 3
        return 3 if type(meant(y, s)) is tuple else 0
    if x == 'run':
        if y == 'pev' or y == 'comp':
            return 3
        if type(y) is tuple:
            return 3 if y[0] == 'quoted' else 0
        return 0
    if x == 'ite':
        if type(meant(y, s)) is tuple:
            return 3
        return 3 if type(both_sides(b, m)) is tuple else 0
    if x == 'pev' or x == 'comp' or x == 'stop' or x == 'checked':
        return 0
    return 3 if all_meant(ins, m, s) else 0


def is_box(b, label):
    if type(b) is tuple:
        return 1 if b[1][0] == label else 0
    return 0


def goes_up(x, p, all, s):
    if type(p) is not tuple:
        return 0
    y = p[1][0]
    if y == 'copy' or length(p[1][1][1]) != 1:
        return 0
    if type(y) is tuple:
        if is_new(y) or y[0] == 'arg':
            return 0
        if y[0] == 'def':
            if all or recurs(y[1][0], s) == 0:
                return 0                       # it is opened first
            if x == 'del':
                return 0 if source(y[1][0], s)[1][0][1][1] else 3
            return 2
        return 3
    if x == 'del':
        return 0 if y == 'run' or y == 'stop' else 3
    return 2


# the number of a choice between two new branches, in a pair, or 0
def both_sides(b, m):
    p = get(second(b[1][1][0]), m)
    q = get(third(b[1][1][0]), m)
    if type(p) is tuple and type(q) is tuple:
        if type(p[1][0]) is tuple:
            n = p[1][0][1]
            if p[1][0] == ('quoted', ('then', n[1] if type(n) is tuple else 0)) and q[1][0] == ('quoted', ('else', n[1] if type(n) is tuple else 0)):
                return (n[1], (p[0], q[0]))
    return 0


def all_meant(l, m, s):
    while type(l) is tuple:
        p = get(l[0], m)
        if type(p) is not tuple:
            return 0
        if type(meant(p[1][0], s)) is not tuple:
            return 0
        l = l[1]
    return 1


def copied_box(g, p, b, chosen, s):
    x = p[1][0]
    n = length(p[1][1][0])
    s = with_copy_rule(x, n, s)
    w = g[0]
    l = twice(x, p[1][1][0], first(b[1][1][1]), second(b[1][1][1]), w)
    return outcome(copy_rule(x, s), changed((w + 2 * n, g[1]), (p[0], (b[0], 0)), l, 0), chosen, s)


def done(g, b, m, u, chosen, s):
    x = b[1][0]
    ins = b[1][1][0]
    outs = b[1][1][1]
    if type(x) is tuple:
        if x[0] == 'arg':
            o = origin_of(('then', x[1]), s)
            r = argument(o[1][1][0], o[1][1][1], s)
            return outcome(('def', x), opened(g, b, parts_of(r[0])), chosen, r[1])
        r = meaning(x, s)
        return outcome(('spec', x), opened(g, b, parts_of(r[0])), chosen, r[1])
    if x == 'dyn':
        return outcome(law('dyn', 'id'), changed(g, (b[0], 0), 0, ((outs[0], ins[0]), 0)), chosen, s)
    p = get(ins[0], m)
    if x == 'copy':
        d = get(first(outs), u)
        if is_box(d, 'del') == 0:
            d = get(second(outs), u)
        if is_box(d, 'del'):
            return outcome(which_copy(b, d), not_copied(g, b, d), chosen, s)
        return copied_box(g, p, b, chosen, s)
    y = p[1][0]
    if x == 'del':
        s = with_drop_rule(y, length(p[1][1][0]), s)
        return outcome(drop_rule(y, s), erased_box(g, p, b), chosen, s)
    if x == 'run':
        return ran(g, b, p, chosen, s)
    if x == 'ite':
        return chose(g, b, p, m, u, chosen, s)
    if y == 'cons':
        a = first(p[1][1][0])
        c = second(p[1][1][0])
        gone = (b[0], (p[0], 0))
        if x == 'fst':
            return outcome(law('fst', 'cons'), changed(g, gone, dels((c, 0)), ((outs[0], a), 0)), chosen, s)
        if x == 'snd':
            return outcome(law('snd', 'cons'), changed(g, gone, dels((a, 0)), ((outs[0], c), 0)), chosen, s)
        if x == 'pairp':
            l = joined(dels((a, 0)), ((('value', 1), (0, outs)), dels((c, 0))))
            return outcome(law('pairp', 'cons'), changed(g, gone, l, 0), chosen, s)
    return known_values(g, b, m, chosen, s)


def ran(g, b, p, chosen, s):
    y = p[1][0]
    x = second(b[1][1][0])
    outs = b[1][1][1]
    gone = (b[0], (p[0], 0))
    w = g[0]
    if y == 'pev':
        l = (('cons', ((second(p[1][1][0]), (x, 0)), (w, 0))), (('run', ((first(p[1][1][0]), (w, 0)), outs)), 0))
        return outcome(law('run', 'pev'), changed((w + 1, g[1]), gone, l, 0), chosen, s)
    if y == 'comp':
        l = (('run', ((first(p[1][1][0]), (x, 0)), (w, 0))), (('run', ((second(p[1][1][0]), (w, 0)), outs)), 0))
        return outcome(law('run', 'comp'), changed((w + 1, g[1]), gone, l, 0), chosen, s)
    y = y[1]
    now = changed(g, (p[0], 0), 0, 0)
    b = (b[0], (b[1][0], ((x, 0), outs)))
    if y[0] == 'def':
        if has(b[0], chosen) and recurs_by_choice(y[1][0], s) == 0:
            r = with_open_rule(y, s)            # the test was known, so the branch itself is followed
            return outcome(('taken', y), opened(now, b, parts_of(r[0])), chosen, r[1])
    s = with_run_rule(y, s)
    return outcome(('quoted', y), opened(now, b, parts_of(runs_as(y, s))), chosen, s)


def chose(g, b, p, m, u, chosen, s):
    ins = b[1][1][0]
    outs = b[1][1][1]
    r = both_sides(b, m)
    if type(r) is tuple:
        now = changed(g, (r[1][0], (r[1][1], 0)), 0, 0)
        return outcome(('choose', r[0]), opened(now, (b[0], (0, ((ins[0], 0), outs))), parts_of(chosen_right(r[0], s))), chosen, s)
    c = get(outs[0], u)
    if is_box(c, 'run'):
        if first(c[1][1][0]) == outs[0]:
            chosen = (c[0], chosen)
    v = meant(p[1][0], s)[1]
    gone = (b[0], (p[0], 0))
    if v == 0:
        return outcome(law('ite', '0'), changed(g, gone, dels((second(ins), 0)), ((outs[0], third(ins)), 0)), chosen, s)
    k = law('ite', '1')
    if v != 1:
        x = p[1][0]
        k = ('true', x)
        left = from_boxes((1, (2, 0)), (4, 0), ((x, (0, (3, 0))), (('ite', ((3, (1, (2, 0))), (4, 0))), 0)))
        s = stated(k, left, from_boxes((1, (2, 0)), (1, 0), dels((2, 0))), s)
    return outcome(k, changed(g, gone, dels((third(ins), 0)), ((outs[0], second(ins)), 0)), chosen, s)


# a box where all that goes in is known. A known pair is taken apart by a lemma. The rest are rules, which `byssus check` confirms by running them
def known_values(g, b, m, chosen, s):
    x = b[1][0]
    l = b[1][1][0]
    gone = (b[0], 0)
    labels = 0
    while type(l) is tuple:
        p = get(l[0], m)
        gone = (p[0], gone)
        labels = (p[1][0], labels)
        l = l[1]
    labels = onto(labels, 0)
    v = meant(labels[0], s)[1]
    y = meant(labels[1][0], s)[1] if type(labels[1]) is tuple else 0
    if x == 'cons':
        r = box_for(('pair', (v, y)), s)
        return outcome(('minus', ('def', r[0])), changed(g, gone, ((r[0], (0, b[1][1][1])), 0), 0), chosen, r[1])
    k = ('fact', (x, labels))
    if type(v) is tuple and v[0] == 'pair' and (x == 'fst' or x == 'snd' or x == 'pairp'):
        r = taken_apart(k, x, labels[0], v, s)
    else:
        w = worked_out(x, v, y)
        if type(w) is not tuple:
            return outcome(k, g, chosen, refused('apart', s))
        r = box_for(w[1], s)
        r = (r[0], stated(k, on_values(x, labels), alone(r[0], 0, 1), r[1]))
    return outcome(k, changed(g, gone, ((r[0], (0, b[1][1][1])), 0), 0), chosen, r[1])


def on_values(x, labels):
    n = 1
    l = 0
    ins = 0
    while type(labels) is tuple:
        l = ((labels[0], (0, (n, 0))), l)
        ins = (n, ins)
        n = n + 1
        labels = labels[1]
    return from_boxes(0, (n, 0), onto(((x, (onto(ins, 0), (n, 0))), l), 0))


# (the box for the half of a known pair, s), with the lemma for it
def taken_apart(k, x, label, v, s):
    a = box_for(v[1][0], s)
    c = box_for(v[1][1], a[1])
    s = c[1]
    out = ('value', 1) if x == 'pairp' else a[0] if x == 'fst' else c[0]
    if has(k, get(4, s)):
        return (out, s)
    s = known_rule(k, s)[1]
    p = (a[0], (0, (1, 0)))
    q = (c[0], (0, (2, 0)))
    open = from_boxes(0, (4, 0), (p, (q, (('cons', ((1, (2, 0)), (3, 0))), ((x, ((3, 0), (4, 0))), 0)))))
    steps = ((('def', label), open), 0)
    if x == 'fst':
        g = from_boxes(0, (1, 0), (p, (q, dels((2, 0)))))
    elif x == 'snd':
        g = from_boxes(0, (2, 0), (p, (q, dels((1, 0)))))
    else:
        g = from_boxes(0, (4, 0), (p, (q, ((('value', 1), (0, (4, 0))), dels((1, (2, 0)))))))
    steps = ((law(x, 'cons'), g), steps)
    more = 1
    while more:
        r = unused(g, s)
        more = 0
        if type(r) is tuple:
            g = r[1][0]
            s = r[1][1]
            steps = ((r[0], g), steps)
            more = 1
    return (out, lemma(k, on_values(x, (label, 0)), onto(steps, 0), s))


# ---------- the copies of each value in one fixed order, so that diagrams can be compared
def label_sum(x, n):
    if type(x) is tuple:
        return label_sum(x[1], label_sum(x[0], n * 31 + 7))
    return (n * 131 + word_sum(x)) % 1000003


def word_sum(x):
    l = spelled(x) if is_word(x) else digits(x if 0 <= x else 0 - x)
    n = 5
    while type(l) is tuple:
        n = (n * 257 + l[0]) % 1000003
        l = l[1]
    return n


def is_word(x):
    return 1 if symsize(x) else 0


# a number for each wire, the same for wires that are made in the same way
def sums(g):
    t = 0
    n = 1
    l = wires_in(g)
    while type(l) is tuple:
        t = put(l[0], n, t)
        n = n + 1
        l = l[1]
    l = in_order(g)
    while type(l) is tuple:
        n = label_sum(l[0][0], 3)
        w = l[0][1][0]
        while type(w) is tuple:
            n = (n * 8191 + get(w[0], t)) % 1000003
            w = w[1]
        if l[0][0] == 'copy':
            n = get(first(l[0][1][0]), t)
        w = l[0][1][1]
        while type(w) is tuple:
            t = put(w[0], n + 1 if l[0][0] != 'copy' else n, t)
            n = n if l[0][0] == 'copy' else (n * 17 + 1) % 1000003
            w = w[1]
        l = l[1]
    return t


def by_sum(w, t, l):
    front = 0
    n = get(w, t)
    while type(l) is tuple and get(l[0], t) <= n:
        front = (l[0], front)
        l = l[1]
    return onto(front, (w, l))


# programs whose result is erased come after the outputs, in an order that depends only on what they are
def ranks(g):
    l = boxes_of(g)
    m = makers(l)
    gone = 0
    n = 0
    while type(l) is tuple:
        if l[0][1][0] == 'del':
            gone = (first(l[0][1][1][0]), gone)
            n = n + 1
        l = l[1]
    if 1 < n:
        t = sums(g)
        l = gone
        gone = 0
        while type(l) is tuple:
            gone = by_sum(l[0], t, gone)
            l = l[1]
    todo = joined(wires_out(g), gone)
    rank = 0
    n = 1
    while type(todo) is tuple:
        w = todo[0]
        todo = todo[1]
        if get(w, rank) == 0:
            rank = put(w, n, rank)
            n = n + 1
            b = get(w, m)
            if type(b) is tuple:
                todo = joined(b[1][1][0], todo)
    return rank


# (rule, diagram), or 0
def untidy(g):
    l = boxes_of(g)
    u = users(l)
    rank = ranks(g)
    while type(l) is tuple:
        if l[0][1][0] == 'copy':
            r = untidy_copy(g, l[0], u, rank)
            if type(r) is tuple:
                return r
        l = l[1]
    return 0


def untidy_copy(g, b, u, rank):
    a = first(b[1][1][1])
    c = second(b[1][1][1])
    v = b[1][1][0]
    x = get(a, u)
    if is_box(x, 'copy'):
        p = first(x[1][1][1])
        q = second(x[1][1][1])
        g = put_back(g, (b[0], ('copy', (v, (p, (a, 0))))))
        return (('law', ('copy', ('assoc', 0))), put_back(g, (x[0], ('copy', ((a, 0), (q, (c, 0)))))))
    x = get(c, u)
    if is_box(x, 'copy'):
        p = first(x[1][1][1])
        if is_box(get(p, u), 'copy'):
            return 0
        if get(a, rank) <= get(p, rank):
            return 0
        g = put_back(g, (b[0], ('copy', (v, (p, (c, 0))))))
        return (('law', ('copy', ('swap', 0))), put_back(g, (x[0], ('copy', ((c, 0), (a, (second(x[1][1][1]), 0)))))))
    if get(a, rank) <= get(c, rank):
        return 0
    return (('minus', ('law', ('copy', ('comm', 0)))), put_back(g, (b[0], ('copy', (v, (c, (a, 0)))))))


# another box with the same number, in the same place
def put_back(g, b):
    l = boxes_of(g)
    out = 0
    while type(l) is tuple:
        out = (b if l[0][0] == b[0] else l[0], out)
        l = l[1]
    return (g[0], (onto(out, 0), g[1][1]))


# ---------- all steps until nothing is left to do: (the last diagram, (the steps, the last one first, s))
def normal(g, all, steps, s):
    chosen = 0
    n = 0
    more = 1
    while more:
        more = 0
        r = step(g, all, chosen, s)
        if type(r) is tuple:
            g = r[1][0]
            chosen = r[1][1][0]
            s = r[1][1][1]
            steps = ((r[0], g), steps)
            n = n + 1
            more = 0 if get(9, s) else 1
            if 4000 < n or 1500 < length(boxes_of(g)):
                s = refused('large', s)
                more = 0
    more = 0 if get(9, s) else 1
    while more:
        r = untidy(g)
        more = 0
        if type(r) is tuple:
            g = r[1]
            steps = (r, steps)
            more = 1
    return (g, (steps, s))


def until(steps, goal):
    out = 0
    while type(steps) is tuple:
        out = (steps[0], out)
        if same(steps[0][1], goal):
            return onto(out, 0)
        steps = steps[1]
    return onto(out, 0)


def last_of(steps):
    while type(steps[1]) is tuple:
        steps = steps[1]
    return steps[0][1]


# start = goal, from the steps that begin at start: (the text, s)
def theorem(label, what, start, left, end, goal, out, s):
    if get(9, s):
        return (out, s)
    s = in_file(goal, s)
    r = normal(goal, 0, 0, s)
    s = r[1][1]
    if get(9, s):
        return (out, s)
    if same(end, r[0]) == 0:
        return (out, refused('different', s))
    left = until(left, goal)
    right = 0
    if same(last_of(left), goal) == 0:
        right = until(onto(r[1][0], 0), last_of(left))
    own = get(2, s)
    s = all_introduced(right, all_introduced(left, in_file(start, s)))
    out = called(label, own, (32, say(spelled('theorem'), (10, out))))
    out = term(start, own, (32, (58, (32, say(spelled(what), (95, out))))))
    out = term(goal, own, (32, (61, (32, out))))
    out = say(spelled('proof'), (10, out))
    out = side((76, (72, (83, 0))), left, own, out)
    out = side((82, (72, (83, 0))), right, own, out)
    return ((10, say(spelled('qed'), (10, out))), s)


def side(name, steps, own, out):
    if type(steps) is not tuple:
        return out
    out = say(name, (32, say(spelled('rewrite'), (32, (32, (10, out))))))
    return lines(steps, own, (32, (32, (32, (32, 0)))), out)


# the body of a new function follows from what is said of it
def body_theorem(f, out, s):
    label = f[0]
    start = alone(label, f[1][0], 1)
    r = meaning(label, s)
    s = r[1]
    steps = ((('spec', label), r[0]), 0)
    o = origin_of(label, s)
    n = number_of(o[1][1][0] if o[0] == 'call' else o[1][0], s)
    l = boxes_of(r[0])
    while l[0][1][0] != ('def', (n, source(n, s)[0])):
        l = l[1]
    g = opened(r[0], l[0], inside_of(n, s))
    steps = ((('def', l[0][1][0]), g), steps)
    r = normal(g, recurs(n, s) if o[0] == 'call' else 0, steps, s)
    goal = copies(f[1][0], f[1][1][0], f[1][1][1][0], f[1][1][1][1][0])
    goal = from_boxes(goal[0], (goal[1][0], 0), here(goal[1][1], s))
    return theorem(label, 'def', start, onto(r[1][0], 0), r[0], goal, out, r[1][1])


# the boxes of the new program with the labels that are used here
def here(l, s):
    out = 0
    while type(l) is tuple:
        x = l[0][0]
        if type(x) is tuple:
            if x[0] == 'value':
                if type(x[1]) is tuple:
                    x = box_for(x[1], s)[0]
        out = ((x, l[0][1]), out)
        l = l[1]
    return onto(out, 0)


# the whole program is the source definition with the known inputs filled in
def meaning_theorem(f, n, known, out, s):
    label = f[0]
    k = inputs_of(n, s)
    d = (2, (0, (0, 0)))
    args = 0
    l = known
    while type(l) is tuple:
        b = box_for(l[0], s)
        s = b[1]
        r = draw(b[0], 0, d)
        args = (r[0], args)
        d = r[1]
        l = l[1]
    if k == 1:
        r = draw('cons', (args[0], (1, 0)), d)
        args = (r[0], 0)
        d = r[1]
    else:
        r = unpacked(numbers(1, k - length(known)), 1, 0, d)
        l = numbers(1, k - length(known))
        d = r[1]
        while type(l) is tuple:
            args = (get(l[0], r[0]), args)
            l = l[1]
    r = packed(n, onto(args, 0), 1, d, s)
    goal = r[0]
    r = meaning(label, r[1])
    steps = ((('spec', label), r[0]), 0)
    start = alone(label, f[1][0], 1)
    r = normal(r[0], 0, steps, r[1])
    return theorem(label, 'meaning', start, onto(r[1][0], 0), r[0], goal, out, r[1][1])


# ---------- the file
def with_numbers(l, n, t, names):
    while type(l) is tuple:
        t = put(n, l[0], t)
        names = ((l[0][0], n), names)
        n = n + 1
        l = l[1]
    return (t, names)


def with_origins(l, name, known):
    out = 0
    while type(l) is tuple:
        f = l[0]
        o = f[1][1][1][1][1]
        if type(o) is tuple:
            if o[0] == 'entry':
                x = ('D', 0)
                k = onto(known, 0)
                while type(k) is tuple:
                    x = ('P', (('S', k[0]), x))
                    k = k[1]
                o = ('call', (0, (name, x)))
        out = ((f[0], (f[1][0], (f[1][1][0], (f[1][1][1][0], (f[1][1][1][1][0], o))))), out)
        l = l[1]
    return onto(out, 0)


def generators(l, own, out):
    while type(l) is tuple:
        out = called(l[0][0], own, (32, say(spelled('gen'), (10, out))))
        out = say(digits(l[0][1]), (32, (58, (32, out))))
        out = (49, (32, (62, (45, (32, out)))))
        l = l[1]
    return out


# `defs` has the definitions of the source as (name, (flags, (wires in, (wires out, boxes)))), where a definition that they use is ('def', (its place in the
# list, from 1, its name)). `laws` is (names of the rules that the source has, (the boxes that have a law for copying, those that have one for erasing)).
# `asked` is (the name of the source definition, the known inputs). `found` are the new definitions, and `own` the characters of the new name.
# The answer is (0, the characters of the file after its imports), or (why there is no proof, 0)
@backed(FILE, 'proving.proof', AS_IS)
def proof(defs, laws, asked, found, own):
    known = asked[1]
    t = with_numbers(defs, 1, 0, 0)
    found = with_origins(found, asked[0], known)
    s = put(1, t[0], put(2, own, put(5, laws[0], put(10, found, put(11, laws[1][0], put(12, laws[1][1], put(13, t[1], 0)))))))
    l = found
    while type(l) is tuple:
        s = introduce(l[0], s)
        l = l[1]
    l = found
    while type(l) is tuple:
        if l[0][0][0] == 'then' and get(9, s) == 0:
            s = choice_lemma(l[0][0][1], s)
        l = l[1]
    out = 0
    l = found
    while type(l) is tuple:
        if get(9, s) == 0:
            r = body_theorem(l[0], out, s)
            out = r[0]
            s = r[1]
        l = l[1]
    l = found
    while l[0][0] != ('own', 0):
        l = l[1]
    if get(9, s) == 0:
        r = meaning_theorem(l[0], number_of(asked[0], s), known, out, s)
        out = r[0]
        s = r[1]
    if get(9, s):
        return (get(9, s), 0)
    return (0, onto(generators(onto(get(8, s), 0), own, 0), (10, onto(get(3, s), (10, onto(out, (10, 0)))))))
