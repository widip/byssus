"""Reads chyp files with rules and proofs, for programs that have no Python: from the characters of the files to the list that checking.py wants.
`byssus check` itself reads with Chyp's own parser, in kernel/, and the tests compare the two.

`read` takes a list of files, the one to read first. Each is (its characters, (the numbers of the files that its imports name, in order)), where the first
file has number 1. Whoever asks has to find the files: `imported` gives the names that the imports of a text have. A file is read once, as in byssus.
The answer is (mistake, (entries, (names, words))):
  mistake    0, or (why, (line, (number of the file, the word there or 0))). Then the rest is what was read until there
  entries    as in checking.py: the rules of all files in the order in which they are read, then rewrites without steps, which Chyp doesn't use.
             The first one is Chyp's own rule `refl`. What a definition says has the kind 'def'
  names      for each entry (its name, (the number of its file, the line of each step))
  words      the characters of each word. In a diagram a label is the number of its word here, from 1, and so is a name

`unsaid` tells which definitions of a program have no proof that they are what they came from. `stated` sorts the rules that a file only states: Chyp believes them,
so somebody has to look at them. `relied` gives the rules that its proofs name.

It takes less than Chyp does, and says so with 'unsupported': wires with a type or a size, `rd`, `apply`, `<=`, a `rewrite` that
is only meant backwards, and imports with `as` or with values. The proofs of theorems in other files are passed over. A `?` in a proof is a mistake, 'hole'.

A term is read as (wires in, (wires out, how)), where how is ('box', word), ('seq', (term, term)), ('par', (term, term)), ('perm', numbers) or 0 for wires only.

What was read is a table, `s`: 1 number made from a word -> list of (word, its characters turned round); 2 how many words there are; 3 word -> (its characters
turned round, 1 if it ends in _def); 4 word -> what kind it is, for those that Chyp has a use for; 5 name of a box -> its term; 6 the entries, the last one first;
7 how many; 8 name of a rule -> its entry; 9 the entries whose names end in _def, the last one first; 10 the same, the first one first, or 0; 11 the names of the
entries; 12 the entries without steps; 13 their names; 14 the mistake; 15 the files, number -> (characters, imports); 16 the number of this file; 17 number of a
file -> 1 if it was begun; 18 how deep the imports are; 19 the imports of this file that are still to come.

prelude/compiler/reading.chyp is made from the functions below the line, by case-studies/python-to-chyp/make.py. For tables see unread.py.
"""
from __future__ import annotations

from . import proving, written
from .backed import backed
from .unread import get, put

FILE = 'prelude/compiler/reading.chyp'
AS_IS = (lambda v: v), (lambda v: v)
AFTER = 'checking'          # see make.py
OTHERS = {'onto': ('written.onto', 2), 'spelled': ('written.spelled', 1), 'length': ('written.length', 1), 'has': ('written.has', 2),
          'same': ('proving.same', 2)}
onto, spelled, length, has, same = written.onto, written.spelled, written.length, written.has, proving.same


# ------------------------------------------------------------ from here on also in Chyp
# ---------- characters
def letter(c):
    if c < 91:
        return 0 if c < 65 else 1
    if c == 95:
        return 1
    if c < 97:
        return 0
    return 1 if c < 123 else 0


def digit(c):
    if c < 48:
        return 0
    return 1 if c < 58 else 0


def inside(c):
    return 1 if c == 46 or digit(c) else letter(c)


def blank(c):
    if c == 32 or c == 9:
        return 1
    return 1 if c == 13 or c == 12 else 0


# ---------- words. Each gets a number. A word is given with its last character first
def key_of(w):
    n = 0
    while type(w) is tuple:
        n = (n * 31 + w[0]) % 65521
        w = w[1]
    return n


def among(w, l):
    while type(l) is tuple:
        if l[0][1] == w:
            return l[0][0]
        l = l[1]
    return 0


def of_definition(w):                       # does it end in _def?
    for_def = (102, (101, (100, (95, 0))))
    while type(for_def) is tuple:
        if type(w) is not tuple:
            return 0
        if w[0] != for_def[0]:
            return 0
        w = w[1]
        for_def = for_def[1]
    return 1


# (its number, s)
def numbered(w, s):
    k = key_of(w)
    l = get(k, get(1, s))
    n = among(w, l)
    if n:
        return (n, s)
    n = get(2, s) + 1
    s = put(1, put(k, ((n, w), l), get(1, s)), s)
    s = put(3, put(n, (w, of_definition(w)), get(3, s)), s)
    return (n, put(2, n, s))


def with_kind(w, what, s):
    x = numbered(w, s)
    s = x[1]
    return put(4, put(x[0], what, get(4, s)), s)


# the words that Chyp has a use for, and `refl`
def begun(files):
    s = put(16, 1, put(15, files, 0))
    l = ('gen', ('let', ('def', ('rule', ('rewrite', ('show', ('theorem', ('lemma', ('proposition', ('proof', ('qed', ('apply', ('by', ('import', ('as', 0)))))))))))))))
    while type(l) is tuple:
        s = with_kind(onto(spelled(l[0]), 0), l[0], s)
        l = l[1]
    l = ('id', ('id0', ('sw', ('rd', ('rule', ('simp', 0))))))
    while type(l) is tuple:
        s = with_kind(onto(spelled(l[0]), 0), l[0], s)
        l = l[1]
    s = with_kind((83, (72, (76, 0))), 'left', s)
    s = with_kind((83, (72, (82, 0))), 'right', s)
    x = numbered(onto(spelled('refl'), 0), s)
    return ruled(x[0], ('given', ((1, (0, (0, 0))), ((1, (0, (0, 0))), 0))), 0, x[1])


# ---------- mistakes, and what comes next. `l` is what is still to be read: a list of (kind, (word or number or 0, line)). After a mistake it is 0
def wrong(why, l, s):
    if get(14, s):
        return s
    if type(l) is not tuple:
        return put(14, (why, (0, (get(16, s), 0))), s)
    return put(14, (why, (l[0][1][1], (get(16, s), l[0][1][0] if named(l) else 0))), s)


def kind(l):
    return l[0][0] if type(l) is tuple else 'end'


# the word that comes next, or 0
def named(l):
    if type(l) is not tuple:
        return 0
    return 0 if l[0][0] == 'number' else l[0][1][0]


def line_of(l):
    return l[0][1][1] if type(l) is tuple else 0


# what `why` is if something else comes next than wanted: (what is still to be read, s)
def expected(k, l, s):
    if kind(l) == k:
        return (l[1], s)
    return (0, wrong('unexpected', l, s))


# ---------- from characters to words
def after_line(l):
    while type(l) is tuple:
        if l[0] == 10:
            return l
        l = l[1]
    return l


# a word: (its characters, the last one first, what comes after it)
def one_word(l):
    w = 0
    while type(l) is tuple:
        if inside(l[0]) == 0:
            return (w, l)
        w = (l[0], w)
        l = l[1]
    return (w, l)


def one_number(l):
    n = 0
    while type(l) is tuple:
        if digit(l[0]) == 0:
            return (n, l)
        if n < 100000000:
            n = n * 10 + l[0] - 48
        l = l[1]
    return (n, l)


# six digits of a colour between quotes: ('colour' or 'other', what comes after it)
def one_colour(l):
    n = 0
    while type(l) is tuple:
        c = l[0]
        if c == 34:
            return ('colour' if n == 6 else 'other', l[1])
        if digit(c) or in_colour(c):
            n = n + 1
        elif blank(c) == 0:
            return ('other', l)
        l = l[1]
    return ('other', l)


def in_colour(c):
    if c < 97:
        return 1 if 64 < c and c < 71 else 0
    return 1 if c < 103 else 0


# signs: (kind, how many characters)
def sign(l):
    c = l[0]
    d = l[1][0] if type(l[1]) is tuple else 0
    if c == 61:
        return ('equal', 2) if d == 61 else (61, 1)
    if c == 45 and d == 62:
        return ('to', 2)
    if c == 60 and d == 61:
        return ('le', 2)
    if c == 126 and d == 62:
        return ('le', 2)
    return (c, 1)


# (words, s)
def words(l, s):
    out = 0
    line = 1
    while type(l) is tuple:
        c = l[0]
        if c == 10:
            line = line + 1
            l = l[1]
        elif blank(c):
            l = l[1]
        elif c == 35:
            l = after_line(l)
        elif letter(c):
            x = one_word(l)
            l = x[1]
            x = numbered(x[0], s)
            s = x[1]
            k = get(x[0], get(4, s))
            out = ((k if k else 'name', (x[0], line)), out)
        elif digit(c):
            x = one_number(l)
            l = x[1]
            out = (('number', (x[0], line)), out)
        elif c == 34:
            x = one_colour(l[1])
            l = x[1]
            out = ((x[0], (0, line)), out)
        else:
            x = sign(l)
            l = l[1] if x[1] == 1 else l[1][1]
            out = ((x[0], (0, line)), out)
    return (onto(out, 0), s)


# ---------- terms. Each of these gives (term, (what is still to be read, s)), with (0, (0, 0)) for a term with a mistake
def failed(why, l, s):
    return ((0, (0, 0)), (0, wrong(why, l, s)))


def term(l, s):
    x = side_by_side(l, s)
    while kind(x[1][0]) == 59:
        y = side_by_side(x[1][0][1], x[1][1])
        if x[0][1][0] != y[0][0]:
            y = failed('ends', x[1][0], y[1][1])
        x = ((x[0][0], (y[0][1][0], ('seq', (x[0], y[0])))), y[1])
    return x


def side_by_side(l, s):
    x = atom(l, s)
    while kind(x[1][0]) == 42:
        y = atom(x[1][0][1], x[1][1])
        x = ((x[0][0] + y[0][0], (x[0][1][0] + y[0][1][0], ('par', (x[0], y[0])))), y[1])
    return x


def atom(l, s):
    k = kind(l)
    if k == 40:
        x = term(l[1], s)
        return (x[0], expected(41, x[1][0], x[1][1]))
    if k == 'id':
        if kind(l[1]) == 91:
            return failed('unsupported', l, s)
        return ((1, (1, 0)), (l[1], s))
    if k == 'id0':
        return ((0, (0, 0)), (l[1], s))
    if k == 'sw':
        return crossing(l, s)
    if k == 'rd':
        return failed('unsupported', l, s)
    if named(l) == 0:
        return failed('unexpected', l, s)
    t = get(named(l), get(5, s))
    return (t, (l[1], s)) if type(t) is tuple else failed('unknown', l, s)


def crossing(l, s):
    if kind(l[1]) != 91:
        return ((2, (2, ('perm', (1, (0, 0))))), (l[1], s))
    x = numbers(l[1][1], s)
    n = length(x[0])
    if n < 2:
        return failed('unsupported', l, x[1][1])
    if orders(x[0], n) == 0:
        return failed('order', l, x[1][1])
    return ((n, (n, ('perm', x[0]))), expected(93, x[1][0], x[1][1]))


# numbers with , between: (numbers, (what is still to be read, s))
def numbers(l, s):
    out = 0
    more = 1
    while more:
        if kind(l) != 'number':
            return (0, (0, wrong('unsupported' if named(l) else 'unexpected', l, s)))
        out = (l[0][1][0], out)
        l = l[1]
        more = 1 if kind(l) == 44 else 0
        if more:
            l = l[1]
    return (onto(out, 0), (l, s))


# are these the numbers below n, each once?
def orders(l, n):
    i = 0
    while i < n:
        if has(i, l) == 0:
            return 0
        i = i + 1
    return 1


# ---------- from a term to a diagram. d is (the next wire, (the next box, the boxes, the last one first))
def drawing(t):
    ins = counted(t[0])
    x = drawn(t, ins, (t[0] + 1, (1, 0)))
    d = x[1]
    return (d[0] + d[1][0] - 1, (onto(d[1][1], 0), (ins, x[0])))


def counted(n):
    out = 0
    while 0 < n:
        out = (n, out)
        n = n - 1
    return out


# the wires that come out, and d
def drawn(t, ins, d):
    how = t[1][1]
    if type(how) is not tuple:
        return (ins, d)
    if how[0] == 'seq':
        x = drawn(how[1][0], ins, d)
        return drawn(how[1][1], x[0], x[1])
    if how[0] == 'par':
        parts = cut(how[1][0][0], ins)
        x = drawn(how[1][0], parts[0], d)
        y = drawn(how[1][1], parts[1], x[1])
        return (onto(onto(x[0], 0), y[0]), y[1])
    if how[0] == 'perm':
        return (chosen(how[1], ins), d)
    outs = from_on(d[0], t[1][0])
    return (outs, (d[0] + t[1][0], (d[1][0] + 1, ((d[1][0], (how[1], (ins, outs))), d[1][1]))))


def from_on(first, n):
    out = 0
    while 0 < n:
        n = n - 1
        out = (first + n, out)
    return out


# the first n, and the others
def cut(n, l):
    front = 0
    while 0 < n:
        front = (l[0], front)
        l = l[1]
        n = n - 1
    return (onto(front, 0), l)


def chosen(places, l):
    at = 0
    n = 0
    while type(l) is tuple:
        at = put(n, l[0], at)
        n = n + 1
        l = l[1]
    out = 0
    while type(places) is tuple:
        out = (get(places[0], at), out)
        places = places[1]
    return onto(out, 0)


# ---------- the entries
def ruled(name, e, lines, s):
    n = get(7, s) + 1
    s = put(8, put(name, n, get(8, s)), s)
    s = put(11, ((name, (get(16, s), lines)), get(11, s)), s)
    if get(name, get(3, s))[1]:
        s = put(10, 0, put(9, ((n, 0), get(9, s)), s))
    return put(7, n, put(6, (e, get(6, s)), s))


# a rule or a proof whose sides are terms, with the steps, if no other one has its name
def entry(what, name, sides, so, l, s):
    if get(14, s):
        return s
    if get(name, get(8, s)):
        return wrong('twice', l, s)
    if same_ends(sides[0], sides[1]) == 0:
        return wrong('ends', l, s)
    return ruled(name, (what, (drawing(sides[0]), (drawing(sides[1]), so[0]))), so[1], s)


def same_ends(t, u):
    if t[0] != u[0]:
        return 0
    return 1 if t[1][0] == u[1][0] else 0


# the definitions so far, in order: (list, s)
def definitions(s):
    if get(10, s) == 0:
        s = put(10, onto(get(9, s), 0), s)
    return (get(10, s), s)


# ---------- `by`: (how, (what is still to be read, s))
def rule_name(l, s):
    back = 1 if kind(l) == 45 else 0
    if back:
        l = l[1]
    if named(l) == 0:
        return (0, (0, wrong('unexpected', l, s)))
    return ((get(named(l), get(8, s)), back), (l[1], s))


def by(l, s):
    if kind(l) != 'by':
        return (('unknown', 0), (l, s))
    l = l[1]
    if named(l) and kind(l[1]) == 40:
        return with_inputs(kind(l), l[1][1], s)
    x = rule_name(l, s)
    return (('rule', x[0]), x[1])


# rule(NAME) or simp(...). Others don't hold
def with_inputs(what, l, s):
    bound = 1
    all = 1
    defs = 0
    others = 0
    first = 0
    more = 0 if kind(l) == 41 else 1
    while more:
        if kind(l) == 43:
            l = l[1]
            k = get(named(l), get(3, s))
            if type(k) is tuple:
                if k[0] == nobound(1):
                    bound = 0
                if k[0] == nodefs(1):
                    all = 0
            l = expected('name', l, s)
            s = l[1]
            l = l[0]
        else:
            name = named(l[1]) if kind(l) == 45 else named(l)
            x = rule_name(l, s)
            l = x[1][0]
            s = x[1][1]
            if name:
                if first == 0:
                    first = x[0]
                if get(name, get(3, s))[1]:
                    defs = (x[0], defs)
                else:
                    others = (x[0], others)
        more = 1 if kind(l) == 44 else 0
        if more:
            l = l[1]
    rest = expected(41, l, s)
    if what == 'rule':
        return (('rule', first) if type(first) is tuple else ('unknown', 0), rest)
    if what != 'simp':
        return (('unknown', 0), rest)
    if all:
        x = definitions(rest[1])
        return (('simp', (bound, (x[0], onto(others, 0)))), (rest[0], x[1]))
    return (('simp', (bound, (onto(defs, 0), onto(others, 0)))), rest)


def nobound(x):
    return onto(spelled('nobound'), 0)


def nodefs(x):
    return onto(spelled('nodefs'), 0)


# ---------- statements. Each gets what comes after its first word, and gives (what is still to be read, s)
def dots(l, s):
    return expected(58, l, s)


# the name that comes next, and then the sign k: (what is still to be read, s)
def after_name(k, l, s):
    if named(l) == 0:
        return (0, wrong('unexpected', l, s))
    return expected(k, l[1], s)


# one or two colours, which only say how to draw a box
def colour(l, s):
    if kind(l) == 'colour':
        l = l[1]
        if kind(l) == 'colour':
            l = l[1]
    return (l, s)


def boxed(name, t, s):
    return put(5, put(name, t, get(5, s)), s)


def gen(l, s):
    x = after_name(58, l, s)
    x = numbers(x[0], x[1])
    n = x[0]
    x = expected('to', x[1][0], x[1][1])
    x = numbers(x[0], x[1])
    m = x[0]
    s = x[1][1]
    if get(14, s):
        return (0, s)
    if type(n[1]) is tuple or type(m[1]) is tuple:
        return (0, wrong('unexpected', l, s))
    if kind(x[1][0]) == 42:
        return (0, wrong('unsupported', l, s))
    t = (n[0], (m[0], ('box', named(l))))
    old = get(named(l), get(5, s))
    if type(old) is tuple:
        if same_ends(old, t) == 0:
            return (0, wrong('ends', l, s))
        return colour(x[1][0], s)
    return colour(x[1][0], boxed(named(l), t, s))


def let(l, s):
    x = after_name(61, l, s)
    x = term(x[0], x[1])
    s = x[1][1]
    if get(14, s):
        return (0, s)
    if type(get(named(l), get(5, s))) is tuple:
        return (0, wrong('twice', l, s))
    return (x[1][0], boxed(named(l), x[0], s))


def definition(l, s):
    x = after_name(61, l, s)
    x = term(x[0], x[1])
    s = x[1][1]
    if get(14, s):
        return (0, s)
    old = get(named(l), get(5, s))
    if type(old) is not tuple:
        old = (x[0][0], (x[0][1][0], ('box', named(l))))
        s = boxed(named(l), old, s)
    n = numbered((102, (101, (100, (95, get(named(l), get(3, s))[0])))), s)
    s = entry('def', n[0], (old, x[0]), (0, 0), l, n[1])
    return colour(x[1][0], s)


# term = term: ((term, term), (what is still to be read, s))
def equation(l, s):
    x = term(l, s)
    y = equal(x[1][0], x[1][1])
    y = term(y[0], y[1])
    return ((x[0], y[0]), y[1])


def equal(l, s):
    if kind(l) == 'le':
        return (0, wrong('unsupported', l, s))
    return expected('equal' if kind(l) == 'equal' else 61, l, s)


def rule(l, s):
    x = after_name(58, l, s)
    x = equation(x[0], x[1])
    return (x[1][0], entry('given', named(l), x[0], (0, 0), l, x[1][1]))


# = term by how, again and again: ((the steps, the lines), (the last term, (what is still to be read, s))), the last step first
def steps(which, last, l, s, so):
    while kind(l) == 61 or kind(l) == 'equal' or kind(l) == 'le':
        line = line_of(l)
        x = equal(l, s)
        l = x[0]
        s = x[1]
        if which and (kind(l) == 'left' or kind(l) == 'right'):
            to = kind(l)
            l = l[1]
        elif kind(l) == 63:
            to = 0
            s = wrong('hole', l, s)
            l = 0
        else:
            x = term(l, s)
            last = x[0]
            to = drawing(last)
            l = x[1][0]
            s = x[1][1]
        x = by(l, s)
        l = x[1][0]
        s = x[1][1]
        so = (((which if which else 'left', (x[0], to)), so[0]), (line, so[1]))
    return (so, (last, (l, s)))


def rewrite(l, s):
    if kind(l) == 45:
        return (0, wrong('unsupported', l, s))
    x = after_name(58, l, s)
    x = term(x[0], x[1])
    y = steps(0, x[0], x[1][0], x[1][1], (0, 0))
    s = y[1][1][1]
    if get(14, s):
        return (0, s)
    if get(18, s):
        if type(y[0][0]) is tuple:
            s = entry('given', named(l), (x[0], y[1][0]), (0, 0), l, s)
        return (y[1][1][0], s)
    so = (onto(y[0][0], 0), onto(y[0][1], 0))
    if type(so[0]) is tuple:
        return (y[1][1][0], entry('rewrite', named(l), (x[0], y[1][0]), so, l, s))
    s = put(12, (('rewrite', (drawing(x[0]), (drawing(x[0]), 0))), get(12, s)), s)
    return (y[1][1][0], put(13, ((named(l), (1, 0)), get(13, s)), s))


def theorem(l, s):
    x = after_name(58, l, s)
    x = equation(x[0], x[1])
    y = ((0, 0), x[1])
    if kind(x[1][0]) == 'proof':
        y = passed_over(x[1][0], x[1][1]) if get(18, x[1][1]) else proof(x[1][0][1], x[1][1])
    if get(18, y[1][1]):
        return (y[1][0], entry('other', named(l), x[0], (0, 0), l, y[1][1]))
    return (y[1][0], entry('theorem', named(l), x[0], (onto(y[0][0], 0), onto(y[0][1], 0)), l, y[1][1]))


# the proof of a theorem of another file is not read
def passed_over(l, s):
    while kind(l) != 'qed' and kind(l) != 'end':
        l = l[1]
    return ((0, 0), expected('qed', l, s))


def proof(l, s):
    so = (0, 0)
    while kind(l) == 'rewrite':
        which = kind(l[1])
        if which != 'left' and which != 'right':
            return (so, (0, wrong('unexpected', l[1], s)))
        x = steps(which, 0, l[1][1], s, so)
        so = x[0]
        l = x[1][1][0]
        s = x[1][1][1]
    if kind(l) == 'apply':
        return (so, (0, wrong('unsupported', l, s)))
    return (so, expected('qed', l, s))


def show(l, s):
    if named(l) == 0:
        return (0, wrong('unexpected', l, s))
    n = get(named(l), get(8, s))
    if n == 0:
        return (0, wrong('unknown', l, s))
    e = one_at(get(7, s) - n + 1, get(6, s))
    if e[0] == 'theorem' or e[0] == 'other':              # that is no rule
        return (0, wrong('unknown', l, s))
    return (l[1], s)


# ---------- files
# the one with number n in a list, or 0
def one_at(n, l):
    if n < 1:
        return 0
    while 1 < n and type(l) is tuple:
        n = n - 1
        l = l[1]
    return l[0] if type(l) is tuple else 0


def bring(l, s):
    if named(l) == 0:
        return (0, wrong('unexpected', l, s))
    if kind(l[1]) == 40 or kind(l[1]) == 'as':
        return (0, wrong('unsupported', l, s))
    own = get(19, s)
    f = one_at(own[0], get(15, s)) if type(own) is tuple else 0
    if type(f) is not tuple:
        return (0, wrong('file', l, s))
    s = put(19, own[1], s)
    if get(own[0], get(17, s)):
        return (l[1], s)
    here = get(16, s)
    s = put(18, get(18, s) + 1, s)
    s = one_file(own[0], f, s)
    if get(14, s):
        return (0, s)
    return (l[1], put(18, get(18, s) - 1, put(16, here, put(19, own[1], s))))


def one_file(n, f, s):
    s = put(19, f[1], put(16, n, put(17, put(n, 1, get(17, s)), s)))
    x = words(f[0], s)
    l = x[0]
    s = x[1]
    while type(l) is tuple:
        x = statement(kind(l), l, s)
        l = x[0]
        s = x[1]
    return s


def statement(k, l, s):
    if k == 'gen':
        return gen(l[1], s)
    if k == 'def':
        return definition(l[1], s)
    if k == 'rule':
        return rule(l[1], s)
    if k == 'rewrite':
        return rewrite(l[1], s)
    if k == 'let':
        return let(l[1], s)
    if k == 'theorem' or k == 'lemma' or k == 'proposition':
        return theorem(l[1], s)
    if k == 'import':
        return bring(l[1], s)
    if k == 'show':
        return show(l[1], s)
    return (0, wrong('unexpected', l, s))


# the characters of all words, by number
def all_words(s):
    out = 0
    n = get(2, s)
    while 0 < n:
        out = (onto(get(n, get(3, s))[0], 0), out)
        n = n - 1
    return out


def with_names(l, table):
    out = 0
    while type(l) is tuple:
        out = ((onto(get(l[0][0], table)[0], 0), l[0][1]), out)
        l = l[1]
    return out


@backed(FILE, 'reading.read', AS_IS)
def read(files):
    s = begun(files)
    if type(files) is tuple:
        s = one_file(1, files[0], s)
    entries = onto(get(6, s), onto(get(12, s), 0))
    names = with_names(onto(onto(get(13, s), 0), get(11, s)), get(3, s))
    return (get(14, s), (entries, (names, all_words(s))))


# the names that the imports of a text have, in order
@backed(FILE, 'reading.imported', AS_IS)
def imported(text):
    x = words(text, begun(0))
    l = x[0]
    out = 0
    while type(l) is tuple:
        if kind(l) == 'import' and named(l[1]):
            out = (onto(get(named(l[1]), get(3, x[1]))[0], 0), out)
        l = l[1]
    return onto(out, 0)


# ---------- a program and its proof
# the number that each word of another file has here: (number there -> number here, s)
def shared(l, s):
    n = 1
    table = 0
    while type(l) is tuple:
        x = numbered(onto(l[0], 0), s)
        table = put(n, x[0], table)
        s = x[1]
        n = n + 1
        l = l[1]
    return (table, s)


def relabelled(d, table):
    l = d[1][0]
    out = 0
    while type(l) is tuple:
        out = ((l[0][0], (get(l[0][1][0], table), l[0][1][1])), out)
        l = l[1]
    return (d[0], (onto(out, 0), d[1][1]))


# word -> (the entry with this name, 1 if its proof holds)
def by_name(entries, names, holds, s):
    table = 0
    n = 1
    while type(entries) is tuple:
        proved = 0
        if type(holds) is tuple:
            if holds[0][0] == n:
                proved = 1 if holds[0][1] == 0 else 0
                holds = holds[1]
        x = numbered(onto(names[0][0], 0), s)
        s = x[1]
        table = put(x[0], (entries[0], proved), table)
        entries = entries[1]
        names = names[1]
        n = n + 1
    return (table, s)


# e is what the program says, and p what the file with the proofs has under that name
def shown(e, p, table):
    if type(p) is not tuple:
        return 'missing'
    right = relabelled(e[1][1][0], table)
    if p[0][0] == 'def':
        return 0 if same(p[0][1][1][0], right) else 'different'
    if p[1] == 0:
        return 'missing'
    if same(p[0][1][0], relabelled(e[1][0], table)) == 0:
        return 'different'
    return 0 if same(p[0][1][1][0], right) else 'different'


# `proofs` and `program` are what `read` gives after the mistake, for the file with the proofs and for the program, and `holds` is what `checked` says of the
# proofs. Every definition in the first file of the program must be a theorem with a proof that holds, or the same definition there. Those that are not
# are given: (the name of the rule, 'missing' or 'different')
@backed(FILE, 'reading.unsaid', AS_IS)
def unsaid(proofs, holds, program):
    x = shared(proofs[1][1], begun(0))
    x = by_name(proofs[0], proofs[1][0], holds, x[1])
    theirs = x[0]
    x = shared(program[1][1], x[1])
    table = x[0]
    s = x[1]
    l = program[0]
    names = program[1][0]
    out = 0
    while type(l) is tuple:
        if l[0][0] == 'def':
            if names[0][1][0] == 1:
                x = numbered(onto(names[0][0], 0), s)
                s = x[1]
                why = shown(l[0], get(x[0], theirs), table)
                if why != 0:
                    out = ((names[0][0], why), out)
        l = l[1]
        names = names[1]
    return onto(out, 0)


# ---------- the rules that a file only states
# the number of a word, or 0 if it is not there
def word_at(w, l):
    n = 1
    while type(l) is tuple:
        if l[0] == w:
            return n
        l = l[1]
        n = n + 1
    return 0


def nth(n, l):
    while 1 < n:
        l = l[1]
        n = n - 1
    return l[0]


# the characters after `quote.`, or 0
def quoted(w):
    q = (113, (117, (111, (116, (101, (46, 0))))))
    while type(q) is tuple:
        if type(w) is not tuple:
            return 0
        if w[0] != q[0]:
            return 0
        w = w[1]
        q = q[1]
    return w


def labels_of(d):
    l = d[1][0]
    out = 0
    while type(l) is tuple:
        out = (l[0][1][0], out)
        l = l[1]
    return onto(out, 0)


# without the words a and b
def but(a, b, l):
    out = 0
    while type(l) is tuple:
        if l[0] != a:
            if l[0] != b:
                out = (l[0], out)
        l = l[1]
    return onto(out, 0)


# a box with this label on the wires that come in, and a box k that takes what it gives
def one_after(f, n, k, outs):
    return (0, (((1, (f, (counted(n), (n + 1, 0)))), ((2, (k, ((n + 1, 0), outs))), 0)), (counted(n), outs)))


# k on each of the wires that come in: with del they are gone, with copy there are two boxes f, each on one half of the copies
def on_each(n, k, two):
    out = 0
    i = n
    while 0 < i:
        out = ((i, (k, ((i, 0), (n + 2 * i - 1, (n + 2 * i, 0)) if two else 0))), out)
        i = i - 1
    return out


def halves(n, first):
    out = 0
    i = n
    while 0 < i:
        out = (n + 2 * i - first, out)
        i = i - 1
    return out


def twice(f, n, k):
    a = 3 * n + 1
    boxes = (onto(onto(on_each(n, k, 1), 0), ((n + 1, (f, (halves(n, 1), (a, 0)))), ((n + 2, (f, (halves(n, 0), (a + 1, 0)))), 0))))
    return (0, (boxes, (counted(n), (a, (a + 1, 0)))))


# f ; copy = copy ... ; f * f, for any f
def for_copying(e, f, copy):
    left = e[1][0]
    n = length(left[1][1][0])
    if same(left, one_after(f, n, copy, (n + 2, (n + 3, 0)))) == 0:
        return 0
    return same(e[1][1][0], twice(f, n, copy))


# it says that erasing the results of some boxes is erasing their inputs
def for_erasing(e, dels):
    left = e[1][0]
    right = e[1][1][0]
    if type(left[1][1][1]) is tuple or type(right[1][1][1]) is tuple:
        return 0
    if type(but(dels, 0, labels_of(right))) is tuple or type(but(dels, 0, labels_of(left))) is not tuple:
        return 0
    return 1 if length(right[1][0]) == length(right[1][1][0]) else 0


# quote.f * id ; run = f. Several inputs come as pairs
def for_running(e, text):
    left = e[1][0]
    n = length(left[1][1][0])
    run = word_at(spelled('run'), text)
    cons = word_at(spelled('cons'), text)
    l = but(run, cons, labels_of(left))
    if n == 0 or length(l) != 1:
        return 0
    q = l[0]
    f = quoted(nth(q, text))
    f = word_at(f, text) if type(f) is tuple else 0
    if f == 0:
        return 0
    if same(e[1][1][0], (0, (((1, (f, (counted(n), (n + 1, 0)))), 0), (counted(n), (n + 1, 0))))) == 0:
        return 0
    boxes = ((1, (q, (0, (n + 1, 0)))), 0)
    w = n
    next = n + 2
    i = n - 1
    while 0 < i:
        boxes = ((next, (cons, ((i, (w, 0)), (next, 0)))), boxes)
        w = next
        next = next + 1
        i = i - 1
    boxes = ((next, (run, ((n + 1, (w, 0)), (next, 0)))), boxes)
    return same(left, (0, (onto(boxes, 0), (counted(n), (next, 0)))))


# the word that this rule introduces, or 0: one box with nothing else, that is not on the right side
def introduced(e):
    left = e[1][0]
    l = labels_of(left)
    if length(l) != 1:
        return 0
    b = left[1][0][0][1][1]
    if length(b[0]) != length(left[1][1][0]) or length(b[1]) != length(left[1][1][1]):
        return 0
    return 0 if has(l[0], labels_of(e[1][1][0])) else l[0]


# the characters of what a definition or a rule is about: its name without _def
def about(w):
    w = onto(w, 0)
    return onto(w[1][1][1][1], 0) if of_definition(w) else 0


# ---------- what a rule erases
def wires_noted(l, table):
    while type(l) is tuple:
        table = put(l[0], 1, table)
        l = l[1]
    return table


def any_noted(l, table):
    while type(l) is tuple:
        if get(l[0], table):
            return 1
        l = l[1]
    return 0


# for each box of a diagram, in order: 1 if nothing that comes out needs it
def unneeded(d):
    needed = wires_noted(d[1][1][1], 0)
    l = onto(d[1][0], 0)
    out = 0
    while type(l) is tuple:
        if any_noted(l[0][1][1][1], needed):
            needed = wires_noted(l[0][1][1][0], needed)
            out = (0, out)
        else:
            out = (1, out)
        l = l[1]
    return out


def got_all(l, table):
    if type(l) is tuple:
        return (get(l[0], table), got_all(l[1], table))
    return 0


def put_each(l, n, step, table):
    while type(l) is tuple:
        table = put(l[0], n, table)
        n = n + step
        l = l[1]
    return table


def found_as(key, l):
    while type(l) is tuple:
        if l[0][0] == key:
            return l[0][1]
        l = l[1]
    return 0


# for each box a number for what it gives, the same for the same box on the same inputs, and 0 for `copy` and `del`. So far: (the next number, those that there are)
def numbered_boxes(d, copy, dels, so):
    wires = put_each(d[1][1][0], 1, 1, 0)
    l = d[1][0]
    out = 0
    while type(l) is tuple:
        word = l[0][1][0]
        args = got_all(l[0][1][1][0], wires)
        outs = l[0][1][1][1]
        n = 0
        if word == copy:
            wires = put_each(outs, args[0], 0, wires)
        else:
            if word != dels:
                n = found_as((word, args), so[1])
                if n == 0:
                    n = so[0]
                    so = (n + length(outs) + 1, (((word, args), n), so[1]))
                wires = put_each(outs, n, 1, wires)
        out = (n, out)
        l = l[1]
    return (onto(out, 0), so)


# the words of the boxes that this side runs, and the other one doesn't: all of them, or only those that it also erases
def only_here(d, mine, others, every):
    l = d[1][0]
    free = unneeded(d)
    out = 0
    while type(l) is tuple:
        if free[0] + every:
            if mine[0]:
                if has(mine[0], others) == 0:
                    out = (l[0][1][0], out)
        l = l[1]
        free = free[1]
        mine = mine[1]
    return onto(out, 0)


# for the two sides of a rule: the words of the boxes that one of them runs and the other one doesn't
def differing(e, text, every):
    left = e[1][0]
    right = e[1][1][0]
    copy = word_at(spelled('copy'), text)
    dels = word_at(spelled('del'), text)
    x = numbered_boxes(left, copy, dels, (length(left[1][1][0]) + 1, 0))
    y = numbered_boxes(right, copy, dels, x[1])
    return onto(onto(only_here(left, x[0], y[0], every), 0), only_here(right, y[0], x[0], every))


# all words that are in the diagrams of these, and of those again. meant: word -> the diagram that says what it is, or 0. quotes: whether to look into what is quoted
def reached(begin, meant, quotes, text):
    seen = 0
    out = 0
    todo = (begin, 0)
    while type(todo) is tuple:
        l = todo[0]
        todo = todo[1]
        while type(l) is tuple:
            w = l[0]
            l = l[1]
            if get(w, seen) == 0:
                seen = put(w, 1, seen)
                out = (w, out)
                d = get(w, meant)
                if type(d) is tuple:
                    todo = (labels_of(d), todo)
                if quotes:
                    q = quoted(nth(w, text))
                    if type(q) is tuple:
                        todo = ((word_at(q, text), 0), todo)
    return onto(out, 0)


# does one side have a `run` that the other one doesn't have? Then the rule may be right only for programs that end, and other examples don't show that
def one_sided(e, meant, text):
    l = reached(differing(e, text, 1), meant, 0, text)
    if has(word_at(spelled('run'), text), l):
        return 1
    return has(word_at(spelled('checked'), text), l)


# the word f for the word quote.f, if it is there, and any other word itself: what one of the two is says what the other one is
def same_name(w, text):
    q = quoted(nth(w, text))
    if type(q) is tuple:
        f = word_at(q, text)
        if f:
            return f
    return w


# known: word -> 1 if it has a def or an earlier rule says what it is, 2 if only a later rule does. May a rule say that `new` is made of these?
def says_what(new, l, known, text):
    if get(same_name(new, text), known) == 1:
        return 0
    while type(l) is tuple:
        f = same_name(l[0], text)
        k = get(f, known)
        if k == 2:
            return 0
        if k == 0:
            if type(quoted(nth(l[0], text))) is tuple:
                return 0
        if f == same_name(new, text):
            return 0
        l = l[1]
    return 1


# the boxes of Chyp itself
def basic_names():
    l = ('band', ('bor', ('bxor', ('shl', ('shr', ('wrap', ('peek', ('poke', ('symsize', ('symbyte', 0))))))))))
    l = ('eq', ('lt', ('add', ('sub', ('mul', ('div', ('mod', ('assoc', ('stop', ('checked', l))))))))))
    l = ('run', ('pev', ('comp', ('ite', ('body', ('dyn', ('cons', ('fst', ('snd', ('pairp', l))))))))))
    return ('copy', ('del', l))


# for each of them, the word that it says what it is if it is a definition, and 0 for anything else
def of_defs(l, names, text):
    out = 0
    while type(l) is tuple:
        out = (word_at(about(names[0][0]), text) if l[0][0] == 'def' else 0, out)
        l = l[1]
        names = names[1]
    return onto(out, 0)


def known_at_first(l, defs, text):
    known = 0
    basic = basic_names()
    while type(basic) is tuple:
        w = word_at(spelled(basic[0]), text)
        if w:
            known = put(w, 1, known)
        basic = basic[1]
    while type(l) is tuple:
        if defs[0]:
            known = put(defs[0], 1, known)
        if l[0][0] == 'given':
            b = labels_of(l[0][1][0])
            if length(b) == 1:
                f = same_name(b[0], text)
                if get(f, known) == 0:
                    known = put(f, 2, known)
        l = l[1]
        defs = defs[1]
    return known


# what a rule is: (what, words)
def sort_of(e, known, text):
    l = labels_of(e[1][0])
    copy = word_at(spelled('copy'), text)
    dels = word_at(spelled('del'), text)
    if for_erasing(e, dels):
        return ('erases', but(dels, 0, l))
    l = but(copy, dels, l)
    if copy and length(l) == 1:
        if for_copying(e, l[0], copy):
            return ('copies', l)
    if for_running(e, text):
        return ('runs', but(word_at(spelled('run'), text), word_at(spelled('cons'), text), l))
    new = introduced(e)
    if new:
        if says_what(new, labels_of(e[1][1][0]), known, text):
            return ('new', (new, labels_of(e[1][1][0])))
    return ('other', 0)


# the words that definitions, and rules that introduce a box, say something about: word -> the diagram
def all_meant(l, defs):
    meant = 0
    while type(l) is tuple:
        w = defs[0]
        if l[0][0] == 'given':
            w = introduced(l[0])
        if w:
            if get(w, meant) == 0:
                meant = put(w, l[0][1][1][0], meant)
        l = l[1]
        defs = defs[1]
    return meant


# the rules that the proofs name: number of the entry -> 1
def named_by_proofs(l):
    used = 0
    while type(l) is tuple:
        todo = l[0][1][1][1]
        while type(todo) is tuple:
            how = todo[0][1][0]
            if how[0] == 'rule':
                used = put(how[1][0], 1, used)
            if how[0] == 'simp':
                used = all_used(how[1][1][0], all_used(how[1][1][1], used))
            todo = todo[1]
        l = l[1]
    return used


def all_used(l, used):
    while type(l) is tuple:
        used = put(l[0][0], 1, used)
        l = l[1]
    return used


# what a number that is written there says as a test: 1 yes, 0 no, and 2 if this is not n. and digits
def says_yes(w):
    if length(w) < 3:
        return 2
    if w[0] != 110 or w[1][0] != 46:
        return 2
    w = w[1][1]
    yes = 0
    while type(w) is tuple:
        if digit(w[0]) == 0:
            return 2
        if w[0] != 48:
            yes = 1
        w = w[1]
    return yes


# n.5 * id * id ; ite = id * del: what an `ite` takes when its test is a number that is written there
def chooses(e, text):
    l = labels_of(e[1][0])
    ite = word_at(spelled('ite'), text)
    if length(l) != 2 or ite == 0:
        return 0
    c = l[0] if l[1][0] == ite else l[1][0]
    yes = says_yes(nth(c, text))
    if yes == 2:
        return 0
    test = (1, (c, (0, (3, 0))))
    if same(e[1][0], (0, ((test, ((2, (ite, ((3, (1, (2, 0))), (4, 0)))), 0)), ((1, (2, 0)), (4, 0))))) == 0:
        return 0
    gone = (1, (word_at(spelled('del'), text), ((2 if yes else 1, 0), 0)))
    return same(e[1][1][0], (0, ((gone, 0), ((1, (2, 0)), (1 if yes else 2, 0)))))


# a rule that is tried holds for what it was tried on. Without inputs that is all there is
def only_tried(e, text):
    return 0 if type(e[1][0][1][1][0]) is not tuple or chooses(e, text) else 1


# is there a rule in the first file?
def states_more(l, names):
    l = l[1]                                # the first one is none of the file
    names = names[1]
    while type(l) is tuple:
        if l[0][0] == 'given':
            if names[0][1][0] == 1:
                return 1
        l = l[1]
        names = names[1]
    return 0


# `got` is what `read` gives after the mistake. For each rule that its first file states: (number of the entry, (what it is, words)), where that is
#   'copies'  for any box: using its result twice is making it twice            the box
#   'runs'    for any definition f: running quote.f is f                        quote.f
#   'erases'  true if these end: erasing their results is erasing their inputs    the boxes, without `del`
#   'new'     says what a box is that has no definition, for the first time     the box, and then the boxes that it is made of
#   'other'   has to be tried, or believed    (the boxes that one side runs and erases, if the other one doesn't run them: they have to end,
#                                              1 if a proof rests on it and trying it doesn't show that it holds for all inputs, and 0 if not,
#                                              all words that it is made of, its definitions too)
#   'apart'   the same, and one side has a `run` that the other one doesn't have, so it has to be tried with programs that stop
@backed(FILE, 'reading.stated', AS_IS)
def stated(got):
    l = got[0]
    names = got[1][0]
    text = got[1][1]
    if states_more(l, names) == 0:
        return 0
    defs = of_defs(l, names, text)
    meant = all_meant(l, defs)
    known = known_at_first(l, defs, text)
    used = named_by_proofs(l)
    n = 1
    out = 0
    while type(l) is tuple:
        if l[0][0] == 'given':
            what = sort_of(l[0], known, text)
            if what[0] == 'new':
                known = put(same_name(what[1][0], text), 1, known)
            if names[0][1][0] == 1:
                if what[0] == 'other':
                    needs = reached(onto(labels_of(l[0][1][0]), labels_of(l[0][1][1][0])), meant, 1, text)
                    rests = only_tried(l[0], text) if get(n, used) else 0
                    what = ('apart' if one_sided(l[0], meant, text) else 'other', (differing(l[0], text, 0), (rests, needs)))
                if 1 < n:
                    out = ((n, what), out)
        l = l[1]
        names = names[1]
        n = n + 1
    return onto(out, 0)


# ---------- what to try a rule on
def some_values(l):
    m = 0 - 1
    out = (0, (1, (2, (5, (m, ((1, 2), (((0, 1), 2), ('a', (('b', (3, 0)), 0)))))))))
    while type(l) is tuple:
        if length(out) < 40:
            v = l[0]
            if has(v, out) == 0:
                out = (v, out)
            if type(v) is int:
                if has(v + 1, out) == 0:
                    out = (v + 1, out)
                if has(v - 1, out) == 0:
                    out = (v - 1, out)
        l = l[1]
    return out


# the same, with programs in front: one that stops, two that stop on some inputs only, and some that never do. If one side stops and the other one doesn't,
# then only one of them runs that program, and it could as well be one that never ends
def and_programs(l):
    stop = ('op', 'stop')
    first = ('op', 'fst')
    second = ('op', 'snd')
    l = (('op', 'add'), (first, (second, l)))
    return (stop, (('if', (first, (first, stop))), (('if', (second, (first, stop))), l)))


# which value input i gets in round r. a goes over all of them, and b is one of the first ten, or the same as a. Every other input gets a or b
def which_value(i, r, m):
    a = r % m
    b = r // m
    c = b % 10
    if c == 9:
        c = a
    if (i + b // 10) % 2 == 0:
        c = a
    return (c + i // 2 * (b + 1)) % m + 1


# for a rule with n inputs, given the values that its constants have: a list of what to give it, each a list of n values
@backed(FILE, 'reading.tries', AS_IS)
def tries(n, own, programs):
    l = some_values(own)
    if programs:
        l = and_programs(l)
    m = length(l)
    r = 1
    if n == 1:
        r = m
    if n == 2:
        r = 20 * m
    if 2 < n:
        r = 40 * m
    out = 0
    while 0 < r:
        r = r - 1
        one = 0
        i = n
        while 0 < i:
            i = i - 1
            one = (nth(which_value(i, r, m), l), one)
        out = (one, out)
    return out


# word -> the number of the file that says what it is, with a def or a rule
def all_places(l, names, defs, text):
    places = 0
    while type(l) is tuple:
        w = defs[0]
        if l[0][0] == 'given':
            w = introduced(l[0])
        if w:
            if get(same_name(w, text), places) == 0:
                places = put(same_name(w, text), names[0][1][0], places)
        l = l[1]
        names = names[1]
        defs = defs[1]
    return places


def files_of(l, places, out):
    while type(l) is tuple:
        f = get(l[0], places)
        if f:
            if has(f, out) == 0:
                out = (f, out)
        l = l[1]
    return out


# the rules that the proofs name, each once, in order: (number, (words, files)). If a rule of another file neither holds by its form nor says what a box is, it says
# something about these words, and these files say what they are. Somebody has to look whether the words have a meaning, and whether the files are as they were
# when the rule was checked. Otherwise (0, 0)
@backed(FILE, 'reading.relied', AS_IS)
def relied(got):
    used = named_by_proofs(got[0])
    if used == 0:
        return 0
    l = got[0]
    names = got[1][0]
    text = got[1][1]
    defs = of_defs(l, names, text)
    known = known_at_first(l, defs, text)
    meant = all_meant(l, defs)
    places = all_places(l, names, defs, text)
    n = 1
    out = 0
    while type(l) is tuple:
        about_these = (0, 0)
        if l[0][0] == 'given':
            what = sort_of(l[0], known, text)
            if what[0] == 'new':
                known = put(same_name(what[1][0], text), 1, known)
            if what[0] == 'erases' or what[0] == 'other':
                if get(n, used):
                    if names[0][1][0] != 1:
                        b = onto(labels_of(l[0][1][0]), labels_of(l[0][1][1][0]))
                        about_these = (b, files_of(reached(b, meant, 1, text), places, 0))
        if get(n, used):
            out = ((n, about_these), out)
        l = l[1]
        names = names[1]
        n = n + 1
    return onto(out, 0)
