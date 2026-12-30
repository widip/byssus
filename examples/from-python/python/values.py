from letters import letters
# What the two languages are made of. Everything here is small Python, so it is a Chyp program too.
#
# A Chyp program is a value made of whole numbers, pairs and the words below. A Python program is a text: the list of its
# characters, (100, (101, (102, 0))), numbers from 0 to 255.


def fst(a):
    return a[0] if type(a) is tuple else 0


def snd(a):
    return a[1] if type(a) is tuple else 0


# ------------------------------------------------------------ lists
# the items of a, turned round, and then b
def onto(a, b):
    while type(a) is tuple:
        b = (a[0], b)
        a = a[1]
    return b


def join(a, b):
    return onto(onto(a, 0), b)


def size(a):
    n = 0
    while type(a) is tuple:
        n = n + 1
        a = a[1]
    return n


def has(list, item):
    while type(list) is tuple:
        if list[0] == item:
            return 1
        list = list[1]
    return 0


# the value that goes with a key in ((key, value), ...), as (1, value), or 0
def find(table, key):
    while type(table) is tuple:
        if fst(table[0]) == key:
            return (1, snd(table[0]))
        table = table[1]
    return 0


# ------------------------------------------------------------ the words
def word(name, w, rest):
    return ((name, w), rest)


# what programs are made of, and the operations. (its letters, the word)
def words():
    t = word(letters('id'), 'id', word(letters('const'), 'const', word(letters('op'), 'op', word(letters('seq'), 'seq', 0))))
    t = word(letters('fork'), 'fork', word(letters('if'), 'if', word(letters('rec'), 'rec', word(letters('call'), 'call', t))))
    t = word(letters('S'), 'S', word(letters('D'), 'D', word(letters('P'), 'P', t)))
    t = word(letters('fst'), 'fst', word(letters('snd'), 'snd', word(letters('pairp'), 'pairp', word(letters('eq'), 'eq', t))))
    t = word(letters('lt'), 'lt', word(letters('add'), 'add', word(letters('sub'), 'sub', word(letters('mul'), 'mul', t))))
    t = word(letters('div'), 'div', word(letters('mod'), 'mod', word(letters('ite'), 'ite', word(letters('run'), 'run', t))))
    t = word(letters('pev'), 'pev', word(letters('comp'), 'comp', word(letters('dyn'), 'dyn', word(letters('assoc'), 'assoc', t))))
    t = word(letters('band'), 'band', word(letters('bor'), 'bor', word(letters('bxor'), 'bxor', t)))
    return word(letters('shl'), 'shl', word(letters('shr'), 'shr', word(letters('wrap'), 'wrap', t)))


# the letters of a word, or 0 if it is none of ours
def spelled(w, table):
    while type(table) is tuple:
        if table[0][1] == w:
            return table[0][0]
        table = table[1]
    return 0


# ------------------------------------------------------------ the two types: what is no program of the language becomes one
def closed_with(v, table):
    if type(v) is tuple:
        return (closed_with(v[0], table), closed_with(v[1], table))
    if type(v) is int:
        return v
    return v if spelled(v, table) else 0


# any value -> a Chyp program: words that are not ours, and names of definitions, become 0
def closed(v):
    return closed_with(v, words())


# any value -> a text: what is not a character becomes ?
def text(v):
    out = 0
    while type(v) is tuple:
        c = v[0]
        good = 1 if type(c) is int and 0 <= c and c < 256 else 0
        out = (c if good else 63, out)
        v = v[1]
    return onto(out, 0)


# ------------------------------------------------------------ values written as Python. `out` is a text turned round
def put(out, t):
    return onto(t, out)


def put_digits(out, n):
    if n >= 10:
        out = put_digits(out, n // 10)
    return (48 + n % 10, out)


def put_number(out, n):
    if n < 0:
        return put_digits((45, out), 0 - n)
    return put_digits(out, n)


# is it a list of 3 or more characters that can be seen?
def is_text(v):
    n = 0
    while type(v) is tuple:
        c = v[0]
        if type(c) is not int:
            return 0
        if (c < 32 or c > 126) and c != 10:
            return 0
        n = n + 1
        v = v[1]
    return 1 if v == 0 and n > 2 else 0


def put_quoted(out, t):
    out = (39, out)
    while type(t) is tuple:
        c = t[0]
        if c == 10:
            out = put(out, letters('\\n'))
        elif c == 39 or c == 92:
            out = (c, (92, out))
        else:
            out = (c, out)
        t = t[1]
    return (39, out)


def put_value(out, v, table):
    ends = 0
    while type(v) is tuple and not is_text(v):
        out = put(put_value((40, out), v[0], table), letters(', '))
        ends = ends + 1
        v = v[1]
    if type(v) is tuple:
        out = (41, put_quoted(put(out, letters('letters(')), v))
    elif type(v) is int:
        out = put_number(out, v)
    else:
        out = put_quoted(out, spelled(v, table))
    while ends:
        out = (41, out)
        ends = ends - 1
    return out


# ------------------------------------------------------------ and read again. Gives (value, what is left of the text)
def digit(c):
    return 1 if type(c) is int and 48 <= c and c < 58 else 0


def read_digits(s, n):
    while digit(fst(s)):
        n = n * 10 + s[0] - 48
        s = s[1]
    return (n, s)


# after the opening quote. \n, \t, \', \" and \\ are the only escapes. A quote that never closes leaves 0
def read_quoted(s, quote):
    out = 0
    while type(s) is tuple:
        c, s = s
        if c == quote:
            return (onto(out, 0), (1, s))
        if c == 10:
            return (0, 0)
        if c == 92:
            c = fst(s)
            s = snd(s)
            if c == 110:
                c = 10
            elif c == 116:
                c = 9
            elif c != 39 and c != 34 and c != 92:
                return (0, 0)
        out = (c, out)
    return (0, 0)


def skip(s, n):
    while n > 0:
        s = snd(s)
        n = n - 1
    return s


def read_value(s, table):
    c = fst(s)
    if c == 40:
        a, s = read_value(s[1], table)
        b, s = read_value(skip(s, 2), table)
        return ((a, b), snd(s))
    if c == 39:
        w, s = read_quoted(s[1], 39)
        return (snd(find(table, w)), snd(s))
    if c == 108:
        t, s = read_quoted(skip(s, 9), 39)
        return (t, skip(s, 2))
    if c == 45:
        n, s = read_digits(s[1], 0)
        return (0 - n, s)
    return read_digits(s, 0)
