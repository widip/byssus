# A Chyp program that runs Chyp programs needs this in its translation: `run`, in Python.
def assoc(key, table):
    while type(table) is tuple:
        if type(table[0]) is tuple and table[0][0] == key:
            return table[0][1]
        table = table[1]
    return 0


def operate(o, v):
    a = first(v)
    b = second(v)
    if o == 'fst':
        return a
    if o == 'snd':
        return b
    if o == 'pairp':
        return 1 if type(v) is tuple else 0
    if o == 'dyn':
        return v
    if o == 'eq':
        return 1 if a == b else 0
    if o == 'ite':
        return first(b) if a else second(b)
    if o == 'run':
        return run(a, b)
    if o == 'pev':
        return ('seq', (('fork', (('const', b), ('id', 0))), a))
    if o == 'comp':
        return ('seq', (a, b))
    if o == 'assoc':
        return assoc(a, b)
    a = num(a)
    b = num(b)
    if o == 'lt':
        return 1 if a < b else 0
    if o == 'add':
        return a + b
    if o == 'sub':
        return a - b
    if o == 'mul':
        return a * b
    if o == 'div':
        return div(a, b)
    if o == 'mod':
        return mod(a, b)
    if o == 'band':
        return a & b
    if o == 'bor':
        return a | b
    if o == 'bxor':
        return a ^ b
    if o == 'shl':
        return shl(a, b)
    if o == 'shr':
        return shr(a, b)
    if o == 'wrap':
        return wrap(a, b)
    return 0


def run(p, x):
    while type(p) is tuple:
        t, a = p
        if t == 'id':
            return x
        if t == 'const':
            return a
        if t == 'op':
            return operate(a, x)
        if type(a) is not tuple:
            return 0
        if t == 'rec':
            return enter(a[0], a[1], x)
        if t == 'seq':
            x = run(a[0], x)
            p = a[1]
        elif t == 'fork':
            return (run(a[0], x), run(a[1], x))
        elif t == 'if' and type(a[1]) is tuple:
            p = a[1][0] if run(a[0], x) else a[1][1]
        else:
            return 0
    return 0


# the programs of the supercompiler: functions whose variables have numbers
def enter(functions, f, x):
    return block(functions, second(f), fill(first(f), x, 0))


def fill(s, x, known):
    while first(s) == 'P':
        known = fill(first(second(s)), first(x), known)
        s = second(second(s))
        x = second(x)
    return ((s[1], x), known) if first(s) == 'D' else known


def shape(s, known):
    t = first(s)
    if t == 'S':
        return s[1]
    if t == 'D':
        return assoc(s[1], known)
    return (shape(first(second(s)), known), shape(second(second(s)), known)) if t == 'P' else 0


def block(functions, b, known):
    return shape(second(b), lines(functions, first(b), known, needs_shape(second(b), 0)))


# the last line comes first. What nobody needs is not computed
def lines(functions, b, known, need):
    if type(b) is not tuple:
        return known
    k, r = b[0]
    if not assoc(k, need):
        return lines(functions, b[1], known, need)
    known = lines(functions, b[1], known, needs(r, need))
    return ((k, line(functions, first(r), second(r), known)), known)


def line(functions, t, a, known):
    if t == 'op':
        return operate(first(a), shape(second(a), known))
    if t == 'call':
        return enter(functions, assoc(first(a), functions), shape(second(a), known))
    b = second(a)
    return block(functions, first(b) if shape(first(a), known) else first(second(b)), known)


def needs_shape(s, need):
    while first(s) == 'P':
        need = needs_shape(first(second(s)), need)
        s = second(second(s))
    return ((s[1], 1), need) if first(s) == 'D' else need


def needs(r, need):
    t, a = r
    if t == 'if':
        b = second(a)
        need = needs_shape(first(a), need)
        need = needs_block(first(b), need)
        return needs_block(first(second(b)), need)
    return needs_shape(second(a), need)


def needs_block(b, need):
    need = needs_shape(second(b), need)
    b = first(b)
    while type(b) is tuple:
        k, r = b[0]
        need = needs(r, need) if assoc(k, need) else need
        b = b[1]
    return need
