# ------------------------------------------------------------ from Chyp to Python
# First the program is written as steps, each with a variable of its own: what is known of a wire is (S, a value), (D, a
# variable) or (P, (a, b)), as in the supercompiler, and here also (fst, a) and (snd, a). A step is (variable, (what, how)).
# The state is (next variable, (steps, last one first, (number of rec's, their functions))).
def step(what, how, state):
    k, more = state
    return (('D', k), (k + 1, (((k, (what, how)), more[0]), more[1])))


def part(which, s):
    if fst(s) == 'P':
        return fst(snd(s)) if which == 'fst' else snd(snd(s))
    if fst(s) == 'S':
        return ('S', fst(snd(s)) if which == 'fst' else snd(snd(s)))
    return (which, s)


# the steps of one side of a choice are kept apart: (steps, result)
def side_of(c, s, state):
    r, inner = steps_of(c, s, (state[0], (0, state[1][1])))
    return ((onto(inner[1][0], 0), r), (inner[0], (state[1][0], inner[1][1])))


def steps_of(c, s, state):
    t = fst(c)
    a = snd(c)
    if t == 'id':
        return (s, state)
    if t == 'const':
        return (('S', a), state)
    if t == 'op':
        if a == 'fst' or a == 'snd':
            return (part(a, s), state)
        return step('op', (a, s), state)
    if type(a) is not tuple:
        return (('S', 0), state)
    if t == 'seq':
        r, state = steps_of(a[0], s, state)
        return steps_of(a[1], r, state)
    if t == 'fork':
        r, state = steps_of(a[0], s, state)
        q, state = steps_of(a[1], s, state)
        return (('P', (r, q)), state)
    if t == 'if' and type(a[1]) is tuple:
        r, state = steps_of(a[0], s, state)
        yes, state = side_of(a[1][0], s, state)
        no, state = side_of(a[1][1], s, state)
        return step('if', (r, (yes, no)), state)
    if t == 'rec':
        n, table = state[1][1]
        table = add_functions(n, a[0], table)
        state = (state[0], (state[1][0], (n + 1, table)))
        return copy_block(n, snd(a[1]), fill(fst(a[1]), s, 0), state)
    return (('S', 0), state)


# (its key, (its number, its program)). The key has the number of the rec, since two of them may use the same names
def add_functions(n, functions, table):
    while type(functions) is tuple:
        f = functions[0]
        table = (((n, fst(f)), (size(table), snd(f))), table)
        functions = functions[1]
    return table


def fill(s, x, known):
    while fst(s) == 'P':
        known = fill(fst(snd(s)), part('fst', x), known)
        x = part('snd', x)
        s = snd(snd(s))
    return ((snd(s), x), known) if fst(s) == 'D' else known


# ------------------------------------------------------------ the steps of a rec, with new variables, and without what nobody needs
def shape_of(s, known):
    t = fst(s)
    if t == 'P':
        return ('P', (shape_of(fst(snd(s)), known), shape_of(snd(snd(s)), known)))
    if t == 'D':
        found = find(known, snd(s))
        return snd(found) if found else ('S', 0)
    return ('S', snd(s))


def needs_shape(s, need):
    while fst(s) == 'P':
        need = needs_shape(fst(snd(s)), need)
        s = snd(snd(s))
    return (snd(s), need) if fst(s) == 'D' else need


def needs(r, need):
    a = snd(r)
    if fst(r) == 'if':
        need = needs_block(fst(snd(a)), needs_shape(fst(a), need))
        return needs_block(fst(snd(snd(a))), need)
    return needs_shape(snd(a), need)


def needs_block(b, need):
    need = needs_shape(snd(b), need)
    b = fst(b)
    while type(b) is tuple:
        need = needs(snd(b[0]), need) if has(need, fst(b[0])) else need
        b = b[1]
    return need


# the needed steps, the first one first
def needed(b):
    need = needs_shape(snd(b), 0)
    b = fst(b)
    out = 0
    while type(b) is tuple:
        if has(need, fst(b[0])):
            need = needs(snd(b[0]), need)
            out = (b[0], out)
        b = b[1]
    return out


def copy_side(n, b, known, state):
    r, inner = copy_block(n, b, known, (state[0], (0, state[1][1])))
    return ((onto(inner[1][0], 0), r), (inner[0], (state[1][0], inner[1][1])))


def copy_block(n, b, known, state):
    todo = needed(b)
    while type(todo) is tuple:
        k, r = todo[0]
        t = fst(r)
        a = snd(r)
        if t == 'if':
            test = shape_of(fst(a), known)
            yes, state = copy_side(n, fst(snd(a)), known, state)
            no, state = copy_side(n, fst(snd(snd(a))), known, state)
            v, state = step('if', (test, (yes, no)), state)
        elif t == 'call':
            v, state = step('call', ((n, fst(a)), shape_of(snd(a), known)), state)
        else:
            v, state = step('op', (fst(a), shape_of(snd(a), known)), state)
        known = ((k, v), known)
        todo = todo[1]
    return (shape_of(snd(b), known), state)


# ------------------------------------------------------------ writing it down. w is (the words, the functions)
def put_name(out, n):
    return (97 + n, out) if n < 26 else put_number((118, out), n)


def put_shape(out, s, w):
    t = fst(s)
    a = snd(s)
    if t == 'S':
        return put_value(out, a, w[0])
    if t == 'D':
        return put_name(out, a)
    if t == 'P':
        out = put(put_shape((40, out), fst(a), w), letters(', '))
        return (41, put_shape(out, snd(a), w))
    out = put(out, letters('first(') if t == 'fst' else letters('second('))
    return (41, put_shape(out, a, w))


# as a whole number: what is none counts as 0
def put_num(out, s, w):
    if fst(s) == 'S':
        return put_number(out, snd(s) if type(snd(s)) is int else 0)
    if fst(s) == 'P':
        return (48, out)
    return (41, put_shape(put(out, letters('num(')), s, w))


def put_infix(out, a, sign, b, w):
    return put_num(put(put_num(out, a, w), sign), b, w)


def put_call(out, name, a, b, w):
    out = put(put_num((40, put(out, name)), a, w), letters(', '))
    return (41, put_num(out, b, w))


def put_op(out, o, s, w):
    if o == 'dyn':
        return put_shape(out, s, w)
    if o == 'fst' or o == 'snd':
        return put_shape(out, part(o, s), w)
    if o == 'pairp':
        out = put_shape(put(out, letters('1 if type(')), s, w)
        return put(out, letters(') is tuple else 0'))
    a = part('fst', s)
    b = part('snd', s)
    if o == 'add':
        return put_infix(out, a, letters(' + '), b, w)
    if o == 'sub':
        return put_infix(out, a, letters(' - '), b, w)
    if o == 'mul':
        return put_infix(out, a, letters(' * '), b, w)
    if o == 'band':
        return put_infix(out, a, letters(' & '), b, w)
    if o == 'bor':
        return put_infix(out, a, letters(' | '), b, w)
    if o == 'bxor':
        return put_infix(out, a, letters(' ^ '), b, w)
    if o == 'lt':
        return put(put_infix(put(out, letters('1 if ')), a, letters(' < '), b, w), letters(' else 0'))
    if o == 'eq':
        out = put(put_shape(put(out, letters('1 if ')), a, w), letters(' == '))
        return put(put_shape(out, b, w), letters(' else 0'))
    if o == 'ite':
        out = put(put_shape(out, part('fst', b), w), letters(' if '))
        out = put(put_shape(out, a, w), letters(' else '))
        return put_shape(out, part('snd', b), w)
    if o == 'div':
        return put_call(out, letters('div'), a, b, w)
    if o == 'mod':
        return put_call(out, letters('mod'), a, b, w)
    if o == 'shl':
        return put_call(out, letters('shl'), a, b, w)
    if o == 'shr':
        return put_call(out, letters('shr'), a, b, w)
    if o == 'wrap':
        return put_call(out, letters('wrap'), a, b, w)
    if o == 'run' or o == 'assoc':
        out = put(out, letters('run(') if o == 'run' else letters('assoc('))
        return (41, put_shape(put(put_shape(out, a, w), letters(', ')), b, w))
    if o == 'comp':
        return put_shape(out, ('P', (('S', 'seq'), s if fst(s) == 'P' else ('P', (a, b)))), w)
    if o == 'pev':
        a = ('P', (('P', (('S', 'fork'), ('P', (('P', (('S', 'const'), b)), ('S', ('id', 0)))))), a))
        return put_shape(out, ('P', (('S', 'seq'), a)), w)
    return (48, out)


# the letters of a function's name that Python allows
def base_of(key):
    if type(fst(key)) is tuple:
        key = key[0]
    out = 0
    while type(key) is tuple:
        c = key[0]
        good = 1 if type(c) is int and (97 <= c and c <= 122 or 65 <= c and c <= 90) else 0
        good = 1 if digit(c) and out else good
        out = (c if good else 95, out)
        key = key[1]
    return onto(out, 0) if out else (102, 0)


def put_function(out, key, number):
    return put_number((95, put(out, base_of(snd(key)))), number)


# only the inputs that the function does not know yet are given to it
def put_given(out, params, s, w, begun):
    while fst(params) == 'P':
        out, begun = put_given(out, fst(snd(params)), part('fst', s), w, begun)
        s = part('snd', s)
        params = snd(snd(params))
    if fst(params) != 'D':
        return (out, begun)
    return (put_shape(put(out, letters(', ')) if begun else out, s, w), 1)


def put_step(out, t, a, w):
    if t == 'op':
        return put_op(out, fst(a), snd(a), w)
    f = find(w[1], fst(a))
    if not f:
        return (48, out)
    number, program = f[1]
    out, begun = put_given((40, put_function(out, fst(a), number)), fst(program), snd(a), w, 0)
    return (41, out)


def put_margin(out, n):
    while n > 0:
        out = (32, (32, (32, (32, out))))
        n = n - 1
    return out


# a block, whose result goes to variable k, or is the answer if k is below 0
def put_block(out, b, n, k, w):
    todo, s = b
    while type(todo) is tuple:
        v, r = todo[0]
        todo = todo[1]
        t, a = r
        last = 1 if k < 0 and todo == 0 and s == ('D', v) else 0
        to = 0 - 1 if last else v
        if t != 'if':
            out = (10, put_step(put_goal(put_margin(out, n), to), t, a, w))
            if last:
                return out
        elif a[1][0][0] == 0 and a[1][1][0] == 0:
            out = put_goal(put_margin(out, n), to)
            out = put(put_shape(out, a[1][0][1], w), letters(' if '))
            out = put(put_shape(out, a[0], w), letters(' else '))
            out = (10, put_shape(out, a[1][1][1], w))
            if last:
                return out
        else:
            out = put_shape(put(put_margin(out, n), letters('if ')), a[0], w)
            out = put_block(put(out, letters(':\n')), a[1][0], n + 1, to, w)
            if last:
                todo, s = a[1][1]
            else:
                out = put(put_margin(out, n), letters('else:\n'))
                out = put_block(out, a[1][1], n + 1, to, w)
    return (10, put_shape(put_goal(put_margin(out, n), k), s, w))


def put_goal(out, k):
    return put(out, letters('return ')) if k < 0 else put(put_name(out, k), letters(' = '))


# new variables for the inputs: (shape, next variable)
def params_of(s, n):
    if fst(s) == 'P':
        a, n = params_of(fst(snd(s)), n)
        b, n = params_of(snd(snd(s)), n)
        return (('P', (a, b)), n)
    return (('D', n), n + 1) if fst(s) == 'D' else (s, n)


def put_functions(out, todo, w):
    while type(todo) is tuple:
        key, f = todo[0]
        number, program = f
        params, n = params_of(fst(program), 0)
        out = put_function(put(out, letters('\n\ndef ')), key, number)
        out, begun = put_given((40, out), params, params, w, 0)
        r, state = copy_block(key[0], snd(program), fill(fst(program), params, 0), (n, (0, 0)))
        out = put_block(put(out, letters('):\n')), (onto(state[1][0], 0), r), 1, 0 - 1, w)
        todo = todo[1]
    return out


def begins(s, t):
    while type(t) is tuple:
        if fst(s) != t[0]:
            return 0
        s = snd(s)
        t = t[1]
    return 1


def mentions(s, t):
    while type(s) is tuple:
        if begins(s, t):
            return 1
        s = s[1]
    return 0


def helper(body, name, source):
    return source if mentions(body, name) else 0


def helpers(body):
    out = helper(body, letters('wrap('), source_wrap())
    out = join(helper(body, letters('shr('), source_shr()), out)
    out = join(helper(body, letters('shl('), source_shl()), out)
    out = join(helper(body, letters('mod('), source_mod()), out)
    out = join(helper(body, letters('div('), source_div()), out)
    out = join(helper(body, letters('second('), source_second()), out)
    out = join(helper(body, letters('first('), source_first()), out)
    return join(helper(body, letters('num('), source_num()), out)


# a Chyp program -> a Python program with the same answers. The first line keeps the Chyp program, so nothing is lost
def to_python(x):
    table = words()
    r, state = steps_of(x, ('D', 0), (1, (0, (1, 0))))
    functions = state[1][1][1]
    w = (table, functions)
    body = put_functions(0, onto(functions, 0), w)
    body = put(body, letters('\n\ndef main(a):\n'))
    body = onto(put_block(body, (onto(state[1][0], 0), r), 1, 0 - 1, w), 0)
    if mentions(body, letters('run(')):
        body = join(source_run(), body)
    elif mentions(body, letters('assoc(')):
        body = join(source_assoc(), body)
    body = join(helpers(body), body)
    if mentions(body, letters('letters(')):
        body = join(letters('from letters import letters\n'), body)
    return join(onto(put_value(put(0, letters('# Chyp: ')), x, table), 0), (10, body))


# the Chyp program that such a text keeps
def read_source(y):
    v, rest = read_value(skip(y, 8), words())
    return v
