# ------------------------------------------------------------ from Python to Chyp: the characters in pieces
# A piece is (kind, value): 1 a name (its letters), 2 a number, 3 a text in quotes, 4 a sign (its characters as one number),
# 5 the end of a line, 6 further to the right, 7 back to the left. 0 is what we don't know. The list ends in 0
def letter(c):
    return 1 if type(c) is int and (97 <= c and c <= 122 or 65 <= c and c <= 90 or c == 95) else 0


def read_name(s):
    out = 0
    while letter(fst(s)) or digit(fst(s)):
        out = (s[0], out)
        s = s[1]
    return (onto(out, 0), s)


def skip_comment(s):
    while type(s) is tuple and s[0] != 10:
        s = s[1]
    return s


# blanks at the start of a line: (how many, what follows), without empty lines and comments
def margin(s):
    n = 0
    while type(s) is tuple:
        if s[0] == 35:
            s = skip_comment(s)
        if fst(s) == 32:
            n = n + 1
            s = s[1]
        elif fst(s) == 10:
            n = 0
            s = s[1]
        else:
            return (n, s)
    return (0, 0)


# signs of two characters, such as // and ==, and three with one more =
def read_sign(s):
    c = s[0]
    s = s[1]
    d = fst(s)
    if d == c and (c == 47 or c == 60 or c == 62):
        c = c * 256 + d
        s = s[1]
        d = fst(s)
    if d == 61 and (c == 61 or c == 33 or c == 60 or c == 62 or c == 43 or c == 45 or c == 42):
        c = c * 256 + d
        s = s[1]
    return (c, s)


def known_sign(c):
    if c < 256:
        return has((40, (41, (91, (93, (44, (58, (61, (43, (45, (42, (37, (38, (124, (94, (60, (62, 0)))))))))))))))), c)
    return has((12079, (15420, (15934, (15677, (8509, (15421, (15933, (11069, (11581, (10813, 0)))))))))), c)


# margins is the list of the blanks of the blocks we are in, deep how many brackets are open
def pieces(s):
    out = 0
    margins = (0, 0)
    deep = 0
    n, s = margin(s)
    if n:
        return ((0, 0), 0)
    while type(s) is tuple:
        c = s[0]
        if c == 32:
            s = s[1]
        elif c == 35:
            s = skip_comment(s)
        elif c == 10 and deep:
            s = s[1]
        elif c == 10:
            out = ((5, 0), out)
            n, s = margin(s)
            if n > margins[0]:
                margins = (n, margins)
                out = ((6, 0), out)
            while n < margins[0]:
                margins = margins[1]
                out = ((7, 0), out)
            if n != margins[0]:
                return ((0, 0), 0)
        elif letter(c):
            v, s = read_name(s)
            out = ((1, v), out)
        elif digit(c):
            v, s = read_digits(s, 0)
            if c == 48 and v or c == 48 and out != 0 and digit(fst(s)) or letter(fst(s)):
                return ((0, 0), 0)
            out = ((2, v), out)
        elif c == 39 or c == 34:
            v, s = read_quoted(s[1], c)
            if not s:
                return ((0, 0), 0)
            s = s[1]
            if letter(fst(s)) or fst(s) == c:
                return ((0, 0), 0)
            out = ((3, v), out)
        else:
            v, s = read_sign(s)
            if not known_sign(v):
                return ((0, 0), 0)
            if v == 40 or v == 91:
                deep = deep + 1
            if v == 41 or v == 93:
                deep = deep - 1
            out = ((4, v), out)
    if deep:
        return ((0, 0), 0)
    if fst(fst(out)) != 5 and fst(fst(out)) != 7:
        out = ((5, 0), out)
        while margins[0]:
            margins = margins[1]
            out = ((7, 0), out)
    return onto(out, 0)


# ------------------------------------------------------------ the pieces as a tree
# Expressions: (const, v), (D, name), (op, (its name, (a, b))), (if, (test, (a, b))), (P, (a, b)), (call, (name, inputs)),
# and (id, a) for what is only true or false. 0 is what we don't know. Each reader gives (tree, the pieces that are left)
def is_name(t, name):
    return 1 if fst(t) == (1, name) else 0


def is_sign(t, c):
    return 1 if fst(t) == (4, c) else 0


# a value, not true or false
def value(e):
    return 0 if fst(e) == 'id' else e


# true or false; of a value, whether it is 0
def truth(e):
    return snd(e) if fst(e) == 'id' else e


def two(o, a, b):
    return ('op', (o, (value(a), value(b)))) if value(a) and value(b) else 0


def not_of(e):
    return ('op', ('eq', (e, ('const', 0)))) if e else 0


def choose(t, a, b):
    return ('if', (t, (a, b))) if t and a and b else 0


def true_or_false(e):
    return ('id', e) if e else 0


def closing(e, t, c):
    return (e, t[1]) if is_sign(t, c) else (0, 0)


def read_list(t):
    out = 0
    if is_sign(t, 41):
        return ((1, 0), t[1])
    while 1:
        e, t = read_whole(t)
        if not value(e):
            return (0, 0)
        out = (e, out)
        if is_sign(t, 41):
            return ((1, onto(out, 0)), t[1])
        if not is_sign(t, 44):
            return (0, 0)
        t = t[1]


# `type(e) is int` and the like. For an int, the tree has the operation wrap, which nothing else uses there
def read_type(t):
    if not is_sign(t, 40):
        return (0, 0)
    e, t = read_whole(t[1])
    e, t = closing(value(e), t, 41)
    if not e or not is_name(t, letters('is')):
        return (0, 0)
    t = t[1]
    isnt = is_name(t, letters('not'))
    if isnt:
        t = t[1]
    pair = ('op', ('pairp', (e, 0)))
    number = ('op', ('wrap', (e, 0)))
    if is_name(t, letters('tuple')):
        e = pair
    elif is_name(t, letters('int')):
        e = number
    elif is_name(t, letters('str')):
        e = ('op', ('eq', (('op', ('add', (pair, number))), ('const', 0))))
    else:
        return (0, 0)
    return (('id', not_of(e) if isnt else e), t[1])


def read_atom(t):
    kind, v = fst(t) if type(t) is tuple else (0, 0)
    t = snd(t)
    if kind == 2:
        return (('const', v), t)
    if kind == 3:
        w = find(words(), v)
        return (('const', w[1]) if w else 0, t)
    if kind == 1:
        if v == letters('type'):
            return read_type(t)
        if v == letters('letters'):
            if is_sign(t, 40) and fst(fst(snd(t))) == 3:
                return closing(('const', snd(fst(snd(t)))), snd(snd(t)), 41)
            return (0, 0)
        if v == letters('True'):
            return (('id', ('const', 1)), t)
        if v == letters('False'):
            return (('id', ('const', 0)), t)
        if has(taken(), v):
            return (0, 0)
        if is_sign(t, 40):
            a, t = read_list(t[1])
            return (('call', (v, a[1])) if a else 0, t)
        return (('D', v), t)
    if kind == 4 and v == 40:
        a, t = read_whole(t)
        if a and is_sign(t, 44):
            b, t = read_whole(t[1])
            return closing(('P', (a, b)) if value(a) and value(b) else 0, t, 41)
        return closing(a, t, 41)
    return (0, 0)


def read_parts(t):
    e, t = read_atom(t)
    while is_sign(t, 91):
        n = fst(snd(t))
        if n == (2, 0) and value(e):
            e = ('op', ('fst', (e, 0)))
        elif n == (2, 1) and value(e):
            e = ('op', ('snd', (e, 0)))
        else:
            return (0, 0)
        e, t = closing(e, snd(snd(t)), 93)
    return (e, t)


def read_minus(t):
    if is_sign(t, 45):
        e, t = read_minus(t[1])
        if fst(e) == 'const' and type(e[1]) is int:
            return (('const', 0 - e[1]), t)
        return (two('sub', ('const', 0), e), t)
    return read_parts(t)


# which operation a sign is, at each level: | ^ & << >> + - * // %
def operation(level, c):
    if level == 0:
        return 'bor' if c == 124 else 0
    if level == 1:
        return 'bxor' if c == 94 else 0
    if level == 2:
        return 'band' if c == 38 else 0
    if level == 3:
        return 'shl' if c == 15420 else 'shr' if c == 15934 else 0
    if level == 4:
        return 'add' if c == 43 else 'sub' if c == 45 else 0
    return 'mul' if c == 42 else 'div' if c == 12079 else 'mod' if c == 37 else 0


def sign_of(t):
    return snd(fst(t)) if fst(fst(t)) == 4 else 0


def read_sum(level, t):
    if level > 5:
        return read_minus(t)
    a, t = read_sum(level + 1, t)
    while operation(level, sign_of(t)):
        o = operation(level, sign_of(t))
        b, t = read_sum(level + 1, t[1])
        a = two(o, a, b)
    return (a, t)


def compared(c, a, b):
    if c == 60:
        return two('lt', a, b)
    if c == 62:
        return two('lt', b, a)
    if c == 15677:
        return two('eq', a, b)
    if c == 8509:
        return not_of(two('eq', a, b))
    if c == 15421:
        return not_of(two('lt', b, a))
    return not_of(two('lt', a, b))


def read_compared(t):
    a, t = read_sum(0, t)
    c = sign_of(t)
    if not has((60, (62, (15677, (8509, (15421, (15933, 0)))))), c):
        return (a, t)
    b, t = read_sum(0, t[1])
    if has((60, (62, (15677, (8509, (15421, (15933, 0)))))), sign_of(t)):
        return (0, 0)
    return (true_or_false(compared(c, a, b)), t)


def read_not(t):
    if is_name(t, letters('not')):
        a, t = read_not(t[1])
        return (true_or_false(not_of(truth(a))), t)
    return read_compared(t)


def read_and(t):
    a, t = read_not(t)
    if is_name(t, letters('and')):
        b, t = read_and(t[1])
        return (true_or_false(choose(truth(a), truth(b), ('const', 0))), t)
    return (a, t)


def read_or(t):
    a, t = read_and(t)
    if is_name(t, letters('or')):
        b, t = read_or(t[1])
        return (true_or_false(choose(truth(a), ('const', 1), truth(b))), t)
    return (a, t)


def read_whole(t):
    a, t = read_or(t)
    if not is_name(t, letters('if')):
        return (a, t)
    c, t = read_or(t[1])
    if not is_name(t, letters('else')):
        return (0, 0)
    b, t = read_whole(t[1])
    return (choose(truth(c), value(a), value(b)), t)


# ------------------------------------------------------------ statements: (1, value) return, (2, (name, value)), (3, (test, (yes, no))),
# (4, (test, body)) while, (5, ((name, name), value)), 6 nothing, 7 break, (8, ((name, the inputs of range), body)) for. 0 is what we don't know
def taken():
    t = (letters('False'), (letters('None'), (letters('True'), (letters('and'), (letters('as'), (letters('assert'), 0))))))
    t = (letters('async'), (letters('await'), (letters('break'), (letters('class'), (letters('continue'), (letters('def'), t))))))
    t = (letters('del'), (letters('elif'), (letters('else'), (letters('except'), (letters('finally'), (letters('for'), t))))))
    t = (letters('from'), (letters('global'), (letters('if'), (letters('import'), (letters('in'), (letters('is'), t))))))
    t = (letters('lambda'), (letters('nonlocal'), (letters('not'), (letters('or'), (letters('pass'), (letters('raise'), t))))))
    t = (letters('return'), (letters('try'), (letters('while'), (letters('with'), (letters('yield'), t)))))
    return (letters('range'), (letters('type'), (letters('int'), (letters('tuple'), (letters('str'), (letters('letters'), t))))))


def free_name(p):
    return 1 if fst(p) == 1 and not has(taken(), snd(p)) else 0


def end_of_line(s, t):
    return (s, t[1]) if s and fst(t) == (5, 0) else (0, 0)


def assigned_to(name, e):
    return (2, (name, value(e))) if value(e) else 0


# after += and the like
def changed(o, name, t):
    e, t = read_whole(t)
    return end_of_line(assigned_to(name, two(o, ('D', name), e)), t)


def read_line(t):
    if is_name(t, letters('return')):
        e, t = read_whole(t[1])
        return end_of_line((1, value(e)) if value(e) else 0, t)
    if is_name(t, letters('pass')):
        return end_of_line((6, 0), t[1])
    if is_name(t, letters('break')):
        return end_of_line((7, 0), t[1])
    if not free_name(fst(t)):
        return (0, 0)
    a = snd(t[0])
    t = t[1]
    c = sign_of(t)
    t = snd(t)
    if c == 61:
        e, t = read_whole(t)
        return end_of_line(assigned_to(a, e), t)
    if c == 11069:
        return changed('add', a, t)
    if c == 11581:
        return changed('sub', a, t)
    if c == 10813:
        return changed('mul', a, t)
    if c == 44 and free_name(fst(t)) and is_sign(snd(t), 61):
        b = snd(t[0])
        e, t = read_whole(t[1][1])
        return end_of_line((5, ((a, b), value(e))) if value(e) else 0, t)
    return (0, 0)


def read_block(t):
    if not is_sign(t, 58):
        return (0, 0)
    t = t[1]
    if fst(t) != (5, 0):
        s, t = read_line(t)
        return ((s, 0) if s else 0, t)
    if fst(snd(t)) != (6, 0):
        return (0, 0)
    t = t[1][1]
    out = 0
    while fst(t) != (7, 0):
        s, t = read_statement(t)
        if not s:
            return (0, 0)
        out = (s, out)
    return (onto(out, 0), t[1])


# after `if` or `elif`
def read_choice(t):
    c, t = read_whole(t)
    yes, t = read_block(t)
    if not c or not yes:
        return (0, 0)
    no = ((6, 0), 0)
    if is_name(t, letters('elif')):
        s, t = read_choice(t[1])
        no = (s, 0) if s else 0
    elif is_name(t, letters('else')):
        no, t = read_block(t[1])
    return ((3, (truth(c), (yes, no))) if no else 0, t)


# after `for`: a name, and range with one to three inputs
def read_for(t):
    if not free_name(fst(t)) or not begins(t[1], ((1, letters('in')), ((1, letters('range')), ((4, 40), 0)))):
        return (0, 0)
    name = snd(t[0])
    a, t = read_list(skip(t, 4))
    body, t = read_block(t)
    n = size(a[1]) if a else 0
    return ((8, ((name, a[1]), body)) if 1 <= n and n <= 3 and body else 0, t)


def read_statement(t):
    if is_name(t, letters('if')):
        return read_choice(t[1])
    if is_name(t, letters('while')):
        c, t = read_whole(t[1])
        body, t = read_block(t)
        return ((4, (truth(c), body)) if c and body else 0, t)
    if is_name(t, letters('for')):
        return read_for(t[1])
    return read_line(t)


def read_inputs(t):
    out = 0
    if is_sign(t, 41):
        return ((1, 0), t[1])
    while free_name(fst(t)):
        if has(out, snd(t[0])):
            return (0, 0)
        out = (snd(t[0]), out)
        t = t[1]
        if is_sign(t, 41):
            return ((1, onto(out, 0)), t[1])
        if not is_sign(t, 44):
            return (0, 0)
        t = t[1]
    return (0, 0)


# (name, (inputs, body))
def read_function(t):
    if not is_name(t, letters('def')) or not free_name(fst(snd(t))) or not is_sign(snd(snd(t)), 40):
        return (0, 0)
    name = snd(t[1][0])
    inputs, t = read_inputs(t[1][1][1])
    body, t = read_block(t)
    return ((name, (inputs[1], body)) if inputs and body else 0, t)


# the functions, the last one first. 0 if there is anything that we don't know
def read_functions(t):
    out = 0
    first = ((1, letters('from')), ((1, letters('letters')), ((1, letters('import')), ((1, letters('letters')), 0))))
    while type(t) is tuple:
        if out == 0 and begins(t, first):
            f, t = end_of_line(1, skip(t, 4))
            if not f:
                return 0
        else:
            f, t = read_function(t)
            if not f or find(out, fst(f)):
                return 0
            out = (f, out)
    return out


# ------------------------------------------------------------ the tree as a program, in the form that the supercompiler gives:
# (rec, (functions, (inputs, (steps, result)))).
# The state is (next number, (steps, last one first, (functions made, whether all is well)))
def add_step(r, state):
    k, more = state
    return (('D', k), (k + 1, (((k, r), more[0]), more[1])))


def add_op(o, s, state):
    return add_step(('op', (o, s)), state)


def wrong(state):
    return (('S', 0), (state[0], (state[1][0], (state[1][1][0], 0))))


def add_steps(new, state):
    return (state[0], (join(new, state[1][0]), state[1][1]))


def begin(state):
    return (state[0], (0, state[1][1]))


def back_to(old, state):
    return (state[0], (old[1][0], state[1][1]))


# are these a few operations that surely end? Then a choice can work out both sides
def is_small(steps, most):
    while type(steps) is tuple:
        r = steps[0][1]
        if most == 0 or r[0] != 'op' or r[1][0] == 'run':
            return 0
        most = most - 1
        steps = steps[1]
    return 1


# test, (steps, result) of both sides
def add_choice(t, yes, no, state):
    if t[0] == 'S':
        side = no if t[1] == 0 else yes
        return (side[1], add_steps(side[0], state))
    if is_small(yes[0], 3) and is_small(no[0], 3):
        state = add_steps(no[0], add_steps(yes[0], state))
        return add_op('ite', ('P', (t, ('P', (yes[1], no[1])))), state)
    return add_step(('if', (t, (yes, (no, 0)))), state)


# env is ((name, what is known of it), ...), fs the functions
def expression(e, env, fs, state):
    t = fst(e)
    a = snd(e)
    if t == 'const':
        return (('S', a), state)
    if t == 'D':
        found = find(env, a)
        return (found[1], state) if found else wrong(state)
    if t == 'P':
        x, state = expression(a[0], env, fs, state)
        y, state = expression(a[1], env, fs, state)
        return (('P', (x, y)), state)
    if t == 'if':
        x, state = expression(a[0], env, fs, state)
        y, inner = expression(a[1][0], env, fs, begin(state))
        z, last = expression(a[1][1], env, fs, begin(inner))
        return add_choice(x, (inner[1][0], y), (last[1][0], z), back_to(state, last))
    if t == 'call':
        return call_of(a[0], a[1], env, fs, state)
    if t == 'op':
        x, state = expression(a[1][0], env, fs, state)
        if a[0] == 'fst' or a[0] == 'snd':
            if x[0] == 'P':
                return (x[1][0] if a[0] == 'fst' else x[1][1], state)
            return add_op(a[0], x, state)
        if a[0] == 'pairp':
            return add_op('pairp', x, state)
        if a[0] == 'wrap':
            y, state = add_op('add', ('P', (x, ('S', 0))), state)
            return add_op('eq', ('P', (x, y)), state)
        y, state = expression(a[1][1], env, fs, state)
        return add_op(a[0], ('P', (x, y)), state)
    return wrong(state)


# several inputs are pairs in pairs: (a, (b, c))
def together(list):
    if list == 0:
        return ('S', 0)
    return ('P', (list[0], together(list[1]))) if list[1] else list[0]


def call_of(name, inputs, env, fs, state):
    f = find(fs, name)
    if not f or size(f[1][0]) != size(inputs) or find(env, name):
        return wrong(state)
    out = 0
    while type(inputs) is tuple:
        x, state = expression(inputs[0], env, fs, state)
        out = (x, out)
        inputs = inputs[1]
    return add_step(('call', (name, together(onto(out, 0)))), state)


def set_name(env, name, s):
    if type(env) is not tuple:
        return ((name, s), 0)
    if env[0][0] == name:
        return ((name, s), env[1])
    return (env[0], set_name(env[1], name, s))


# is there no return, no loop and no break here?
def is_plain(body):
    while type(body) is tuple:
        k, a = body[0]
        if k == 1 or k == 4 or k == 7 or k == 8:
            return 0
        if k == 3:
            if not is_plain(a[1][0]) or not is_plain(a[1][1]):
                return 0
        body = body[1]
    return 1


# the names that these statements set, in any case, or `surely` whatever happens
def names_set(body, surely, out):
    while type(body) is tuple:
        k, a = body[0]
        if k == 2:
            out = add_name(a[0], out)
        elif k == 5:
            out = add_name(a[0][1], add_name(a[0][0], out))
        elif k == 3 and surely:
            out = both(names_set(a[1][0], 1, 0), names_set(a[1][1], 1, 0), out)
        elif k == 3:
            out = names_set(a[1][1], 0, names_set(a[1][0], 0, out))
        elif k == 4 and not surely:
            out = names_set(a[1], 0, out)
        elif k == 8 and not surely:
            out = names_set(a[1], 0, add_name(a[0][0], out))
        body = body[1]
    return out


def add_name(name, out):
    return out if has(out, name) else (name, out)


def both(a, b, out):
    while type(a) is tuple:
        if has(b, a[0]):
            out = add_name(a[0], out)
        a = a[1]
    return out


# the names that have a value after a choice
def kept_names(yes, no, env):
    all = names_set(no, 0, names_set(yes, 0, 0))
    a = names_set(yes, 1, 0)
    b = names_set(no, 1, 0)
    out = 0
    while type(all) is tuple:
        n = all[0]
        if find(env, n) or has(a, n) and has(b, n):
            out = (n, out)
        all = all[1]
    return out


def values_of(names, env):
    out = 0
    while type(names) is tuple:
        out = (snd(find(env, names[0])), out)
        names = names[1]
    return together(onto(out, 0))


def names_of(env):
    out = 0
    while type(env) is tuple:
        out = (env[0][0], out)
        env = env[1]
    return onto(out, 0)


# new variables for these names: (env, state)
def new_names(names, state):
    env = 0
    while type(names) is tuple:
        env = ((names[0], ('D', state[0])), env)
        state = (state[0] + 1, state[1])
        names = names[1]
    return (onto(env, 0), state)


# the names out of the pairs that values_of made
def take_out(names, s, env, state):
    while type(names) is tuple:
        if type(names[1]) is tuple:
            x, state = add_op('fst', s, state)
            s, state = add_op('snd', s, state)
        else:
            x = s
        env = set_name(env, names[0], x)
        names = names[1]
    return (env, state)


def add_function(key, env, b, state):
    f = (key, (values_of(names_of(env), env), b))
    return (state[0], (state[1][0], ((f, state[1][1][0]), state[1][1][1])))


# Statements, and then what comes after them: (1, (statements, after)), (2, (key, (names, out))) call that function: go round again,
# (3, names) give their values, or 0, where Python would go on without a return. `out` is for a break: see leave_loop.
# w is (the functions, the name of this one)
def statements(body, env, after, w, state):
    while type(body) is not tuple and fst(after) == 1:
        body, after = after[1]
    if type(body) is not tuple:
        if fst(after) == 2:
            return add_step(('call', (after[1][0], values_of(after[1][1][0], env))), state)
        return (values_of(after[1], env), state) if fst(after) == 3 else wrong(state)
    k, a = body[0]
    body = body[1]
    if k == 1:
        return expression(a, env, w[0], state)
    if k == 2:
        x, state = expression(a[1], env, w[0], state)
        return statements(body, set_name(env, a[0], x), after, w, state)
    if k == 5:
        x, state = expression(a[1], env, w[0], state)
        y, state = expression(('op', ('fst', (('D', 0), 0))), ((0, x), 0), 0, state)
        z, state = expression(('op', ('snd', (('D', 0), 0))), ((0, x), 0), 0, state)
        return statements(body, set_name(set_name(env, a[0][0], y), a[0][1], z), after, w, state)
    if k == 3:
        return if_statement(a[0], a[1][0], a[1][1], body, env, after, w, state)
    if k == 4:
        return while_statement(a[0], a[1], (0, (body, after)), env, w, state)
    if k == 7:
        while fst(after) == 1:
            after = after[1][1]
        return leave_loop(after[1][1][1], env, w, state) if fst(after) == 2 else wrong(state)
    if k == 8:
        return for_statement(a[0][0], a[0][1], a[1], (body, after), env, w, state)
    return statements(body, env, after, w, state)


def if_statement(test, yes, no, body, env, after, w, state):
    t, state = expression(test, env, w[0], state)
    names = kept_names(yes, no, env)
    plain = 1 if is_plain(yes) and is_plain(no) else 0
    then = (3, names) if plain else (1, (body, after))
    a, inner = statements(yes, env, then, w, begin(state))
    b, last = statements(no, env, then, w, begin(inner))
    x, state = add_choice(t, (inner[1][0], a), (last[1][0], b), back_to(state, last))
    if not plain:
        return (x, state)
    env, state = take_out(names, x, env, state)
    return statements(body, env, after, w, state)


# Names that a `for` makes for itself are (0, (which loop, which one)). No name in a file starts with the letter 0
def forget_loop(env, loop):
    out = 0
    while type(env) is tuple:
        n = env[0][0]
        if not (loop and fst(n) == 0 and fst(snd(n)) == loop):
            out = (env[0], out)
        env = env[1]
    return onto(out, 0)


# out is (the `for` that ends here or 0, (statements, what comes after them))
def leave_loop(out, env, w, state):
    if out == 0:
        return wrong(state)
    return statements(out[1][0], forget_loop(env, out[0]), out[1][1], w, state)


# how many times this can break out of the loop that it is in
def breaks(body):
    n = 0
    while type(body) is tuple:
        k, a = body[0]
        if k == 7:
            n = n + 1
        if k == 3:
            n = n + breaks(a[1][0]) + breaks(a[1][1])
        body = body[1]
    return n


# is there at most one return or break to do?
def is_short(body, after):
    while type(body) is not tuple and fst(after) == 1:
        body, after = after[1]
    return 1 if type(body) is not tuple or body[0][0] == 1 or body[0][0] == 7 else 0


# What comes after a loop with several ways out, as a function of the names that have a value before the loop
def rest_of(out, env, w, state):
    env = forget_loop(env, out[0])
    names = names_of(env)
    key = (w[1], state[0])
    inner, first = new_names(names, (state[0] + 1, (0, state[1][1])))
    x, last = statements(out[1][0], inner, out[1][1], w, first)
    last = add_function(key, inner, (last[1][0], x), last)
    return ((out[0], (0, (2, (key, (names, 0))))), back_to(state, last))


# a loop is a function of all variables, that gives the answer of the function it is in
def while_statement(test, inside, out, env, w, state):
    n = breaks(inside)
    if n and fst(test) != 'const' and not is_short(out[1][0], out[1][1]):
        out, state = rest_of(out, env, w, state)
    names = names_of(env)
    key = (w[1], state[0])
    inner, first = new_names(names, (state[0] + 1, (0, state[1][1])))
    t, first = expression(test, inner, w[0], first)
    a, second = statements(inside, inner, (2, (key, (names, out))), w, begin(first))
    always = 1 if t[0] == 'S' and t[1] else 0
    b, last = (('S', 0), begin(second)) if always else leave_loop(out, inner, w, begin(second))
    x, last = add_choice(t, (second[1][0], a), (last[1][0], b), back_to(first, last))
    last = add_function(key, inner, (last[1][0], x), last)
    return add_step(('call', (key, values_of(names, env))), back_to(state, last))


# a known number as it is, anything else in a name of its own
def hold(name, s, env):
    if s[0] == 'S':
        return (('const', s[1]), env)
    return (('D', name), set_name(env, name, s))


# is there a next number? by may be above or below 0
def goes_on(count, stop, by):
    up = ('op', ('lt', (count, stop)))
    down = ('op', ('lt', (stop, count)))
    if by[0] == 'const' and type(by[1]) is int:
        return up if by[1] > 0 else down if by[1] < 0 else ('const', 0)
    zero = ('const', 0)
    return ('if', (('op', ('lt', (zero, by))), (up, ('if', (('op', ('lt', (by, zero))), (down, zero))))))


# `for name in range(...)` is a while that counts: the next number is ready before the body starts, so the body may change `name`
def for_statement(name, inputs, inside, rest, env, w, state):
    loop = state[0]
    state = (loop + 1, state[1])
    if inputs[1] == 0:
        inputs = (('const', 0), inputs)
    x, state = expression(inputs[0], env, w[0], state)
    y, state = expression(inputs[1][0], env, w[0], state)
    z, state = expression(inputs[1][1][0], env, w[0], state) if inputs[1][1] else (('S', 1), state)
    count = ('D', (0, (loop, 0)))
    env = set_name(env, count[1], x)
    stop, env = hold((0, (loop, 1)), y, env)
    by, env = hold((0, (loop, 2)), z, env)
    inside = ((2, (name, count)), ((2, (count[1], ('op', ('add', (count, by))))), inside))
    return while_statement(goes_on(count, stop, by), inside, (loop, rest), env, w, state)


# no variable has the name of a function
def names_apart(names, fs):
    while type(names) is tuple:
        if find(fs, names[0]):
            return 0
        names = names[1]
    return 1


def function(f, fs, state):
    name, g = f
    inputs, body = g
    if not names_apart(names_set(body, 0, inputs), fs):
        return snd(wrong(state))
    env, state = new_names(inputs, begin(state))
    x, state = statements(body, env, 0, (fs, name), state)
    return add_function(name, env, (state[1][0], x), state)


# The functions as Chyp programs, or 0
def functions_of(fs):
    state = (1, (0, (0, 1)))
    todo = fs
    while type(todo) is tuple:
        state = function(todo[0], fs, state)
        todo = todo[1]
    return state[1][1][0] if state[1][1][1] else 0


# a Python program -> a Chyp program with the same answers. The last function is the one that runs
def to_chyp(y):
    fs = read_functions(pieces(y))
    made = functions_of(fs)
    if not made or fst(snd(fst(fs))) == 0:
        return 0
    return ('rec', (made, (('D', 0), ((((1, ('call', (fst(fst(fs)), ('D', 0)))), 0), ('D', 1))))))
