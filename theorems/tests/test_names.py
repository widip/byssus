"""categories/names on real values: terms with any number of names, and arrows as functions in Python.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_names.py

An arrow is a function from values to values. A value is a number, a pair, or a function. An environment is a nest of pairs, and the name 0 is its last one."""
import os
import random
import sys

import pytest

sys.path[:0] = [os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools')]
from theories import CASES                                                                          # noqa: E402

ON = ['polynomials/shapes', 'polynomials/data', 'polynomials/operations', 'polynomials/numbers', 'categories/arrows', 'categories/variable', 'categories/names']
DEFINED = {b: r for t in ON for b in CASES[t].boxes if b in CASES[t].equations for l, r in [CASES[t].equations[b]]}
SAID = CASES['categories/names'].equations
YES, NO = ('holds',), ('fails',)


def lifted(shape, f, u):
    if shape[0] == 'gap': return f(u)
    if shape[0] == 'one.of': return u[0], lifted(shape[1 if u[0] == 'left' else 2], f, u[1])
    if shape[0] == 'both.of': return 'couple', lifted(shape[1], f, u[1]), lifted(shape[2], f, u[2])
    return u


def rec(shape, a):
    return lambda x: a(('couple', lifted(shape, rec(shape, a), x[1]), x))


BOXES = {
    'value': lambda f, x: f(x), 'as.is': lambda: lambda x: x, 'composed': lambda f, g: lambda x: g(f(x)), 'pairing': lambda f, g: lambda x: ('couple', f(x), g(x)), 'gives': lambda z: lambda x: z,
    'cases': lambda a, b: lambda x: (a if x[1][0] == 'left' else b)(('couple', x[1][1], x[2])), 'couple': lambda x, y: ('couple', x, y), 'ones': lambda: lambda x: x[1], 'others': lambda: lambda x: x[2],
    'in.left': lambda x: ('left', x), 'in.right': lambda x: ('right', x), 'to.left': lambda: lambda x: ('left', x), 'to.right': lambda: lambda x: ('right', x), 'absent': lambda: ('absent',),
    'making': lambda s: lambda u: ('node', u), 'node': lambda s, u: ('node', u), 'rec': rec, 'kept.still': lambda: ('kept.still',), 'gap': lambda: ('gap',), 'dot': lambda: ('absent',), 'one.of': lambda s, t: ('one.of', s, t), 'both.of': lambda s, t: ('both.of', s, t),
    'joined': lambda k: lambda x: k(x[1], x[2]), 'composing': lambda: lambda f, g: lambda x: g(f(x)), 'then': lambda f, g: lambda x: g(f(x)), 'stay': lambda: lambda x: x,
    'pair': lambda f, g: lambda x: ('pair', f(x), g(x)), 'pairs': lambda: lambda x: BOXES['pair'](x[1], x[2]), 'first': lambda: lambda x: x[1], 'second': lambda: lambda x: x[2],
    'curry': lambda f: lambda x: lambda y: f(('pair', x, y)), 'apply': lambda: lambda x: x[1](x[2]), 'choice': lambda c, x, y: x if c == YES else y,
}


def same(x, y, r, deep=3):
    """functions are the same if they agree on a few environments"""
    if callable(x) and callable(y): return deep == 0 or all(same(x(e), y(e), r, deep - 1) for e in [room(r) for _ in range(4)])
    if isinstance(x, tuple) and isinstance(y, tuple): return len(x) == len(y) and all(same(a, b, r, deep) for a, b in zip(x, y))
    return x == y


def run(t, env, boxes):
    if t[0] == 'v': return env[t[1]]
    x = [run(y, env, boxes) for y in t[1:]]
    return boxes[t[0]](*x) if t[0] in boxes else run(DEFINED[t[0]], dict(enumerate(x)), boxes)


def room(r):
    x = r.randrange(50)
    for _ in range(6): x = 'pair', x, r.randrange(50)
    return x


def weight(x): return 7 if callable(x) else x if isinstance(x, int) else sum((i + 1) * weight(y) for i, y in enumerate(x[1:]))


def number(n): return ('node', ('left', ('absent',))) if n == 0 else ('node', ('right', number(n - 1)))
def count(n): return 0 if n[1][0] == 'left' else 1 + count(n[1][1])


def arrow(r):
    k, m = r.randrange(1, 9), r.randrange(9)
    return lambda x: k * weight(x) + m


def longer(r):
    a = arrow(r)
    return lambda x: ('pair', x, a(x))


def term(r, deep=4):
    way = r.randrange(3) if deep else 0
    make = lambda u: ('node', u)
    if way == 0: return make(('left', number(r.randrange(4))))
    if way == 1: return make(('right', ('left', ('couple', arrow(r), term(r, deep - 1)))))
    return make(('right', ('right', ('couple', term(r, deep - 1), term(r, deep - 1)))))


def arrows(r):
    a = [arrow(r) for _ in range(9)]
    return lambda n: a[count(n)]


def terms(r):
    a = [term(r, 2) for _ in range(9)]
    return lambda n: a[count(n)]


def waiting(r):
    a = arrow(r)
    return lambda x: lambda y: a(('pair', x, y))


# what each letter stands for, in the order in which they come
LAWS = {
    'value_pairs': [arrow, arrow], 'meaning_name': [arrows, lambda r: number(r.randrange(5))], 'meaning_doing': [arrows, arrow, term], 'meaning_two': [arrows, term, term],
    'fill_name': [terms, lambda r: number(r.randrange(5))], 'fill_doing': [terms, arrow, term], 'fill_two': [terms, term, term], 'looks_none': [], 'looks_next': [lambda r: number(r.randrange(3))],
    'env_meaning': [longer, arrows, term], 'no_names': [longer, term], 'look_last': [longer, arrow], 'look_before': [longer, arrow, lambda r: number(r.randrange(3))], 'last_name': [longer, term, arrow],
    'fill_meaning': [arrows, terms, term], 'fill_fill': [terms, terms, term], 'fun_beta': [arrow, arrow], 'fun_eta': [waiting], 'same_after': None, 'same_before': None, 'only_parts': None, 'only_at': None}


def fails(name, boxes=BOXES, times=60, sides=None):
    r = random.Random(name)
    left, right = sides or SAID[name]
    for _ in range(times):
        env = {i: make(r) for i, make in enumerate(LAWS[name])}
        if not same(run(left, env, boxes), run(right, env, boxes), r): return True
    return False


@pytest.mark.parametrize('name', [n for n in LAWS if LAWS[n] is not None])
def test_on_real_values(name):
    assert not fails(name)


def test_the_only_law_is_what_pairs_does():
    text = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'categories', 'names', 'given.chyp')).read()
    assert [line.split()[1] for line in text.split('\n') if line.startswith('rule ') and not line.startswith(('rule dup.', 'rule drop.'))] == ['value_pairs']


@pytest.mark.parametrize('name, box, wrong', [
    ('last_name', 'apply', lambda: lambda x: x[2]), ('fill_meaning', 'to.left', lambda: lambda x: ('left', number(0))), ('meaning_two', 'pairs', lambda: lambda x: BOXES['pair'](x[1], x[1])),
    ('look_last', 'second', lambda: lambda x: x[1]), ('fun_beta', 'apply', lambda: lambda x: x[2]), ('fill_fill', 'putting.in', lambda s: BOXES['cases'](lambda x: term(random.Random(3)), lambda x: number(1)))])
def test_wrong_boxes_are_found(name, box, wrong):
    try: assert fails(name, {**BOXES, box: wrong})
    except (TypeError, IndexError): pass                                                          # the wrong box gives something that is no arrow


def test_order_of_names():
    """the names of two environments may not be mixed up: a claim that is false on purpose"""
    e, a, n = ('v', 0), ('v', 1), ('v', 2)
    look = lambda x, m: ('value', ('composed', ('looks',), ('behind', x)), m)
    assert fails('look_before', sides=(look(('pair', e, a), ('next', n)), look(('pair', e, a), n)))
