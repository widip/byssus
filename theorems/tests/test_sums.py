"""algebra/folds, algebra/sums, algebra/additive, matrices/products and matrices/three: every rule and every theorem, on random functions whose values are 2x2 matrices
(so mul doesn't commute), and the product of matrices against the formula of the textbooks.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_sums.py"""
import itertools
import os
import random

import pytest

import chyp.parser as CP

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = 'algebra.folds', 'algebra.sums', 'algebra.additive', 'matrices.products', 'matrices.three'
R3 = range(3)

# A value is a function of a row of indexes: F(i, j, k, ...). One that doesn't depend on an index is an entry, a row, a matrix ... all at once.
# Python functions are values, numbers are indexes and lengths, and an additive map is ('map', a function from values to values).
PLACES = [(*s, *s) for s in itertools.product(R3, R3, R3)] + [(5, 4, 3, 5, 1, 4), (3, 5, 4, 2, 4, 5)]
mm = lambda a, b: (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3], a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3])
ad = lambda *a: tuple(map(sum, zip((0, 0, 0, 0), *a)))
total = lambda f, n: lambda *s: ad(*(f(i, *s) for i in range(n)))
at = lambda f, i: lambda *s: f(i, *s)
mul = lambda f, g: lambda *s: mm(f(*s), g(*s))
spread = lambda f: lambda i, j, *s: f(i, *s)
blend = lambda n, u, b: total(mul(spread(u), b), n)
additive = lambda f: ('map', f)


def equal(x, y):
    if callable(x) and callable(y): return all(x(*s) == y(*s) for s in PLACES)
    if isinstance(x, Program):
        f = x.some(); return all(equal(x.step(f, i), y.step(f, i)) for i in range(4))
    if isinstance(x, tuple):
        f = value(); return equal(x[1](f), y[1](f))
    return x == y


def apart(f, g):
    """these two repeat after 3 in every index, and use 3 indexes"""
    return next((i for i in R3 if any(f(i, *s, 0, 0, 0) != g(i, *s, 0, 0, 0) for s in itertools.product(R3, R3))), 0)


# An operation is a value whose entries are names, so it can be another one at every place. A map between operations has entries (from, to, a function).
low, high = lambda a, b: tuple(map(min, a, b)), lambda a, b: tuple(map(max, a, b))
ONE, NIL = (1, 0, 0, 1), (0, 0, 0, 0)
OPERATIONS = {'add': ad, 'mul': mm, 'low': low, 'high': high, 'first': lambda a, b: a}
UNITS = {'add': NIL, 'mul': ONE}
only = lambda names: lambda k: (lambda *s: k(*s) if k(*s) in names else names[0],)
using = lambda k, f, g: lambda *s: OPERATIONS[k(*s)](f(*s), g(*s))


def fold(k, start, f, n):
    for i in range(n): start = using(k, start, at(f, i))
    return start


class Program:
    """what it makes of x in round i, and an x to try it on"""
    def __init__(self, step, some=lambda: value()): self.step, self.some = step, some


def loop(g, x, n):
    for i in range(n): x = g.step(x, i)
    return x


def goes(g, h, i): return equal(at(h, i + 1), g.step(at(h, i), i))


def follows(k, h, f, i): return equal(at(h, i + 1), using(k, at(h, i), at(f, i)))


BOXES = {
    'adding': lambda: (lambda *s: 'add',), 'with': lambda k, f, g: (using(k, f, g),), 'fold': lambda *x: (fold(*x),), 'folds': lambda k, a, f: (lambda n, *s: fold(k, a, f, n)(*s),),
    'follows': lambda *x: (follows(*x),), 'stray': lambda k, h, f: (next((i for i in range(8) if not follows(k, h, f, i)), 0),), 'plus': lambda m, n: (m + n,),
    'folding': lambda k, f: (Program(lambda x, i: using(k, x, at(f, i))),), 'does': lambda g, x, i: (g.step(x, i),), 'loop': lambda g, x, n: (loop(g, x, n),),
    'loops': lambda g, x: (lambda n, *s: loop(g, x, n)(*s),), 'goes': lambda g, h, i: (goes(g, h, i),), 'breaks': lambda g, h: (next((i for i in range(8) if not goes(g, h, i)), 0),),
    'past': lambda f, n: (lambda i, *s: f(i + n, *s),), 'back': lambda f, n: (lambda i, *s: f(n - 1 - i, *s),),
    'backs': lambda k, a, f: (lambda n, *s: fold(k, a, lambda i, *r: f(n - 1 - i, *r), n)(*s),),
    'turning': only(('add', 'low', 'high')), 'settled': only(('low', 'high', 'first')), 'full': only(('add', 'mul')), 'unit': lambda k: (lambda *s: UNITS.get(k(*s), NIL),),
    'send': lambda c, f: ((lambda i, *s: c[1][1](at(f, i))(*s)) if isinstance(c, tuple) and c[0] == 'each' else c[1](f) if isinstance(c, tuple) else lambda *s: c(*s)[2](f(*s)),), 'source': lambda c: (lambda *s: c(*s)[0],), 'target': lambda c: (lambda *s: c(*s)[1],),
    'copy': lambda x: (x, x), 'del': lambda x: (), 'zero': lambda: (lambda *s: (0, 0, 0, 0),), 'add': lambda f, g: (lambda *s: ad(f(*s), g(*s)),),
    'neg': lambda f: (lambda *s: tuple(-x for x in f(*s)),), 'mul': lambda f, g: (mul(f, g),), 'at': lambda f, i: (at(f, i),),
    'flat': lambda f: (('each', f) if isinstance(f, tuple) else lambda i, *s: f(*s),), 'later': lambda f: (lambda i, *s: f(i + 1, *s),), 'next': lambda n: (n + 1,), 'none': lambda: (0,),
    'total': lambda f, n: (total(f, n),), 'totals': lambda f: (lambda n, *s: total(f, n)(*s),), 'same': lambda x, y: (equal(x, y),), 'yes': lambda: (True,),
    'pick': lambda b, x, y: (x if b else y,), 'choice': lambda b, x, y: (x if b else y,), 'alike': lambda x, y: (equal(x, y),), 'holds': lambda: (True,), 'when': lambda a, b, x, y: (x if equal(a, b) else y,),
    'some_sequences': lambda: ('sequences',), 'entry.at': lambda v, f, i: (at(f, i),), 'entry.all': lambda v, f: BOXES['flat'](f), 'entry.apart': lambda v, f, g: (apart(f, g),),
     'apart': lambda f, g: (apart(f, g),), 'on': lambda m, f: (m[1](f),), 'endo': lambda k, m: (m,), 'inverse': lambda k, f: BOXES['neg'](f),
    'some_numbers': lambda: ('numbers',), 'numbers': lambda: ('numbers',), 'ring': lambda r: (r,), 'sum.of': lambda r: BOXES['adding'](), 'product.of': lambda r: ((lambda *s: 'mul'),), 'multiplying': lambda: ((lambda *s: 'mul'),),
    'by.left': lambda r, a: BOXES['times'](a), 'by.right': lambda r, a: BOXES['timed'](a),
    'each': lambda m, f: (lambda i, *s: m[1](at(f, i))(*s),), 'times': lambda a: (additive(lambda f: mul(a, f)),),
    'timed': lambda a: (additive(lambda f: mul(f, a)),), 'place': lambda i: (additive(lambda f: at(f, i)),), 'sum_to': lambda n: (additive(lambda f: total(f, n)),),
    'spread': lambda f: (spread(f),), 'blend': lambda n, u, b: (blend(n, u, b),),
    'product': lambda n, a, b: (lambda i, *s: blend(n, at(a, i), b)(*s),), 'blend_by': lambda n, c: (additive(lambda u: blend(n, u, c)),)}
INDEX = {('at', 1), ('next', 0), ('total', 1), ('place', 0), ('sum_to', 0), ('blend', 0), ('product', 0), ('blend_by', 0), ('fold', 3), ('follows', 3), ('plus', 0), ('plus', 1), ('past', 1), ('back', 1), ('loop', 2), ('does', 2), ('goes', 2)}
# lengths is an operation on numbers, and has a box of its own for them
LENGTHS = 'lengths'
BOXES |= {'lengths': lambda: (LENGTHS,), 'with': lambda k, f, g, old=BOXES['with']: (f + g,) if k == LENGTHS else old(k, f, g),
          'full': lambda k, old=BOXES['full']: (k,) if k == LENGTHS else old(k), 'unit': lambda k, old=BOXES['unit']: (0,) if k == LENGTHS else old(k)}
OPERATION = {(b, 0) for b in ('with', 'fold', 'folds', 'follows', 'stray', 'backs', 'turning', 'settled', 'full', 'unit')}
PROGRAM = {('loop', 0), ('loops', 0), ('does', 0), ('goes', 0), ('breaks', 0)}
MAP = {('on', 0), ('each', 0), ('endo', 1)}


def value():
    t = [[random.randrange(-4, 5) for _ in range(4)] for _ in range(27)]
    return lambda i, j, k, *s: tuple(t[i % 3 * 9 + j % 3 * 3 + k % 3])


def a_map():
    a, b, c, d = value(), value(), random.randrange(4), random.randrange(4)
    return random.choice((additive(lambda f: mul(a, f)), additive(lambda f: mul(mul(a, f), b)), additive(lambda f: at(f, c)), additive(lambda f: total(f, d)),
                          additive(lambda f: blend(d, f, b))))


def an_operation():
    t = random.choices(list(OPERATIONS), k=27)
    return random.choice((lambda *s: t[0], lambda i, j, k, *s: t[i % 3 * 9 + j % 3 * 3 + k % 3]))


def a_program():
    k, f = an_operation(), value()
    return Program(lambda x, i: using(k, x, at(f, i)))


def between():
    """a map from one operation to another"""
    m = tuple(random.randrange(-3, 4) for _ in range(4))
    t = [random.choice((('add', 'add', lambda a: mm(m, a)), ('low', 'high', lambda a: tuple(-x for x in a)), ('high', 'high', lambda a: a), ('first', 'first', lambda a: ad(m, a)),
                        ('mul', 'mul', lambda a: a))) for _ in range(27)]
    return random.choice((lambda *s: t[0], lambda i, j, k, *s: t[i % 3 * 9 + j % 3 * 3 + k % 3]))


def sort(graphs, k):
    """what the k-th input is: an index, a map or a value"""
    for g in graphs:
        todo = [g.inputs()[k]]
        while todo:
            v = todo.pop()
            for e in g.edges():
                d = g.edge_data(e)
                for i, w in enumerate(d.s):
                    if w == v and d.value == 'copy': todo += d.t
                    elif w == v and (d.value, i) in INDEX: return 'index'
                    elif w == v and i and d.value == 'with' and any(d.s[0] in x.t and x.value == 'lengths' for x in map(g.edge_data, g.edges())): return 'index'
                    elif w == v and (d.value, i) in MAP: return 'map'
                    elif w == v and (d.value, i) in OPERATION | {('folding', 0)}: return 'operation'
                    elif w == v and (d.value, i) in PROGRAM: return 'program'
                    elif w == v and d.value in ('send', 'source', 'target') and i == 0: return 'between'
    return 'value'


def run(g, args, boxes=BOXES):
    val, todo = dict(zip(g.inputs(), args)), list(g.edges())
    while todo:
        later = []
        for e in todo:
            d = g.edge_data(e)
            if all(v in val for v in d.s): val.update(zip(d.t, boxes[d.value](*(val[v] for v in d.s))))
            else: later.append(e)
        assert len(later) < len(todo)
        todo = later
    return [val[v] for v in g.outputs()]


def rules(name):
    """without those of core/, which tests/test_core.py tries"""
    st, core = (CP.parse(''.join(f'import {y}\n' for y in x), os.path.join(ROOT, 'x.chyp')) for x in ([name], ['core.rings.given', 'core.functions.given', 'core.recursion.given']))
    assert all(e[2].endswith('already defined.') for e in st.errors)
    return {n: r for n, r in st.rules.items() if n not in core.rules}


def holds(rule, times=60, boxes=BOXES):
    a, b = rule.lhs, rule.rhs
    sorts = [sort((a, b), k) for k in range(len(a.inputs()))]
    for _ in range(times):
        args = [{'index': lambda: random.randrange(4), 'map': a_map, 'value': value, 'operation': an_operation, 'program': a_program, 'between': between}[s]() for s in sorts]
        if random.random() < .3: args = [args[0] if s == sorts[0] else x for s, x in zip(sorts, args)]          # two that are the same
        elif sorts == ['value', 'value']: args[1] = lambda i, *s, f=args[0], g=args[1]: (g if i % 3 == 2 else f)(i, *s)          # or only in part
        if not all(equal(x, y) for x, y in zip(run(a, args, boxes), run(b, args, boxes), strict=True)): return False
    return True


@pytest.mark.parametrize('theory', THEORIES)
def test_all_that_is_assumed_and_said(theory):
    random.seed(theory)
    all_rules = {**rules(theory + '.given'), **rules(theory + '.says')}
    assert len(all_rules) > 40
    for name, rule in all_rules.items():
        assert holds(rule), name


def test_a_false_rule_is_seen():
    random.seed(1)
    sums, products = rules('algebra.sums.says'), rules('matrices.products.says')
    assert not holds(sums['mul_add'], boxes={**BOXES, 'mul': lambda f, g: BOXES['add'](mul(f, g), f)})
    assert not holds(sums['total_next'], boxes={**BOXES, 'total': lambda f, n: (total(f, n + 1),)})
    assert not holds(sums['places_make'], boxes={**BOXES, 'apart': lambda f, g: (0,)})
    assert not holds(products['blend_add'], boxes={**BOXES, 'blend': lambda n, u, b: BOXES['add'](blend(n, u, b), b)})


def test_not_every_map_and_operation_goes_place_by_place():
    """"take the value at I" is a map, and "one sequence after another" is an operation. at_send and at_with were once stated for these too, and then all values are equal"""
    random.seed(3)
    f, g, seen = value(), value(), set()
    for i, j in itertools.product(R3, R3):
        place = BOXES['place'](i)[0]
        if not equal(at(place[1](f), j), place[1](at(f, j))): seen.add('map')          # at(send(C, F), J) = send(C, at(F, J))
        after = lambda f, g: lambda n, *s: f(g(n, *s)[0] % 3, *s)
        if not equal(at(after(f, g), j), after(at(f, j), at(g, j))): seen.add('operation')          # at(with(K, F, G), J) = with(K, at(F, J), at(G, J))
    assert seen == {'map', 'operation'}


def test_the_product_of_the_textbooks():
    random.seed(2)
    for n, i, j in itertools.product(range(5), R3, R3):
        a, b = value(), value()
        entry = at(at(BOXES['product'](n, a, b)[0], i), j)
        assert entry(0, 0, 0) == ad(*(mm(a(i, k, 0), b(k, j, 0)) for k in range(n)))
