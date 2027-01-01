"""core/finite_sets, core/module_sums and core/double_sums: what they assume and what they say, on real sets and sums, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_finite_sets.py

The members are the numbers 0 to 5, so every set there is can be tried. The operations are sums, products and the greater one, and two that are no commutative operation with a unit."""
import functools
import itertools
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'tests'), os.path.join(ROOT, 'tools')]
from test_modules import WORLDS, boxes as module    # noqa: E402
from test_reals import value                        # noqa: E402
from theories import CASES                          # noqa: E402

U = range(6)
SETS = [frozenset(s) for n in range(7) for s in itertools.combinations(U, n)]
TURNS = list(itertools.permutations(range(3)))
OPS = {'sum': (lambda x, y: (x + y) % 6, 0), 'product': (lambda x, y: x * y % 6, 1), 'most': (max, 0), 'first': (lambda x, y: x, None),
       'turns': (lambda x, y: TURNS.index(tuple(TURNS[x][i] for i in TURNS[y])), 0)}
STRANGE = [*U, 'T', 'F']


def boxes():
    put = lambda k, x, y: OPS[k][0](x, y)
    @functools.cache
    def clash(k): return next(((x, y) for x in U for y in U if put(k, x, y) != put(k, y, x)), (0, 0))
    full = lambda k: 'sum' if OPS[k][1] is None else k
    turning = lambda k: k if clash(k) == (0, 0) else 'sum'
    @functools.cache
    def together(k): return turning(full(k))
    total = lambda k, s, f: functools.reduce(lambda a, x: OPS[together(k)][0](a, f(x)), sorted(s), OPS[together(k)][1])
    pick = lambda s, f: next((x for x in s if f(x) != 'T'), 0)
    every = lambda s, f: 'T' if all(f(x) == 'T' for x in s) else f(pick(s, f))
    when = lambda a, b, x, y: x if a == b else y
    same = lambda a, b: 'T' if a == b else 'F'
    tells = lambda g, x: lambda y: when(g(x), g(y), same(x, y), 'T')
    one = lambda s, g: every(s, lambda x: every(s, tells(g, x)))
    def last(f, v): return next(((s, x) for s in SETS for x in U if f(s) == v != f(s | {x})), (SETS[0], 0))
    b = {'with': put, 'full': full, 'turning': turning, 'unit': lambda k: OPS[k][1], 'first.turned': lambda k: clash(k)[0], 'second.turned': lambda k: clash(k)[1], 'of.member': lambda f, x: f(x),
         'after.fn': lambda f, g: lambda x: f(g(x)), 'all.fn': lambda c: lambda x: c, 'at.two': lambda f, x, y: f(x, y), 'row.fn': lambda f, x: lambda y: f(x, y), 'col.fn': lambda f, y: lambda x: f(x, y),
         'rows.fn': lambda k, t, f: lambda x: total(k, t, lambda y: f(x, y)), 'cols.fn': lambda k, s, f: lambda y: total(k, s, lambda x: f(x, y)), 'turned.fn': lambda k, t, f: lambda s: total(k, t, b['cols.fn'](k, s, f)),
         'empty.set': lambda: SETS[0], 'put.in': lambda x, s: s | {x}, 'is.in': lambda x, s: 'T' if x in s else 'F', 'sum.over': total,
         'sum.fn': lambda k, f: lambda s: total(k, s, f), 'with.fn': lambda k, f, g: lambda x: put(together(k), f(x), g(x)), 'same.fn': lambda f, g: lambda x: same(f(x), g(x)), 'map.fn': lambda c: lambda x: b['send'](c, x),
         'image.set': lambda s, g: frozenset(map(g, s)), 'pick': pick, 'tells': tells, 'tells.all': lambda s, g: lambda x: every(s, tells(g, x)), 'misses': lambda g, y: lambda x: when(y, g(x), 'F', 'T'),
         'given.that': lambda f, g: lambda x: when(f(x), 'T', g(x), 'T'), 'image.fn': lambda g: lambda s: b['image.set'](s, g), 'every.fn': lambda f: lambda s: every(s, f), 'one.fn': lambda g: lambda s: one(s, g), 'has.fn': lambda x: lambda s: b['is.in'](x, s),
         'last.set': lambda f, v: last(f, v)[0], 'last.element': lambda f, v: last(f, v)[1], 'when': when, 'alike': same, 'holds': lambda: 'T', 'fails': lambda: 'F', 'choice': lambda a, x, y: x if a == 'T' else y,
         'ring': lambda r: r, 'sum.of': lambda r: 'sum', 'product.of': lambda r: 'product', 'send': lambda c, x: c[1] * x % 6, 'endo': lambda k, c: c if k == 'sum' else ('by', 1), 'by.left': lambda r, x: ('by', x), 'by.right': lambda r, x: ('by', x)}
    return b


# what stands where: k an operation, s a set, f and g functions from numbers to numbers, p one to "holds" and other values, q one from sets, c a map, e a number
PLACE = {('with', 0): 'k', ('with', 1): 'e', ('with', 2): 'e', ('full', 0): 'k', ('turning', 0): 'k', ('unit', 0): 'k', ('first.turned', 0): 'k', ('second.turned', 0): 'k', ('together', 0): 'k', ('plus.over', 0): 'k', ('plus.over', 1): 'e', ('plus.over', 2): 'e',
         ('put.in', 0): 'e', ('put.in', 1): 's', ('is.in', 0): 'e', ('is.in', 1): 's', ('sum.over', 0): 'k', ('sum.over', 1): 's', ('sum.over', 2): 'f', ('sum.fn', 0): 'k', ('sum.fn', 1): 'f', ('with.fn', 0): 'k', ('with.fn', 1): 'f', ('with.fn', 2): 'f',
         ('same.fn', 0): 'f', ('same.fn', 1): 'f', ('map.fn', 0): 'c', ('after.fn', 0): 'f', ('after.fn', 1): 'f', ('image.set', 0): 's', ('image.set', 1): 'f', ('image.fn', 0): 'f', ('tells', 0): 'f', ('tells', 1): 'e', ('misses', 0): 'f', ('misses', 1): 'e',
         ('tells.all', 0): 's', ('tells.all', 1): 'f', ('one.to.one', 0): 's', ('one.to.one', 1): 'f', ('one.fn', 0): 'f', ('every', 0): 's', ('every', 1): 'p', ('every.fn', 0): 'p', ('pick', 0): 's', ('pick', 1): 'p', ('given.that', 0): 'p', ('given.that', 1): 'p',
         ('has.fn', 0): 'e', ('last.set', 0): 'q', ('last.element', 0): 'q', ('good.set', 0): 'q', ('good.element', 0): 'q', ('endo', 1): 'c', ('moving.fn', 1): 'c', ('send', 0): 'c', ('send', 1): 'e', ('by.left', 1): 'e', ('by.right', 1): 'e', ('of.member', 0): 'f', ('of.member', 1): 'e',
         ('at.two', 0): 'b', ('at.two', 1): 'e', ('at.two', 2): 'e', ('row.fn', 0): 'b', ('row.fn', 1): 'e', ('col.fn', 0): 'b', ('col.fn', 1): 'e', ('all.fn', 0): 'e', **{(c, i): 'kbes'[i] for c in ('in.fn', 'out.fn') for i in range(4)}, ('times.in', 0): 'k', ('times.in', 1): 's', ('times.in', 2): 'e', ('none.claim', 0): 'k',
         **{(c, i): 'ksb'[i] for c in ('rows.fn', 'cols.fn', 'turned.fn', 'double.claim') for i in range(3)}, ('ring', 0): 'k', ('moving.fn', 0): 'k', ('has.claim', 0): 'e', ('has.claim', 1): 'f', ('miss.claim', 0): 'f', ('miss.claim', 1): 'e', ('map.claim', 0): 'k', ('map.claim', 1): 'c', ('map.claim', 2): 'f',
         **{(c + '.claim', i): 'kfg'[i].replace('g', 'f') for c in ('add', 'image', 'same') for i in range(3)}}
RANK = 'vefbpsqkc'                                   # where a variable stands in two kinds of places, the one further on wins: a number is a value, and so on
ON_SETS = ('sum.fn', 'image.fn', 'every.fn', 'one.fn', 'has.fn', 'add.claim', 'map.claim', 'image.claim', 'same.claim', 'has.claim', 'miss.claim', 'turned.fn', 'none.claim', 'double.claim')


def kinds(t, out, kind='v'):
    if t[0] == 'v':
        out[t[1]] = max(out.get(t[1], 'v'), kind, key=RANK.index); return out
    for i, x in enumerate(t[1:]):
        k = PLACE.get((t[0], i), kind if t[0] == 'when' and i > 1 else 'v')
        if t[0] == 'of.member' and i == 1 and t[1][0] in ON_SETS: k = 's'
        if t[0] == 'of.member' and i == 0 and t[2][0] in ('last.set', 'put.in', 'empty.set'): k = 'q'
        if t[0] == 'sum.over' and i == 2 or t[0] == 'of.member' and i == 0: k = k if x[0] == 'v' else 'v'
        kinds(x, out, k)
    return out


def of_kind(k):
    if k == 'v': return random.choice(STRANGE)
    if k == 'e': return random.choice(U)
    if k == 's': return random.choice(SETS)
    if k == 'k': return random.choice(list(OPS))
    if k == 'c': return ('by', random.choice(U))
    if k == 'f': row = random.sample(U, 6) if random.random() < .5 else random.choices(U, k=6); return row.__getitem__
    if k == 'b': rows = [random.choices(U, k=6) for _ in U]; return lambda x, y: rows[x][y]
    if k == 'p': row = random.choices(['T', 'T', 'T', 'F', 3], k=6); return row.__getitem__
    at, other = random.choice(SETS), random.choice(STRANGE)                       # a claim on sets that stops to hold somewhere, or never does
    return random.choice([lambda s: 'F' if at <= s else 'T', lambda s: other if len(s) > len(at) else 'T', lambda s: 'T', lambda s: len(s & at) % 3])


def true(name, sides, box, times=400):
    kind = kinds(sides[1], kinds(sides[0], {}))
    if 'good.set' in str(sides): times = 12                                       # each looks through all sets, with sums over each
    if name == 'by_puts': kind[max(kind)] = 's'                                   # the last variable is any set
    return all(value(sides[0], env, box) == value(sides[1], env, box) for env in ({v: of_kind(k) for v, k in kind.items()} for _ in range(times)))


def laws(theory):
    text = ''
    for part in ('given', 'says'):
        with open(os.path.join(ROOT, theory, part + '.chyp')) as f: text += f.read()
    return {n: s for n, s in CASES[theory].equations.items() if f'\nrule {n} :' in text or n in ('member_when', 'in_when')}


def whole(b):
    """with the boxes that are definitions"""
    b = dict(b)
    for theory in ('core/finite_sets', 'core/module_sums', 'core/double_sums'):
        for n, (left, right) in CASES[theory].equations.items():
            if n in CASES[theory].boxes and left[0] not in b: b[left[0]] = functools.partial(lambda right, *xs: value(right, dict(enumerate(xs)), b), right)
    return b


@pytest.mark.parametrize('theory, many', [('core/finite_sets', 150), ('core/double_sums', 50)])
def test_laws(theory, many):
    random.seed(1); box = whole(boxes()); mine = laws(theory); assert len(mine) > many
    wrong = [n for n, s in mine.items() if not true(n, s, box)]
    assert not wrong, wrong


@pytest.mark.parametrize('law, box, wrong', [
    ('sum_put', 'sum.over', lambda b: lambda k, s, f: b['sum.over'](k, s | {0}, f)), ('image_put', 'image.set', lambda b: lambda s, g: s), ('in_put', 'put.in', lambda b: lambda x, s: frozenset([x])), ('pick_all', 'pick', lambda b: lambda s, f: 0),
    ('by_puts', 'last.set', lambda b: lambda f, v: SETS[0]), ('turning_known', 'turning', lambda b: lambda k: 'sum'),
    ('sum_over_image', 'one.to.one', lambda b: lambda s, g: 'T'), ('sums_same', 'every', lambda b: lambda s, f: 'T'), ('sum_over_add', 'with.fn', lambda b: lambda k, f, g: f), ('times_sum', 'map.fn', lambda b: lambda c: lambda x: (c[1] * x + 1) % 6)])
def test_false_laws(law, box, wrong):
    b = whole(boxes()); random.seed(3)
    b[box] = wrong(dict(b))
    assert not true(law, laws('core/finite_sets')[law], b, 4000)


@pytest.mark.parametrize('box, wrong', [('cols.fn', lambda b: lambda k, s, f: b['rows.fn'](k, s, f)), ('sum.over', lambda b: lambda k, s, f: functools.reduce(lambda a, x: a * a + f(x), sorted(s), 0))])
def test_false_sums_in_two_orders(box, wrong):
    b = whole(boxes()); random.seed(3); b[box] = wrong(dict(b))
    if box == 'sum.over': b['rows.fn'] = lambda k, t, f: lambda x: b[box](k, t, lambda y: f(x, y)); b['cols.fn'] = lambda k, s, f: lambda y: b[box](k, s, lambda x: f(x, y))
    assert not true('sum_turned', laws('core/double_sums')['sum_turned'], b, 4000)


def test_no_function_reads_what_it_is_given():
    """nothing here may put a function after another as an operation, or read functions in the ways of core/functions: see the head of core/finite_sets/given.chyp"""
    for theory in ('core/finite_sets', 'core/module_sums', 'core/double_sums'):
        with open(os.path.join(ROOT, theory, 'given.chyp')) as f: text = ' '.join(line for line in f if not line.startswith('#'))
        assert 'core.functions' not in text and 'core.recursion' not in text and 'chaining' not in text
        for n, (left, right) in CASES[theory].equations.items():
            if f'rule {n} :' in text and left[0] == 'of.member' and left[1][0] != 'v':
                given = left[2]; reads = [t for t in parts(right) if t[0] in ('of.member', 'at.two') and given in parts(t[1])]
                assert not reads, n


def parts(t): return [t] + [y for x in t[1:] if isinstance(x, tuple) for y in parts(x)]


@pytest.mark.parametrize('name', WORLDS)
def test_sums_in_modules(name):
    w = WORLDS[name]; random.seed(name); m = module(w); b = boxes(); mine = laws('core/module_sums')
    def total(k, s, f): return functools.reduce(lambda a, x: m['with'](k, a, f(x)), sorted(s), m['unit'](k))
    b |= m; b |= {n: boxes()[n] for n in ('holds', 'alike', 'choice')}
    b |= {'sum.over': total, 'map.fn': lambda c: lambda x: m['send'](c, x), 'part.fn': lambda p, q: lambda x: m['in.part'](p, q, x)}
    b = whole(b)
    rows = lambda vs: random.choices(vs, k=6).__getitem__
    for law, pools in (('lin_sum', {'f': lambda: random.randrange(len(w.maps)), 's': lambda: random.choice(SETS), 'g': lambda: rows(w.v)}), ('act_sum', {'m': lambda: 'm', 's': lambda: random.choice(SETS), 'r': lambda: random.choice(w.s), 'g': lambda: rows(w.v)}),
                       ('sum_act', {'m': lambda: 'm', 's': lambda: random.choice(SETS), 'v': lambda: random.choice(w.v), 'g': lambda: rows(w.s)}), ('part_sum', {'m': lambda: 'm', 'p': lambda: random.choice(w.parts), 's': lambda: random.choice(SETS), 'g': lambda: rows(w.v)})):
        for _ in range(100):
            env = {i: pool() for i, pool in enumerate(pools.values())}
            try: assert value(mine[law][0], env, b) == value(mine[law][1], env, b), law
            except (KeyError, TypeError, AttributeError) as e: raise AssertionError((law, mine[law], env)) from e
