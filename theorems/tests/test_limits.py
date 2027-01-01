"""numbers/limits and numbers/limits_of_products: what they assume and what they say, on sequences with a limit and without one, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_limits.py

A sequence is a small term: ('same', x), ('over',), ('turns',) for -1, 1, -1 ..., ('grows',) for n, and sums, products and negatives of these. Whether it has a limit is seen from its values far out."""
import functools
import math
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'tests'), os.path.join(ROOT, 'tools')]
from test_reals import REALS, names, value          # noqa: E402
from theories import CASES                          # noqa: E402

FAR = [10 ** 9 + i for i in range(4)]
STEPS = (1, 2, 3, 4, 7, 50, 1001, *FAR)


@functools.cache
def at(f, n):
    if f[0] == 'same': return f[1]
    if f[0] in ('over', 'turns', 'grows'): return {'over': 1 / n, 'turns': (-1) ** n, 'grows': n}[f[0]]
    return at(f[1], n) + at(f[2], n) if f[0] == 'add' else at(f[1], n) * at(f[2], n) if f[0] == 'mul' else -at(f[1], n)


def limit(f):
    """None if there is none"""
    far = [at(f, n) for n in FAR]
    return None if max(far) - min(far) > 1e-5 or any('grows' in str(f) and abs(x) > 1e4 for x in far) else round(far[0], 7)


def dist(x, y): return abs(x - y)
def goes(f, l): return limit(f) is not None and dist(limit(f), l) < 1e-5
def miss(f, l, z, n): return max(dist(at(f, n), l) - 1e-7, math.exp(z)) - math.exp(z)
def far_after(f, l, z, n): return next((k for k in STEPS if miss(f, l, z, n + k)), 1)
def close_from(f, l, z): return next((n for n in (2 ** i for i in range(24)) if not miss(f, l, z, n + far_after(f, l, z, n))), 1) if goes(f, l) else 1
def worst(f, l): return 0.5 if goes(f, l) else math.log(max(dist(at(f, n), l) for n in FAR) / 2)


LIMITS = {**REALS, 'at': at, 'settling': lambda f: ('same', 0) if limit(f) is None else f, 'lim': lambda f: limit(f) or 0, 'close.from': close_from, 'far.after': far_after, 'worst.size': worst, 'miss': miss,
          'seq.same': lambda x: ('same', x), 'seq.add': lambda f, g: ('add', f, g), 'seq.mul': lambda f, g: ('mul', f, g), 'seq.neg': lambda f: ('neg', f), 'one.over': lambda: ('over',),
          'above': lambda x: max(1, math.ceil(x)), 'abs': abs, 'dist': dist}
LIMITS['misses.from'] = lambda f, l, z, b=LIMITS: b['miss'](f, l, z, b['close.from'](f, l, z) + b['far.after'](f, l, z, b['close.from'](f, l, z)))
LIMITS['limit.fails'] = lambda f, l: LIMITS['misses.from'](f, l, worst(f, l))
LIMITS['made'] = lambda f, l: f if goes(f, l) else ('same', l)
LIMITS['half.size'] = lambda z: z - math.log(2)
LIMITS['wide'] = lambda l, m: 1 + abs(l) + abs(m)
LIMITS['fine.size'] = lambda l, m, z: -max(0, math.log(1 + abs(l) + abs(m)) - z)
def both(f, g, size): return close_from(LIMITS['settling'](f), LIMITS['lim'](f), size) + close_from(LIMITS['settling'](g), LIMITS['lim'](g), size)
LIMITS['sum.from'] = lambda f, g, z: both(f, g, z - math.log(2))
LIMITS['product.from'] = lambda f, g, z: both(f, g, LIMITS['fine.size'](LIMITS['lim'](f), LIMITS['lim'](g), z))
KIND = {**{(b, 0): 'f' for b in ('at', 'settling', 'lim', 'close.from', 'far.after', 'worst.size', 'miss', 'seq.add', 'seq.mul', 'seq.neg', 'misses.from', 'limit.fails', 'made', 'sum.from', 'product.from')},
        **{(b, 1): 'f' for b in ('seq.add', 'seq.mul', 'sum.from', 'product.from')}, **{(b, i): 'n' for b, i in (('at', 1), ('miss', 3), ('far.after', 3), ('plus', 0), ('plus', 1), ('real', 0), ('product', 0), ('product', 1))}}
SEQUENCES = [('same', 0), ('same', 2), ('same', -1.5), ('over',), ('turns',), ('grows',), ('add', ('same', 2), ('over',)), ('mul', ('turns',), ('over',)), ('add', ('turns',), ('over',)), ('neg', ('over',)),
             ('mul', ('turns',), ('turns',)), ('add', ('same', -1.5), ('mul', ('same', 3), ('over',)))]


def kinds(t, out, kind='x'):
    if t[0] == 'v': out[t[1]] = kind if kind != 'x' or t[1] not in out else out[t[1]]
    elif t[0] == 'when': [kinds(x, out) for x in t[1:3]], [kinds(x, out, kind) for x in t[3:]]
    else: [kinds(x, out, KIND.get((t[0], i), 'x')) for i, x in enumerate(t[1:])]
    return out


def true(sides, boxes=LIMITS, times=250):
    kind = kinds(sides[1], kinds(sides[0], {}))
    if sides[1][0] == 'v' and kinds(sides[0], {}).get(sides[1][1]) == 'f': kind[sides[1][1]] = 'f'
    for _ in range(times):
        env = {v: random.choice(SEQUENCES) if k == 'f' else random.choice((1, 2, 3, 10, 1000)) if k == 'n' else random.choice((0, 1, 2, -1.5, random.uniform(-4, 3))) for v, k in kind.items()}
        a, b = value(sides[0], env, boxes), value(sides[1], env, boxes)
        if a != b and (isinstance(a, tuple) or isinstance(b, tuple) or not math.isclose(a, b, rel_tol=1e-6, abs_tol=1e-5)): return False
    return True


def own(theory):
    text = ''
    for part in ('given', 'says'):
        with open(os.path.join(ROOT, theory, part + '.chyp')) as f: text += f.read()
    return {n: s for n, s in CASES[theory].equations.items() if f'\nrule {n} :' in text}


@pytest.mark.parametrize('theory, least', [('numbers/limits', 50), ('numbers/limits_of_products', 35)])
def test_limits(theory, least):
    random.seed(theory); laws = own(theory); assert len(laws) >= least
    for n, s in laws.items(): assert true(s), n


def test_examples_have_and_have_no_limit():
    assert [limit(f) for f in SEQUENCES] == [0, 2, -1.5, 0, None, None, 2, 0, None, 0, 1, -1.5]


@pytest.mark.parametrize('law, box, wrong', [('settles', 'limit.fails', lambda f, l: 0), ('has_limit', 'settling', lambda f: f), ('some_place', 'far.after', lambda f, l, z, n: 1), ('place_near', 'lim', lambda f: 1),
                                             ('no_gap', 'r.1', lambda: 0), ('above_is', 'above', lambda x: 1), ('sum_lim', 'settling', lambda f: f)])
def test_false_laws(law, box, wrong):
    random.seed(3)
    assert not true(own('numbers/limits')[law], {**LIMITS, box: wrong}, 3000)
