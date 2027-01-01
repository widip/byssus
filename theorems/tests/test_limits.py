"""numbers/limits, numbers/limits_of_products, numbers/series and numbers/series_of_squares: what they assume and what they say, on sequences with a limit and without one, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_limits.py

A sequence is a small term: ('same', x), ('over',), ('turns',) for -1, 1, -1 ..., ('grows',) for n, and sums, products, sums from the start and so on of these. Whether it has a limit is seen from its values far out, so the sums from
the start are computed by formulas, which are tried on the first numbers too. Rules that speak of a last place, as steps of an induction do, aren't tried."""
import functools
import math
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'tests'), os.path.join(ROOT, 'tools')]
from test_reals import REALS, names, value          # noqa: E402
from theories import CASES, terms                          # noqa: E402

FAR = [*(10 ** 9 + i for i in range(4)), 10 ** 12]
STEPS = (1, 2, 3, 4, 7, 50, 1001, *FAR)


BOTH = {'add': lambda x, y: x + y, 'mul': lambda x, y: x * y, 'minus': lambda x, y: x - y, 'max': max}


@functools.cache
def at(f, n):
    if f[0] == 'same': return f[1]
    if f[0] in ('over', 'turns', 'grows'): return {'over': 1 / n, 'turns': (-1) ** n, 'grows': n}[f[0]]
    if f[0] == 'next': return at(f[1], n + 1)
    if f[0] == 'from': return at(f[1], n + f[2])
    return sums(f[1], n) if f[0] == 'sums' else BOTH[f[0]](at(f[1], n), at(f[2], n))


def sums(f, n):
    """f(1) + ... + f(n)"""
    k, *a = f
    if k == 'same': return n * a[0]
    if k == 'turns': return -(n % 2)
    if k == 'grows': return n * (n + 1) / 2
    if k == 'next': return sums(a[0], n + 1) - at(a[0], 1)
    if k == 'from': return sums(a[0], n + a[1]) - sums(a[0], a[1])
    if k in ('add', 'minus'): return BOTH[k](sums(a[0], n), sums(a[1], n))
    if k == 'mul' and a[0][0] == 'same': return a[0][1] * sums(a[1], n)
    if n <= 50: return sum(at(f, i) for i in range(1, n + 1))
    if k == 'over': return math.log(n) + 0.57721566490153286 + 1 / (2 * n) - 1 / (12 * n ** 2)
    if f == ('mul', ('over',), ('over',)): return math.pi ** 2 / 6 - 1 / n + 1 / (2 * n ** 2) - 1 / (6 * n ** 3)
    if f == BY_NEXT: return 1 - 1 / (n + 1)
    if f == SQUARES: return sums(('mul', ('over',), ('over',)), n + 1) - 1
    if f == CUBES: return sums(BY_NEXT, n) - sums(SQUARES, n)
    raise NotImplementedError(f)


BY_NEXT = ('mul', ('over',), ('next', ('over',)))
SQUARES = ('mul', ('next', ('over',)), ('next', ('over',)))
CUBES = ('mul', ('over',), SQUARES)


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
          'seq.same': lambda x: ('same', x), 'seq.add': lambda f, g: ('add', f, g), 'seq.mul': lambda f, g: ('mul', f, g), 'seq.next': lambda f: ('next', f), 'seq.from': lambda f, m: ('next', f) if m == 1 else ('from', f, m), 'seq.sums': lambda f: ('sums', f), 'seq.max': lambda f, g: ('max', f, g), 'seq.minus': lambda f, g: ('minus', f, g), 'one.by.next': lambda: BY_NEXT,
          'over.squares': lambda: SQUARES, 'over.cubes': lambda: CUBES, 'falls.at': lambda f: next((n for n in STEPS if at(f, n) > at(f, n + 1)), 1), 'passes.at': lambda f, b: next((n for n in STEPS if at(f, n) > b), 1),
          'one.over': lambda: ('over',),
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
LIMITS['seq.step'] = lambda f: ('minus', ('next', f), f)
LIMITS['summing'] = lambda f: ('same', 0) if limit(('sums', f)) is None else f
LIMITS['series'] = lambda f: limit(('sums', f)) or 0
LIMITS['add.gap'] = lambda f, g: ('minus', ('sums', ('add', f, g)), ('add', ('sums', f), ('sums', g)))
LIMITS['mul.gap'] = lambda x, f: ('minus', ('sums', ('mul', ('same', x), f)), ('mul', ('same', x), ('sums', f)))
LIMITS['step.gap'] = lambda f: ('minus', ('sums', ('minus', ('next', f), f)), ('minus', ('next', f), ('same', at(f, 1))))
LIMITS['next.gap'] = lambda: ('minus', ('sums', BY_NEXT), ('minus', ('same', 1), ('next', ('over',))))
LIMITS['cubes.gap'] = lambda: ('minus', ('max', ('sums', CUBES), ('same', 0)), ('sums', CUBES))
LIMITS['squares.gap'] = lambda: ('minus', ('add', ('sums', SQUARES), ('sums', CUBES)), ('minus', ('same', 1), ('next', ('over',))))
KIND = {**{(b, 0): 'f' for b in ('at', 'settling', 'lim', 'close.from', 'far.after', 'worst.size', 'miss', 'seq.add', 'seq.mul', 'seq.next', 'seq.from', 'seq.sums', 'seq.minus', 'seq.max', 'seq.step', 'summing', 'series', 'add.gap', 'step.gap', 'falls.at', 'passes.at', 'misses.from', 'limit.fails', 'made', 'sum.from', 'product.from')},
        **{(b, 1): 'f' for b in ('seq.add', 'seq.mul', 'seq.minus', 'seq.max', 'add.gap', 'mul.gap', 'sum.from', 'product.from')}, **{(b, i): 'n' for b, i in (('at', 1), ('seq.from', 1), ('miss', 3), ('far.after', 3), ('plus', 0), ('plus', 1), ('real', 0), ('product', 0), ('product', 1))}}
SEQUENCES = [('same', 0), ('same', 2), ('same', -1.5), ('over',), ('turns',), ('grows',), ('add', ('same', 2), ('over',)), ('mul', ('turns',), ('over',)), ('add', ('turns',), ('over',)), ('mul', ('same', -1), ('over',)),
             ('mul', ('turns',), ('turns',)), ('add', ('same', -1.5), ('mul', ('same', 3), ('over',)))]


def kinds(t, out, kind='x'):
    if t[0] == 'v': out[t[1]] = kind if kind != 'x' or t[1] not in out else out[t[1]]
    elif t[0] == 'when': [kinds(x, out) for x in t[1:3]], [kinds(x, out, kind) for x in t[3:]]
    else: [kinds(x, out, KIND.get((t[0], i), 'x')) for i, x in enumerate(t[1:])]
    return out


def true(sides, boxes=LIMITS, times=250, sequences=SEQUENCES):
    kind = kinds(sides[1], kinds(sides[0], {}))
    if sides[1][0] == 'v' and kinds(sides[0], {}).get(sides[1][1]) == 'f': kind[sides[1][1]] = 'f'
    seen = 0
    for _ in range(times):
        env = {v: random.choice(sequences) if k == 'f' else random.choice((1, 2, 3, 10, 1000)) if k == 'n' else random.choice((0, 1, 2, -1.5, random.uniform(-4, 3))) for v, k in kind.items()}
        try: a, b = value(sides[0], env, boxes), value(sides[1], env, boxes)
        except OverflowError: continue                              # exp of something too large for the machine's numbers
        if a != b and (isinstance(a, tuple) or isinstance(b, tuple) or not math.isclose(a, b, rel_tol=1e-6, abs_tol=1e-5)): return False
        seen += 1
    return seen > times / 4


def own(theory):
    text = ''
    for part in ('given', 'says'):
        with open(os.path.join(ROOT, theory, part + '.chyp')) as f: text += f.read()
    return {n: s for n, s in CASES[theory].equations.items() if f'\nrule {n} :' in text}


def laws(theory):
    return {n: s for n, s in own(theory).items() if "'last'" not in str(s)}


@pytest.mark.parametrize('theory, least', [('numbers/limits', 60), ('numbers/limits_of_products', 35)])
def test_limits(theory, least):
    random.seed(theory); mine = laws(theory); assert len(mine) >= least
    for n, s in mine.items(): assert true(s), n


SUMMED = [('same', 0), ('same', 2), ('over',), ('turns',), ('grows',), ('mul', ('over',), ('over',)), BY_NEXT, SQUARES, CUBES, ('add', BY_NEXT, ('mul', ('same', -3), SQUARES)), ('next', BY_NEXT), ('minus', ('next', ('over',)), ('over',))]


@pytest.mark.parametrize('theory, least', [('numbers/series', 60), ('numbers/series_of_squares', 35)])
def test_series(theory, least):
    random.seed(theory); mine = laws(theory); assert len(mine) >= least
    for n, s in mine.items(): assert true(s, sequences=SUMMED), n


def test_examples():
    assert [limit(f) for f in SEQUENCES] == [0, 2, -1.5, 0, None, None, 2, 0, None, 0, 1, -1.5]
    assert [limit(('sums', f)) for f in SUMMED] == [0, None, None, None, None, 1.6449341, 1, 0.6449341, 0.3550659, -0.9348022, 0.5, -1]
    for f in SUMMED:
        for n in (1, 2, 51, 52, 300): assert math.isclose(sums(f, n), sum(at(f, i) for i in range(1, n + 1)), rel_tol=1e-6, abs_tol=1e-6), (f, n)


@pytest.mark.parametrize('theory, law', [('series_of_squares', 'rising_bounded'), ('limits', 'at_when_first'), ('limits', 'lim_when'), ('limits', 'above_least'), ('series', 'sums_when')])
def test_known_theorems(theory, law):
    random.seed(law); rule = CASES['numbers/' + theory].rules[law]; equation = terms(rule.lhs)[0], terms(rule.rhs)[0]
    for sequences in (SUMMED, [('sums', f) for f in SUMMED], SEQUENCES): assert true(equation, sequences=sequences)


@pytest.mark.parametrize('theory, law, box, wrong', [
    ('limits', 'has_limit', 'lim', lambda f: 1), ('limits', 'some_place', 'far.after', lambda f, l, z, n: 1), ('limits', 'all_places', 'limit.fails', lambda f, l: 0), ('limits', 'limit_there', 'settling', lambda f: f),
    ('limits', 'above_is', 'above', lambda x: 1), ('limits', 'sum_lim', 'settling', lambda f: f), ('series', 'summing_fails', 'summing', lambda f: f), ('series', 'series_add', 'summing', lambda f: f),
    ('series', 'sums_next', 'seq.sums', lambda f: f), ('series_of_squares', 'squares_below', 'r.1', lambda: 0.5)])
def test_false_laws(theory, law, box, wrong):
    random.seed(3)
    assert not true(own('numbers/' + theory)[law], {**LIMITS, box: wrong}, 3000, SEQUENCES if theory == 'limits' else SUMMED)
