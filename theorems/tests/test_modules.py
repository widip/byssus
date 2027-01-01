"""core/modules: what it assumes and what it says, on five real modules, one of them over a ring whose product can't be turned around, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_modules.py

In each of them every map goes from the module to itself. Each law is tried with every vector, or many, of that module."""
import functools
import itertools
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'tests'), os.path.join(ROOT, 'tools')]
from test_reals import value                        # noqa: E402
from theories import CASES                          # noqa: E402


class World:
    """a ring (elements, plus, times, one), vectors (elements, plus), act(r, x), and maps [(f, s)] with f(r x) = s(r) f(x). The zero of each comes first in its list"""
    def __init__(self, scalars, s_add, s_mul, one, vectors, v_add, act, maps, itself=False):
        self.s, self.s_add, self.s_mul, self.one, self.v, self.v_add, self.act, self.maps, self.itself = scalars, s_add, s_mul, one, vectors, v_add, act, maps, itself
        self.parts = {frozenset(vectors), frozenset(vectors[:1])}
        for g in itertools.chain(((x,) for x in vectors), itertools.islice(itertools.combinations(vectors, 2), 40)):
            part, new = {vectors[0]}, set(g)
            while new - part: part |= new; new = {v_add(x, y) for x in part for y in part} | {act(r, x) for r in scalars for x in part}
            self.parts.add(frozenset(part))
        self.parts = sorted(self.parts, key=sorted)
        for f, s in maps:
            assert all(f(v_add(x, y)) == v_add(f(x), f(y)) for x in vectors for y in vectors) and all(f(act(r, x)) == act(s(r), f(x)) for r in scalars for x in vectors)


def whole(n, k, rows):
    pairs = list(itertools.product(range(n), repeat=k))
    plus = lambda x, y: tuple((a + b) % n for a, b in zip(x, y))
    return World(list(range(n)), lambda r, s: (r + s) % n, lambda r, s: r * s % n, 1 % n, pairs, plus, lambda r, x: tuple(r * a % n for a in x),
                 [(functools.partial(lambda m, x: tuple(sum(a * b for a, b in zip(row, x)) % n for row in m), m), lambda r: r) for m in rows])


def four():
    """the field with four elements over itself, with squaring: a map that changes the scalars"""
    def times(x, y):
        z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
        return z ^ 7 if z & 4 else z
    F = list(range(4)); plus = lambda x, y: x ^ y
    return World(F, plus, times, 1, F, plus, times, [(lambda x: times(x, x), lambda r: times(r, r)), (lambda x: times(2, x), lambda r: r)], True)


def six():
    Z = list(range(6)); plus = lambda x, y: (x + y) % 6; times = lambda x, y: x * y % 6
    return World(Z, plus, times, 1, Z, plus, times, [(lambda x: 2 * x % 6, lambda r: r), (lambda x: 3 * x % 6, lambda r: r)], True)


def squares():
    """two by two matrices of bits, on columns"""
    S = list(itertools.product(range(2), repeat=4)); V = list(itertools.product(range(2), repeat=2))
    plus = lambda x, y: tuple(a ^ b for a, b in zip(x, y))
    times = lambda a, b: tuple((a[2 * i] & b[j]) ^ (a[2 * i + 1] & b[2 + j]) for i in range(2) for j in range(2))
    act = lambda a, x: tuple((a[2 * i] & x[0]) ^ (a[2 * i + 1] & x[1]) for i in range(2))
    return World(S, plus, times, (1, 0, 0, 1), V, plus, act, [(lambda x: x, lambda r: r), (lambda x: (0, 0), lambda r: r)])


WORLDS = {'6 x 6': whole(6, 2, [((1, 2), (3, 0)), ((0, 0), (0, 2))]), '4': whole(4, 1, [((2,),)]), 'four': four(), 'six': six(), 'matrices': squares()}


def boxes(w):
    groups = {'sum': (w.s, w.s_add), 'vectors': (w.v, w.v_add)}
    def zero(k): return groups[k][0][0]
    def minus(k, x): return next(y for y in groups[k][0] if groups[k][1](y, x) == zero(k))
    def put(k, x, y): return w.s_mul(x, y) if k == 'product' else groups[k][1](x, y)
    def unit(k): return w.one if k == 'product' else zero(k)
    vectors = 'sum' if w.itself else 'vectors'
    part = lambda m, p, x: x if x in p else w.v[0]
    lin = lambda f, x: w.maps[f][0](x)
    return {'with': put, 'unit': unit, 'inverse': minus, 'grouped': lambda k: k, 'turning': lambda k: k, 'full': lambda k: k, 'ring': lambda r: r, 'one.in': lambda r: r, 'sum.of': lambda r: 'sum', 'product.of': lambda r: 'product',
            'vectors.of': lambda m: vectors, 'ring.of': lambda m: 'ring', 'from.module': lambda f: 'm', 'to.module': lambda f: 'm', 'scalar.to': lambda f, r: w.maps[f][1](r), 'over.itself': lambda k: 'm', 'zero.part': lambda: frozenset(w.v[:1]),
            'linear': lambda f: ('linear', f), 'by.scalar': lambda m, r: ('scalar', r), 'by.vector': lambda m, x: ('vector', x), 'source': lambda c: 'sum' if c[0] == 'vector' else vectors, 'target': lambda c: vectors,
            'send': lambda c, x: {'linear': lambda: lin(c[1], x), 'scalar': lambda: w.act(c[1], x), 'vector': lambda: w.act(x, c[1])}[c[0]](),
            'in.part': part, 'pulled': lambda f, p: frozenset(x for x in w.v if lin(f, x) in p), 'act.on': lambda m, r, x: w.act(r, x), 'lin': lin, 'v.add': lambda m, x, y: w.v_add(x, y), 'v.neg': lambda m, x: minus('vectors', x),
            'v.0': lambda m: w.v[0], 's.add': lambda m, x, y: w.s_add(x, y), 's.neg': lambda m, x: minus('sum', x), 's.0': lambda m: w.s[0], 's.mul': lambda m, x, y: w.s_mul(x, y), 's.1': lambda m: w.one,
            'part.has': lambda m, p, x: part(m, p, x) == x, 'combine': lambda m, r, x, s, y: w.v_add(w.act(r, x), w.act(s, y)), 'when': lambda a, b, x, y: x if a == b else y, 'alike': lambda a, b: a == b, 'holds': lambda: True, 'choice': lambda a, x, y: x if a is True else y}


SCALAR = {('act.on', 1), ('by.scalar', 1), ('s.add', 1), ('s.add', 2), ('s.neg', 1), ('s.mul', 1), ('s.mul', 2), ('scalar.to', 1), ('combine', 1), ('combine', 3)}
OTHER = {('send', 0): 'c', ('linear', 0): 'f', ('lin', 0): 'f', ('from.module', 0): 'f', ('to.module', 0): 'f', ('scalar.to', 0): 'f', ('pulled', 0): 'f', ('pulled', 1): 'p', ('in.part', 1): 'p', ('part.has', 1): 'p'}


def kinds(t, out, kind=None):
    if t[0] == 'v':
        if kind or t[1] not in out: out[t[1]] = kind or 'v'
        return out
    for i, x in enumerate(t[1:]): kinds(x, out, 's' if (t[0], i) in SCALAR or t[:1] == ('send',) and i and t[1][0] == 'by.vector' else OTHER.get((t[0], i), kind if t[0] == 'when' else None))
    return out


def true(sides, w, box, times=300):
    kind = kinds(sides[1], kinds(sides[0], {}))
    values = {'v': w.v, 's': w.s, 'f': range(len(w.maps)), 'p': w.parts, 'c': [*(('scalar', r) for r in w.s), *(('linear', f) for f in range(len(w.maps)))]}
    return all(value(sides[0], env, box) == value(sides[1], env, box) for env in ({v: random.choice(values[k]) for v, k in kind.items()} for _ in range(times)))


def laws():
    text = ''
    for part in ('given', 'says'):
        with open(os.path.join(ROOT, 'core/modules', part + '.chyp')) as f: text += f.read()
    return {n: s for n, s in CASES['core/modules'].equations.items() if f'\nrule {n} :' in text or n in ('send_when', 'part_when')}


@pytest.mark.parametrize('name', WORLDS)
def test_laws(name):
    w = WORLDS[name]; random.seed(name); mine = laws(); assert len(mine) >= 60
    for n, s in mine.items():
        if 'over.itself' not in str(s) or w.itself: assert true(s, w, boxes(w)), n


@pytest.mark.parametrize('law, name, box, wrong', [
    ('act_act', 'matrices', 's.mul', lambda w: lambda m, x, y: w.s_mul(y, x)), ('linear_act', 'four', 'scalar.to', lambda w: lambda f, r: r), ('part_closed', '6 x 6', 'in.part', lambda w: lambda m, p, x: x if x in w.v[:2] else w.v[0]),
    ('pulled_part', 'six', 'pulled', lambda w: lambda f, p: p), ('pulled_in', 'six', 'pulled', lambda w: lambda f, p: p), ('act_one', 'six', 's.1', lambda w: lambda m: 5), ('minus_one', '6 x 6', 's.neg', lambda w: lambda m, r: r),
    ('kernel', '6 x 6', 'zero.part', lambda w: lambda: w.parts[-1])])
def test_false_laws(law, name, box, wrong):
    random.seed(7); w = WORLDS[name]
    assert not true(laws()[law], w, {**boxes(w), box: wrong(w)}, 3000)
