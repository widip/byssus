"""numbers/finite_sums and numbers/finite_products: what they assume and what they say, on sequences of fractions up to n = 9, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_finite_sums.py

A sequence is a small term that says how to compute its value at n. "A place where two of them differ" is looked for up to 40."""
import functools
import math
import os
import random
import sys
from fractions import Fraction

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'tests'), os.path.join(ROOT, 'tools')]
from test_limits import KIND, kinds, own            # noqa: E402
from test_reals import REALS, value                 # noqa: E402

NUMBERS = {'over': lambda n: Fraction(1, n), 'turns': lambda n: (-1) ** n, 'grows': lambda n: n, 'rest': lambda n: n % 3, 'prime': lambda n: int(n in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47))}
MAKE = {'add': lambda x, y: x + y, 'mul': lambda x, y: x * y, 'minus': lambda x, y: x - y, 'max': max, 'exp': lambda x: math.exp(x), 'pos': lambda x: max(0, x), 'abs': abs}


@functools.cache
def at(f, n):
    k, *a = f
    if k == 'same': return a[0]
    if k in NUMBERS: return NUMBERS[k](n)
    if k == 'from': return at(a[0], n + a[1])
    if k == 'choose': return at(a[2], n) if at(a[0], n) == a[1] else at(a[3], n)
    if k == 'sums': return at(a[0], n) + (at(f, n - 1) if n > 1 else 0)
    if k == 'products': return at(a[0], n) * (at(f, n - 1) if n > 1 else 1)
    return MAKE[k](*(at(x, n) for x in a))


def differs(f, g): return next((n for n in range(1, 41) if at(f, n) != at(g, n)), 1)


ONE, ZERO, LESS = ('same', 1), ('same', 0), ('same', -1)
BOXES = {**REALS, 'at': at, 'differs.at': differs, 'like': lambda f, g: f if at(f, differs(f, g)) == at(g, differs(f, g)) else g, 'seq.same': lambda x: ('same', x), 'seq.from': lambda f, m: ('from', f, m), 'seq.real': lambda: ('grows',),
         'seq.choose': lambda s, v, f, g: ('choose', s, v, f, g), 'seq.keep': lambda s, v, f: ('choose', s, v, f, ZERO), 'seq.leave': lambda s, v, f: ('choose', s, v, ZERO, f), 'seq.keep.times': lambda s, v, f: ('choose', s, v, f, ONE),
         'seq.leave.times': lambda s, v, f: ('choose', s, v, ONE, f), 'abs': abs, 'dist': lambda x, y: abs(x - y),
         **{'seq.' + k: (lambda *a, k=k: (k, *a)) for k in ('sums', 'products', 'add', 'mul', 'minus', 'max', 'exp', 'pos', 'abs')}}
KINDS = {**{(b, i): 'f' for b in BOXES if b.startswith('seq.') and b not in ('seq.same', 'seq.real') for i in range(2)}, ('seq.choose', 0): 'f', ('seq.choose', 2): 'f', ('seq.choose', 3): 'f', ('seq.from', 1): 'n',
         **{(b, 2): 'f' for b in ('seq.keep', 'seq.leave', 'seq.keep.times', 'seq.leave.times')}, **{(b, 1): 'v' for b in ('seq.choose', 'seq.keep', 'seq.leave', 'seq.keep.times', 'seq.leave.times')},
         ('differs.at', 0): 'f', ('differs.at', 1): 'f', ('like', 0): 'f', ('like', 1): 'f', ('at', 0): 'f', ('power', 0): 'n', ('power', 1): 'n'}
SEQUENCES = [ZERO, ONE, ('same', Fraction(-3, 2)), ('over',), ('turns',), ('grows',), ('rest',), ('prime',), ('mul', ('turns',), ('over',)), ('max', ('turns',), ('over',)), ('add', ('over',), LESS), ('from', ('over',), 2), ('mul', ('over',), ('rest',))]


INDUCTION = ("'last'", '.gap', "'max.gap.too'", "'keep.less'", "'like.times'", "'max.times'", "'split.times'", "'keep.times'")      # differences that are only there for an induction


def laws(theory): return {n: s for n, s in own(theory).items() if not any(x in str(s) for x in INDUCTION)}


def true(sides, boxes=BOXES, times=300):
    for _ in range(times):
        kind = kinds(sides[1], kinds(sides[0], {}))
        fs = random.sample(SEQUENCES, 3)
        fs = [fs[0]] * 2 if random.random() < .2 else fs
        env = {v: random.choice(fs) if k == 'f' else random.randint(1, 4) if k == 'n' else random.choice((0, 1, 2)) if k == 'v' else random.choice((0, 1, 2, -1, Fraction(1, 3), Fraction(-5, 2))) for v, k in kind.items()}
        a, b = (value(s, env, boxes) for s in sides)
        if a != b and (isinstance(a, tuple) or isinstance(b, tuple) or not math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9)): return False
    return True


@pytest.fixture(autouse=True)
def kinds_of_these_theories(monkeypatch):
    for k, v in KINDS.items(): monkeypatch.setitem(KIND, k, v)


@pytest.mark.parametrize('theory, least', [('numbers/finite_sums', 30), ('numbers/finite_products', 30)])
def test_laws(theory, least):
    random.seed(theory); mine = laws(theory); assert len(mine) >= least
    for n, s in mine.items(): assert true(s), n


def test_term_by_term():
    """sums_less and products_less say something where each term is at most the matching one, and where one is not"""
    f, g = ('add', ('over',), LESS), ('over',)
    top = ('max', f, g)
    assert at(top, differs(top, g)) == at(g, differs(top, g)) and all(at(('sums', f), n) <= at(('sums', g), n) for n in range(1, 10))
    top = ('max', g, f); assert at(top, differs(top, f)) != at(f, differs(top, f))


@pytest.mark.parametrize('theory, law, box, wrong', [
    ('sums', 'same_there', 'differs.at', lambda f, g: 1), ('sums', 'sums_less', 'differs.at', lambda f, g: 2), ('sums', 'sums_keep', 'seq.leave', lambda s, v, f: ZERO), ('sums', 'sums_split', 'seq.from', lambda f, m: f),
    ('sums', 'sums_abs', 'seq.abs', lambda f: f), ('sums', 'sums_keep_less', 'seq.max', lambda f, g: g), ('products', 'products_max', 'seq.pos', lambda f: f), ('products', 'products_keep', 'seq.leave.times', lambda s, v, f: ('choose', s, v, ZERO, f)),
    ('products', 'products_exp', 'seq.sums', lambda f: f)])
def test_false_laws(theory, law, box, wrong):
    random.seed(5)
    assert not true(own('numbers/finite_' + theory)[law], {**BOXES, box: wrong}, 3000)
