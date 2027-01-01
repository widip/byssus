"""core/fields, granted/real_numbers and the theories on them: every law and every theorem, on real fields and numbers, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_reals.py

Fractions are exact. With exp and log, two numbers are the same if they differ in less than one part in 10^9."""
import fractions
import functools
import math
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
from theories import CASES                                                                          # noqa: E402

F = fractions.Fraction


def prime_field(p): return ('field', p)
RATIONAL = ('field', 0)
# what has the sums and products of a field: p for the numbers modulo p, and 0 for fractions. 6 and 9 give no field
KS = [RATIONAL, *map(prime_field, (2, 3, 7, 13, 6, 9))]
field = lambda k: k if k[1] in (0, 2, 3, 7, 13) else RATIONAL
ordered = lambda k: RATIONAL
def num(k, x): return x if k[1] == 0 else int(x) % k[1]


def turn(k, x):
    """1/x, and 0 for 0"""
    k = field(k); x = num(k, x)
    return 0 if x == 0 else 1 / F(x) if k[1] == 0 else pow(x, -1, k[1])


def with_(o, x, y):
    what, k = o
    return max(x, y) if what == 'max' else num(k, x + y) if what == 'sum' else num(k, x * y)


FIELDS = {'field': field, 'ordered': ordered, 'inverse.in': turn, 'order.in': lambda k: ('max', k), 'join.of': lambda o: o, 'sum.of': lambda k: ('sum', k), 'product.of': lambda k: ('product', k),
          'ring': lambda k: k, 'one.in': lambda k: k, 'turning': lambda o: o, 'with': with_, 'unit': lambda o: 0 if o[0] == 'sum' else 1, 'inverse': lambda o, x: num(o[1], -x),
          'when': lambda a, b, x, y: x if a == b else y}


def value(t, env, boxes):
    return env[t[1]] if t[0] == 'v' else boxes[t[0]](*(value(x, env, boxes) for x in t[1:]))


def names(t): return {t[1]} if t[0] == 'v' else set().union(*map(names, t[1:]))
def heads(t): return {x[1] for x in t[1:] if t[0] in ('field', 'ordered') and x[0] == 'v'} | set().union(*map(heads, t[1:])) if t[0] != 'v' else set()


def in_fields(sides, boxes=FIELDS):
    left, right = sides
    k = heads(left) | heads(right); assert len(k) <= 1
    which = 'ordered' in str(sides)
    for f in KS if k else [None]:
        for _ in range(400):
            real = RATIONAL if which or f is None else field(f)
            env = {v: num(real, random.choice((0, 1, F(random.randint(-9, 9), random.randint(1, 5))))) if real[1] == 0 else random.randrange(real[1]) for v in names(left) | names(right)}
            for v in k: env[v] = f
            if value(left, env, boxes) != value(right, env, boxes): return False
    return True


def test_fields():
    random.seed(1); laws = {n: s for n, s in CASES['core/fields'].equations.items() if n != 'join_twice'}
    assert len(laws) >= 30
    for n, s in laws.items(): assert in_fields(s), n


@pytest.mark.parametrize('law, box, wrong', [('inverse_mid', 'field', lambda k: k), ('inverse_one', 'when', lambda a, b, x, y: y), ('inverse_twice_in', 'inverse.in', lambda k, x: 1),
                                             ('product_greater', 'unit', lambda o: -3), ('square_positive', 'order.in', lambda k: ('product', k))])
def test_false_laws_of_fields(law, box, wrong):
    random.seed(2); boxes = {**FIELDS, box: wrong}
    if box == 'field': boxes['inverse.in'] = lambda k, x: next((b for b in range(k[1]) if b * x % k[1] == 1), 0) if k[1] else turn(k, x)
    def any_k(sides):                                                                               # with a field that is none, the numbers are those modulo 6 and 9
        for k in KS:
            for _ in range(300):
                env = {v: random.randrange(k[1]) if k[1] else F(random.randint(-9, 9), 2) for v in names(sides[0]) | names(sides[1])}
                for v in heads(sides[0]) | heads(sides[1]): env[v] = k
                if value(sides[0], env, boxes) != value(sides[1], env, boxes): return False
        return True
    assert not (any_k if box == 'field' else lambda s: in_fields(s, boxes))(CASES['core/fields'].equations[law])


# ------------------------------------------------------------ the real numbers
def log(x): return math.log(abs(x)) if x else 0.0                                                   # as in mathlib; nothing is said about it for x <= 0
def prime(n): return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
def primorial(n): return math.prod(p for p in range(2, n + 1) if prime(p))
def factor(n): return next((d for d in range(2, n + 1) if n % d == 0), 2)           # factor(1) is some prime
@functools.cache
def reciprocals(n): return sum(1 / p for p in range(2, n + 1) if prime(p))
@functools.cache
def spared(n): return math.prod(1 - 1 / p for p in range(2, n + 1) if prime(p))
def shrink(q): return sum(math.gcd(i, q) == 1 for i in range(1, q + 1)) / q * math.exp(1 / q)
REALS = {**FIELDS, 'reals': lambda: RATIONAL, 'inverse.in': lambda k, x: 1 / x if x else 0, 'r.exp': math.exp, 'r.log': log, 'real': lambda n: n, 'one': lambda: 1, 'two': lambda: 2, 'plus': lambda a, b: a + b,
         'product': lambda a, b: a * b, 'power': lambda a, b: a ** b, 'r.add': lambda a, b: a + b, 'r.mul': lambda a, b: a * b, 'r.max': max, 'r.neg': lambda a: -a, 'r.inv': lambda x: 1 / x if x else 0,
         'r.0': lambda: 0, 'r.1': lambda: 1, 'primorial': primorial, 'spare': lambda n: 4 ** n - primorial(n), 'factor': factor, 'theta': lambda n: sum(log(p) for p in range(2, n + 1) if prime(p)), 'most': max,
         'counted': lambda n: 1 + sum(map(prime, range(n + 1))), 'inverses': lambda n: primorial(n) + sum(primorial(n) // p for p in range(2, n + 1) if prime(p)), 'ratio': lambda a, b: a / b,
         'totient': lambda n: sum(math.gcd(i, n) == 1 for i in range(1, n + 1)), 'at': lambda f, n: f(n), 'last': lambda f, v: 1, 'gcd': math.gcd, 'mers': lambda n: 2 ** n - 1,
         'over_primes': lambda n: 1 + reciprocals(n), 'reaching': lambda c: {1: 1, 2: 5, 3: 277}[c], 'spared': spared, 'weighed': lambda n: spared(n) * math.exp(1 + reciprocals(n)),
         'shrink': shrink, 'passing': lambda q: shrink(q) if prime(q) else 1, 'high_place': lambda c: 4 ** 4 ** c, 'below_e': lambda: lambda n: max(spared(n) * math.exp(1 + reciprocals(n)), math.e)}
OF_NUMBERS = {'real', 'plus', 'product', 'power', 'primorial', 'spare', 'factor', 'theta', 'most', 'counted', 'inverses', 'ratio', 'over_primes', 'reaching', 'totient', 'gcd', 'mers', 'high_place', 'spared', 'weighed', 'shrink', 'passing'}


def whole(t, inside=False):
    """the inputs that are numbers 1, 2, 3 ..."""
    if t[0] == 'v': return {t[1]} if inside else set()
    if t[0] == 'at': return whole(t[2], True)
    return set().union(*(whole(x, t[0] in OF_NUMBERS or inside and t[0] == 'when') for x in t[1:]))


def in_reals(sides, boxes=REALS):
    left, right = sides; n = whole(left) | whole(right); most = 3 if 'reaching' in str(sides) else 1 if "'high_place'" in str(sides) else 7
    for _ in range(300):
        env = {v: random.randint(1, most) if v in n else random.choice((0, 1, random.uniform(-4, 4), random.uniform(-4, 4))) for v in names(left) | names(right)}
        a, b = value(left, env, boxes), value(right, env, boxes)
        if a != b and (isinstance(a, tuple) or not math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9)): return False
    return True


@pytest.mark.parametrize('theory', [t for t in ('numbers/reals', 'primes/logarithms', 'primes/in_real_numbers') if os.path.isdir(os.path.join(ROOT, t))])
def test_reals(theory):
    random.seed(theory); own = ''
    for part in ('given', 'says'):
        with open(os.path.join(ROOT, theory, part + '.chyp')) as f: own += f.read()
    laws = {n: s for n, s in CASES[theory].equations.items() if f'\nrule {n} :' in own}
    assert len(laws) >= 4
    for n, s in laws.items(): assert in_reals(s), n


def test_mertens():
    """the granted theorem for all n up to 200,000, and what follows from it; and that a bound a little sharper is false"""
    import chyp.parser
    rules = chyp.parser.parse('import granted.mertens\n', os.path.join(ROOT, 'x.chyp')).rules
    from theories import terms                                                                      # noqa: E402
    for name in ('mertens_low', 'mertens_high'): assert in_reals((terms(rules[name].lhs)[0], terms(rules[name].rhs)[0])), name
    end, total, left = 200000, 0, 1
    small = bytearray([1]) * (end + 1); least = most = None
    for n in range(2, end + 1):
        if small[n]:
            small[n * n::n] = bytes(len(range(n * n, end + 1, n))); total += 1 / n; left *= 1 - 1 / n
        rest = total - math.log(math.log(n)); least, most = min(rest, least or rest), max(most or rest, rest)
        assert 0 <= rest <= 1 and left * math.log(n) <= 1
    assert .2615 < least < .262 and .866 < most < .867
    own = ''
    for part in ('given', 'says'):
        with open(os.path.join(ROOT, 'primes', 'mertens', part + '.chyp')) as f: own += f.read()
    laws = {n: s for n, s in CASES['primes/mertens'].equations.items() if f'\nrule {n} :' in own}
    assert len(laws) >= 60
    for n, s in laws.items(): assert in_reals(s), n
    for n, box, wrong in (('few_are_left', 'spared', lambda n: 2 * spared(n)), ('up_to_squares', 'over_primes', lambda n: n), ('no_bound_at', 'over_primes', lambda n: 1)):
        assert not in_reals(CASES['primes/mertens'].equations[n], {**REALS, box: wrong}), n


def test_what_is_granted():
    import chyp.parser
    state = chyp.parser.parse('import granted.real_numbers\n', os.path.join(ROOT, 'x.chyp'))
    random.seed(3); said = [n for n in ('exp_zero', 'exp_add', 'exp_max', 'exp_above', 'log_exp', 'exp_log', 'real_one', 'real_plus', 'real_product', 'real_least', 'real_power')]
    with open(os.path.join(ROOT, 'granted', 'real_numbers.chyp')) as f: text = f.read()
    assert all(f'\nrule {n} :' in text and n in state.rules for n in said)
    def graph(g, given, boxes):
        val, todo = dict(zip(g.inputs(), given)), list(g.edges())
        while todo:
            e = next(e for e in todo if all(v in val for v in g.edge_data(e).s)); todo.remove(e); d = g.edge_data(e)
            if d.value == 'copy': val.update(dict.fromkeys(d.t, val[d.s[0]]))
            elif d.value != 'del': val[d.t[0]] = boxes[d.value](*(val[v] for v in d.s))
        return val[g.outputs()[0]]
    def right(n, boxes=REALS):
        r = state.rules[n]
        for _ in range(300):
            given = [random.randint(1, 7) if n.startswith('real') else random.uniform(-4, 4) for _ in r.lhs.inputs()]
            if not math.isclose(graph(r.lhs, given, boxes), graph(r.rhs, given, boxes), rel_tol=1e-9, abs_tol=1e-9): return False
        return True
    for n in said: assert right(n), n
    for n, box, wrong in (('exp_log', 'r.max', lambda a, b: b), ('exp_add', 'r.exp', lambda x: 2 + x), ('exp_above', 'r.exp', lambda x: 1.5 ** x), ('real_power', 'r.log', lambda x: x - 1)):
        assert not right(n, {**REALS, box: wrong}), n
