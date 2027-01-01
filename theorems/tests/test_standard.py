"""standard/, core/commutative_rings and logic/conditions: every law and every theorem, with the granted theorems they name, on real rings, groups, modules, matrices, polynomials and sums,
and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_standard.py

Each theory has a model: a function that picks one world (a ring, a group, ...) and gives what every box is, and from what values the variables are taken, by the place where they stand."""
import fractions
import itertools
import math
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'tools'), os.path.join(ROOT, 'tests')]
import test_subgroups as G                                                                          # noqa: E402
from theories import CASES                                                                          # noqa: E402

pick = random.choice
small = lambda n=5: (lambda: random.randrange(n))


class Op:
    """an operation with a unit, and with an inverse if it is a group"""
    def __init__(s, name, f, unit, some, inverse=None, turns=True): s.name, s.f, s.unit, s.some, s.inverse, s.turns = name, f, unit, some, inverse, turns
    def __call__(s, x, y): return s.f(x, y)


class Ring:
    def __init__(s, name, add, mul, zero, one, neg, some, turns=True, star=lambda x: x, reals=(1, 2)):
        s.name, s.some, s.turns, s.star, s.zero, s.one, s.reals = name, some, turns, star, zero, one, reals
        s.sum = Op(name + '+', add, zero, some, neg); s.product = Op(name + '*', mul, one, some, None, turns)


class Row:
    """a sequence, or a function of whole numbers. Two are the same if they agree at the first places"""
    def __init__(s, f): s.f = f
    def __call__(s, i): return s.f(i)
    def __eq__(s, o): return all(s(i) == o(i) for i in range(9))


def row(some):
    v = [some() for _ in range(7)]
    return Row(lambda i: v[i * i % 7 if i > 6 else i])


def mostly():
    """0 everywhere, or at most places"""
    v = [pick([0, 0, 0, 1]) for _ in range(40)] if random.random() < .5 else [0] * 40
    return Row(lambda i: v[i % 40])


INT = Ring('Z', lambda x, y: x + y, lambda x, y: x * y, 0, 1, lambda x: -x, lambda: random.randrange(-4, 5))
def mod(n): return Ring(f'Z/{n}', lambda x, y: (x + y) % n, lambda x, y: x * y % n, 0, 1 % n, lambda x: -x % n, small(n))


def times9(x, y): return (x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3
def matrices(name, n, add, mul, zero, one, neg, star, entry):
    """the square matrices with two rows, and the conjugate transpose"""
    m = lambda f: tuple(f(i, j) for i in (0, 1) for j in (0, 1))
    return Ring(name, lambda x, y: m(lambda i, j: add(x[2 * i + j], y[2 * i + j])), lambda x, y: m(lambda i, j: add(mul(x[2 * i], y[j]), mul(x[2 * i + 1], y[2 + j]))), m(lambda i, j: zero),
                m(lambda i, j: one if i == j else zero), lambda x: tuple(map(neg, x)), lambda: m(lambda i, j: entry()), False, lambda x: m(lambda i, j: star(x[2 * j + i])))


BITS = matrices('M2(F2)', 2, lambda a, b: a ^ b, lambda a, b: a & b, 0, 1, lambda a: a, lambda a: a, small(2))
NINE = matrices('M2(F9)', 9, lambda a, b: ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3), times9, (0, 0), (1, 0), lambda a: (-a[0] % 3, -a[1] % 3), lambda a: (a[0], -a[1] % 3), lambda: (random.randrange(3), random.randrange(3)))
TURNING = [INT, *map(mod, (2, 3, 4, 6, 7))]
RINGS = TURNING + [BITS]
WORDS = Op('words', lambda x, y: x + y, '', lambda: ''.join(pick('ab') for _ in range(random.randrange(3))), None, False)
MOST = Op('most', max, 0, small())
commuting = lambda r: r if r.turns else INT
holding = lambda a, b, x, y: x if a == b else y


def folded(k, u, f, n):
    for i in range(n): u = k(u, f(i))
    return u


BASE = {'when': holding, 'with': lambda k, x, y: k(x, y), 'unit': lambda k: k.unit, 'inverse': lambda k, x: k.inverse(x), 'sum.of': lambda r: r.sum, 'product.of': lambda r: r.product, 'ring': lambda r: r, 'one.in': lambda r: r, 'full': lambda k: k,
        'turning': lambda k: k if k.turns else INT.sum, 'grouped': lambda k: k, 'commuting': commuting, 'holds': lambda: True, 'fails': lambda: False, 'yes': lambda: True, 'fold': folded, 'at': lambda f, i: f(i), 'none': lambda: 0, 'next': lambda n: n + 1,
        'choice': lambda a, x, y: x if a else y, 'reached': lambda m, n: m < n, 'as.number': lambda n: n, 'flat': lambda x: Row(lambda i: x), 'one': lambda: 1, 'plus': lambda x, y: x + y, 'product': lambda x, y: x * y, 'power': lambda x, n: x ** min(n, 400),
        'two.of': lambda k, x, y: BASE['turning'](k)(x, y),
        'q.add': lambda r, x, y: commuting(r).sum(x, y), 'q.mul': lambda r, x, y: commuting(r).product(x, y), 'q.neg': lambda r, x: commuting(r).sum.inverse(x), 'q.0': lambda r: commuting(r).zero, 'q.1': lambda r: commuting(r).one,
        'spike': lambda u, j, c: Row(lambda i: c if i == j else u), 'heaped': lambda u, j, c: Row(lambda i: c if j < i else u), 'folds': lambda k, u, f: Row(lambda n: folded(k, u, f, n)), 'follows': lambda k, f, g, i: f(i + 1) == k(f(i), g(i))}


# ---------------------------------------------------------------- a model gives (boxes, kinds, what the other variables are)
def rings():
    r = pick(RINGS)
    return {}, {}, commuting(r).some, r


def conditions(): return {}, {}, small(2), None


def group_inverse():
    k = pick([mod(n).product for n in (4, 6, 8, 12)] + [BITS.product])
    def endo(k, c):
        if k is INT.sum: return lambda x: c * x
        n = int(k.name[2:-1])
        # powers; and for 6 and 12 also the map that forgets all but the rest by 3
        return (lambda x: next(y for y in range(n) if y % (n // 3) == 1 and y % 3 == x % 3)) if c == 0 and n % 3 == 0 else (lambda x: x ** max(c, 1) % n)
    b = {'endo': endo, 'send': lambda f, x: f(x)}
    ints = k is BITS.product
    return b, {'endo1': small(4)}, (lambda: pick([k.some(), k.unit])) if not ints else (lambda: pick([0, 0, 1])), k


def own_inverse():
    k = pick([BITS.product, mod(6).product])
    return {}, {}, k.some, k


UNITARY = [x for x in (tuple(t) for t in itertools.product([(a, b) for a in range(3) for b in range(3)], repeat=4)) if NINE.product(NINE.star(x), x) == NINE.one]


def cayley(law=''):
    r = pick([NINE, NINE, INT, mod(5)]) if 'matrices.over' not in law else NINE
    u = pick(UNITARY); y = NINE.sum(u, NINE.sum.inverse(NINE.one)); m = pick([1, 2]); back = NINE.star(u)
    y = y if m == 1 else NINE.sum.inverse(y)
    st = lambda r: r
    real = lambda r, c: r.zero if type(c) is tuple else tuple((c % 3, 0) if i in (0, 3) else (0, 0) for i in range(4)) if r is NINE else c if r is INT else c % 5
    b = {'starred': st, 'matrices.over': lambda r: NINE, 'star.of': lambda r, x: r.star(x), 'real.in': real, 's.add': lambda r, x, y: r.sum(x, y), 's.mul': lambda r, x, y: r.product(x, y), 's.neg': lambda r, x: r.sum.inverse(x), 's.one': lambda r: r.one}
    return b, {'real.in1': lambda: pick([m, m, m, 0, y])}, (lambda: pick([y, y, u, back, r.some()])) if r is NINE else r.some, r


def spikes():
    k = pick([INT.sum, WORDS, MOST, BITS.product])
    return {}, {'spike1': small(), 'heaped1': small(), 'at1': small(), 'fold3': small(), 'next0': small(), 'reached0': small(), 'reached1': small(), 'follows3': small(), 'plus0': small(), 'plus1': small(), 'at0': lambda: row(k.some)}, k.some, k


def columns():
    k = pick([INT.sum, WORDS, MOST, BITS.product])
    def boxes(k, t, h, c, s, l): return Row(lambda i: folded(k, k.unit, lambda j: c(i) if j == l and t(i) == s else k.unit, h(i)))
    def tall(k, t, h, c, s, l): return Row(lambda i: c(i) if t(i) == s and l < h(i) else k.unit)
    kinds = {}
    for b in ('box.sums', 'tall.columns'): kinds.update({b + '1': lambda: row(small(2)), b + '2': lambda: row(small(4)), b + '3': lambda: row(k.some), b + '4': small(2), b + '5': small(3)})
    return {'box.sums': boxes, 'tall.columns': tall}, {**kinds, 'at1': small(), 'fold3': small(8), 'reached0': small(), 'reached1': small()}, small(), k


def shifts():
    r = pick(RINGS)
    shift = lambda r, i, w: Row(lambda m: Row(lambda b: w(b) if m == b + i else r.zero))
    terms = lambda r, a, b, m, c: Row(lambda n: r.product(a(m)(n), b(n)(c)))
    b = {'shift': shift, 'entry.terms': terms, 'entry': lambda r, n, a, b, m, c: folded(r.sum, r.zero, terms(r, a, b, m, c), n), 'cut.weights': lambda r, n, w, v, j: Row(lambda c: r.product(w(c + j), v(c)) if c + j < n else r.zero),
         'stepping': lambda: None, 'loops': lambda s, x: Row(lambda n: x + n), 'past': lambda f, y: Row(lambda n: f(y + n)), 'goes': lambda s, f, i: f(i + 1) == f(i) + 1}
    w = lambda: row(r.some); square = lambda: row(lambda: row(r.some))
    return b, {'shift2': w, 'cut.weights2': w, 'cut.weights3': w, 'entry.terms1': square, 'entry.terms2': square, 'entry1': small(8), 'cut.weights1': small(8), 'at1': small(6), 'spike2': r.some, 'choice1': r.some}, small(4), r


def distinct_powers():
    r = pick([mod(n) for n in (2, 3, 5, 7, 9, 15, 6)])
    prime = lambda r: r if r.name in ('Z/2', 'Z/3', 'Z/5', 'Z/7') else FIVE
    power = lambda k, x, n: folded(k, x, lambda i: x, n - 1)
    n = lambda: random.randrange(1, 5)
    def turn(r, x): return next((y for y in range(7) if r.product(x, y) == 1), 0)
    e = lambda: pick([r.one, r.some(), r.some()])
    kinds = {'power0': n, 'power1': n, 'last0': mostly, 'at0': mostly, 'pow.of2': n, 'q.pow2': n, 'plus0': n, 'plus1': n, 'product0': n, 'product1': n, 'factorial0': n, 'fact.over0': n, 'fact.over1': n, 'fact.over.same0': n}
    b = {'last': lambda f, v: next((i for i in range(1, 60) if f(i) == v and f(i + 1) != v), 1), 'pow.of': power, 'q.pow': lambda r, x, n: power(commuting(r).product, x, n), 'field': prime, 'inverse.in': turn, 'factorial': math.factorial, 'fact.over': lambda m, e: math.factorial(m + e) // m, 'fact.over.same': lambda m: math.factorial(m - 1)}
    return b, kinds, e, r


def powers_of_an_operation():
    b, k, e, r = distinct_powers(); k_ = pick([r.product, r.sum, BITS.product, WORDS, NULL])
    return {**b, 'full': lambda k: FIVE.product if k is NULL else k}, k, k_.some, k_
def powers_that_turn():
    b, k, e, r = distinct_powers(); return b, k, r.some, r.product
def powers_in_a_field():
    b, k, e, r = distinct_powers(); f = b['field'](r); return b, k, f.some, r
FIVE = mod(5)
NULL = Op('always 0', lambda x, y: 0, 1, small(5))                                     # it has no unit, so full makes another one of it


def polynomials(n, base):
    """over the numbers modulo base, in n variables: the pairs (exponents, coefficient) that are not 0"""
    clean = lambda d: tuple(sorted((e, c % base) for e, c in d.items() if c % base))
    def add(p, q):
        d = dict(p)
        for e, c in q: d[e] = d.get(e, 0) + c
        return clean(d)
    def mul(p, q):
        d = {}
        for (e, c), (f, a) in itertools.product(p, q): g = tuple(map(sum, zip(e, f))); d[g] = d.get(g, 0) + a * c
        return clean(d)
    some = lambda: clean({tuple(random.randrange(4) for _ in range(n)): random.randrange(base) for _ in range(4)})
    return Ring(f'P{n}/{base}', add, mul, (), (((0,) * n, 1),), lambda p: clean({e: -c for e, c in p}), some)
def degree(p): return max((e[0] for e, _ in p), default=0)


MANY = [(n, b, polynomials(n, b)) for n in (1, 2, 3) for b in (3, 4, 7)]


def euler():
    q = pick(MANY)
    part = lambda q, n, p: tuple((e, c) for e, c in p if sum(e) == n)
    var = lambda q, j: ((tuple(int(i == j) for i in range(q[0])), 1),) if j < q[0] else ()
    def slope(q, j, p): return () if j >= q[0] else tuple(sorted((tuple(x - (i == j) for i, x in enumerate(e)), c * e[j] % q[1]) for e, c in p if c * e[j] % q[1]))
    b = {'polys': lambda q: q[2], 'variables': lambda q: q[0], 'part.in': part, 'variable': var, 'slope': slope, 'slopes': lambda q, p: Row(lambda j: q[2].product(var(q, j), slope(q, j, p))),
         'slopes.by.degree': lambda q, n, p: Row(lambda j: q[2].product(var(q, j), part(q, n, slope(q, j, p))))}
    return b, {'part.in1': small(6), 'slopes.by.degree1': small(6), 'next0': small(6), 'slope1': small(4), 'variable1': small(4), 'at1': small(4)}, q[2].some, q


POLYS = {n: polynomials(1, n) for n in (2, 3, 4, 6, 7)}


def linear_factors():
    r = pick([mod(n) for n in POLYS]); n = int(r.name[2:]); P = POLYS[n]
    def value(x): return lambda p: sum(c * x ** e[0] for e, c in p) % n
    const = lambda c: (((0,), c),) if c else ()
    X = (((1,), 1),)
    class Map:
        def __init__(s, f): s.f = f
        source, target = P.product, r.product
    def flat(m): return Map(lambda f: Row(lambda i: m.f(f(i))))
    b = {'polys.in': lambda r: P, 'valuing': lambda r, x: Map(value(x)), 'the.x': lambda r: X, 'const.in': lambda r, c: const(c), 'send': lambda m, x: m.f(x), 'source': lambda m: m.source, 'target': lambda m: m.target, 'flat': flat,
         'linear.factors': lambda r, f: Row(lambda i: P.sum(X, const(-f(i) % n))), 'differences': lambda r, x, f: Row(lambda i: (x - f(i)) % n)}
    return b, {'linear.factors1': lambda: row(r.some), 'differences2': lambda: row(r.some), 'at1': small(), 'fold3': small(), 'send1': P.some, 'with1': P.some, 'with2': P.some, 'inverse1': P.some}, r.some, r


def inverse_trace():
    r = pick([mod(2), mod(3), mod(5), mod(9), INT]); d = random.randrange(3); m = d + 1; n = None if r is INT else int(r.name[2:])
    red = lambda x: x if n is None else x % n
    def det(A, add=lambda x, y: x + y, mul=lambda x, y: x * y, zero=0, one=1, neg=lambda x: -x):
        out = zero
        for s in itertools.permutations(range(len(A))):
            t = one
            for i, j in enumerate(s): t = mul(t, A[i][j])
            if sum(a > b for a, b in itertools.combinations(s, 2)) % 2: t = neg(t)
            out = add(out, t)
        return out
    def times(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, c in enumerate(q): out[i + j] += a * c
        return out
    plus = lambda p, q: [a + c for a, c in itertools.zip_longest(p, q, fillvalue=0)]
    def char(r, d, A, k):
        p = det([[[-x, 1] if i == j else [-x] for j, x in enumerate(w)] for i, w in enumerate(A)], plus, times, [0], [1], lambda p: [-x for x in p])
        return red(p[k]) if k < len(p) else 0
    def turn(x): return next((y for y in ((1, -1) if n is None else range(n)) if red(x * y) == red(1)), None)
    one = tuple(tuple(int(i == j) for j in range(m)) for i in range(m))
    good = lambda r, d, A: A if turn(det(A)) is not None else one
    def back(r, d, A):
        t = turn(det(A)); minor = lambda i, j: [[x for c, x in enumerate(w) if c != j] for a, w in enumerate(A) if a != i]
        return tuple(tuple(red(t * (-1) ** (i + j) * det(minor(j, i))) for j in range(m)) for i in range(m))
    def some():
        while True:
            A = tuple(tuple(random.randrange(-2, 3) if n is None else random.randrange(n) for _ in range(m)) for _ in range(m))
            if random.random() < .2 or turn(det(A)) is not None: return A
    b = {'char.at': char, 'trace.of': lambda r, d, A: red(sum(A[i][i] for i in range(m))), 'det.of': lambda r, d, A: red(det(A)), 'invertible': good, 'turned.back': back, 'sign.of': lambda r, d: red((-1) ** (d + 1))}
    A = some(); use = lambda: A
    return b, {**{x: use for x in ('char.at2', 'trace.of2', 'det.of2', 'invertible2')}, **{x + '1': lambda: d for x in ('char.at', 'trace.of', 'det.of', 'invertible', 'turned.back', 'sign.of')}, 'char.at3': small(4)}, r.some, r


def kernels():
    sub = lambda k, s: s if G.is_subgroup(k, s) else frozenset(G.N)
    unit = lambda a, b: (a, b, (0,) * 24)
    fitted = lambda c, d: d if G.is_map(d) and d[0] == c[1] else unit(c[1], c[1])
    def after(c, d): c = G.between(c); d = fitted(c, d); return (c[0], d[1], tuple(d[2][x] for x in c[2]))
    size = lambda k, s: len(sub(k, s))
    tally = Op('tally', lambda x, y: x * y, 1, small())
    b = {**{x: G.BOXES[x] for x in ('send', 'source', 'target', 'between', 'kernel', 'image.of')}, 'tally': lambda: tally, 'fitted.map': lambda c, d: fitted(G.between(c), d), 'after.map': after,
         'pulled': lambda c, s: frozenset(x for x in G.N if c[2][x] in sub(c[1], s)), 'pushed': lambda c, s: frozenset(c[2][x] for x in sub(c[0], s)), 'meet.sub': lambda k, s, t: sub(k, s) & sub(k, t), 'join.sub': lambda k, s, t: G.made(k, sub(k, s) | sub(k, t)),
         'size.sub': size, 'index.sub': lambda k, s: 24 // size(k, s), 'rel.index': lambda k, s, t: len(sub(k, t)) // len(sub(k, s) & sub(k, t))}
    some = lambda: pick(G.MAPS + G.NO_MAPS); S = lambda: pick(G.SETS)
    return b, {'between0': some, 'fitted.map0': some, 'fitted.map1': some, 'after.map0': some, 'after.map1': some, 'pulled1': S, 'pushed1': S, 'rel.index2': S, 'join.sub1': S, 'meet.sub2': S}, small(24), None


def locally_constant():
    """Z/n for an n with three primes, where every function of the primes is locally constant, and Z, where only the constant ones are; 2, 3 and 5 stand for all primes there"""
    n = pick([30, 60, 90, 0]); A = mod(n) if n else INT
    primes = (2, 3, 5); part = lambda p: max(primes[p] ** k for k in range(4) if n % primes[p] ** k == 0) if n else 0
    germ = lambda a, p, x: x % part(p) if n else x
    still = lambda a, f: f if n or len(set(f)) == 1 else (0, 0, 0)
    regular = lambda a, s: tuple(germ(a, p, s[p]) for p in range(3)) if n else still(a, s)
    def whole(a, s): return next(x for x in range(n) if all(x % part(p) == s[p] for p in range(3))) if n else s[0]
    def sect(a, f): return tuple(germ(a, p, a.sum(0, f[p])) for p in range(3))
    b = {'stalk': lambda a, p: mod(part(p)) if n else INT, 'germ': germ, 'regular': regular, 'sect.at': lambda a, s, p: s[p], 'global.of': whole, 'where.germs': lambda a, x, y: next((p for p in range(3) if germ(a, p, x) != germ(a, p, y)), 0),
         'base.of': lambda a: INT, 'scalar.in': lambda a, x: a.sum(0, x), 'unchanging': still, 'as.section': sect, 'element.of': lambda a, f: whole(a, regular(a, sect(a, still(a, f)))),
         'at.prime': lambda f, p: f[p], 'point.sum': lambda a, f, g: tuple(map(sum, zip(f, g))), 'point.product': lambda a, f, g: tuple(map(math.prod, zip(f, g)))}
    c = INT.some()
    f = lambda: pick([(c, c, c), (INT.some(),) * 3, tuple(INT.some() for _ in range(3))])
    kinds = {x: f for x in ('unchanging1', 'as.section1', 'element.of1', 'at.prime0', 'regular1', 'point.sum1', 'point.sum2', 'point.product1', 'point.product2')}
    return b, {**kinds, **{x: small(3) for x in ('germ1', 'stalk1', 'sect.at2', 'at.prime1')}, 'scalar.in1': INT.some}, A.some, A


PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
RATIOS = Op('ratios', lambda x, y: x * y, fractions.Fraction(1), lambda: fractions.Fraction(random.randrange(1, 13), random.randrange(1, 13)), lambda x: 1 / x)
MOVING = Op('moving', lambda x, y: G.MOVING[x][y], 0, small(24), lambda x: G.inverse(G.MOVING, x), False)


def positive_rationals():
    def send(c, x):
        k, to = c; out = k.unit
        for p in PRIMES:
            for part, turn in ((x.numerator, False), (x.denominator, True)):
                while part % p == 0: part //= p; out = k(out, k.inverse(to[PRIMES.index(p)]) if turn else to[PRIMES.index(p)])
        return out
    def target():
        if random.random() < .5: g = random.randrange(24); k = MOVING; v = lambda: pick([0, g, G.inverse(G.MOVING, g)])   # images that commute with each other
        else: n = pick([2, 3, 12]); k = mod(n).sum; v = small(n)
        return k, tuple(pick([k.unit, k.unit, v()]) if random.random() < .5 else k.unit for _ in PRIMES)
    def leading(f, v):
        if f(1) != v: return 0, 1
        return next(((i, a) for a in range(1, 13) for i, p in enumerate(PRIMES[:6]) if f(a) == v and f(p * a) != v), (0, 1))
    values = lambda c: Row(lambda n: send(c, fractions.Fraction(n)))
    b = {'ratios': lambda: RATIOS, 'num': fractions.Fraction, 'from.ratios': lambda c: c, 'between': lambda c: c, 'source': lambda c: RATIOS, 'target': lambda c: c[0], 'send': send, 'one.at': lambda c: c[0].unit, 'values.of': values, 'factor': lambda n: PRIMES[n % 12],
         'lead.of': lambda f, v: leading(f, v)[0], 'left.over': lambda f, v: leading(f, v)[1], 'last': lambda f, v: next((i for i in range(1, 40) if f(i) == v and f(i + 1) != v), 1), 'first.prime': lambda c: PRIMES[leading(values(c), c[0].unit)[0]]}
    n = lambda: random.randrange(1, 13); c = target()
    return b, {'num0': n, 'at1': n, 'power0': n, 'power1': n, 'plus0': n, 'plus1': n, 'product0': n, 'product1': n, 'at0': mostly, 'with1': RATIOS.some, 'with2': RATIOS.some, 'inverse1': RATIOS.some, 'send1': RATIOS.some}, small(2), c


def positive_rationals_unit():
    b, k, e, c = positive_rationals(); return b, {**k, 'with2': c[0].some}, e, c


def gauss(x, y): return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]
SCALARS = Op('Z[i]', gauss, (1, 0), None)
bent = lambda x: (x[0], -x[1])


def denominators():
    """the modules Z[i]/n, with multiples of d as a submodule; the denominators are the products of two numbers; and b(x, y) = c x y or c x* y"""
    less = lambda n, x: (x[0] % n, x[1] % n)
    act = lambda m, c, x: less(m, gauss(c, x))
    inside = lambda m, p, x: m % p != 0 or x[0] % p == x[1] % p == 0
    def named(m, d, n):
        out = (1, 0)
        for g, k in zip(d, n):
            for _ in range(k): out = gauss(out, g)
        return out
    def clear(m, d, p, x): return next(((i, j) for i in range(5) for j in range(3) if inside(m, p, act(m, named(m, d, (i, j)), x))), (0, 0))
    cleared = lambda m, d, p, x: inside(m, p, act(m, named(m, d, clear(m, d, p, x)), x))
    M = [2, 4, 6, 12, 9]; D = [((1, 1), (3, 0)), ((2, 0), (3, 0)), ((3, 0), (1, 0)), ((1, 0), (1, 0))]
    a, t = pick([2, 4, 12]), pick([2, 4, 6, 12]); factor = pick([c for c in range(1, 13) if c * a % t == 0]); turned = pick([True, False])
    left = lambda b, r: bent(r) if b[3] else r
    b = {'scalars.of': lambda m: SCALARS, 'within': inside, 'act.on': act, 'denominator.of': named, 'both.names': lambda m, d, i, j: (i[0] + j[0], i[1] + j[1]), 'clearing': clear, 'cleared': cleared, 'left.module': lambda b: b[0], 'right.module': lambda b: b[0], 'to.module': lambda b: b[1],
         'left.scalar': left, 'right.scalar': lambda b, s: s, 'paired.by': lambda b, x, y: less(b[1], gauss((b[2], 0), gauss(left(b, x), y)))}
    m = pick(M); d = pick(D); D_ = lambda: d if random.random() < .9 else pick(D)
    B = (a, t, factor, turned); kinds = {}
    for x in ('act.on', 'within', 'cleared', 'clearing', 'denominator.of', 'scalars.of', 'both.names'): kinds[x + '0'] = lambda: m
    for x in ('cleared1', 'clearing1', 'denominator.of1', 'both.names1'): kinds[x] = D_
    for x in ('cleared2', 'clearing2', 'within1'): kinds[x] = lambda: pick([1, 2, 3, 4, 5])
    name = lambda: (pick([0, 0, 1, 2, 3, 4]), pick([0, 0, 1])); kinds.update({'denominator.of2': name, 'both.names2': name, 'both.names3': name})
    kinds.update({x: lambda: pick([named(m, d, name()), (1, 0), (2, 1)]) for x in ('act.on1', 'left.scalar1', 'right.scalar1')})
    kinds.update({x + '0': lambda: B for x in ('paired.by', 'left.module', 'right.module', 'to.module', 'left.scalar', 'right.scalar')})
    kinds['with1'] = lambda: pick([(1, 0), (0, 1), (-1, 0), (0, -1), (1, 0), (1, 1), (3, 0)])
    return b, kinds, lambda: less(a if 'B' in CURRENT else m, (random.randrange(12), random.randrange(12))), None
CURRENT = set()


COMPLEX3 = lambda: tuple((random.randrange(-3, 4), random.randrange(-3, 4)) for _ in range(3))
ROUNDS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
THREE = list(itertools.permutations(range(3)))


def distance():
    """C^3 with weights, and the vectors that a group moves a vector to: turns by i, or changes of places"""
    add = lambda x, y: (x[0] + y[0], x[1] + y[1])
    inner = lambda v, x, y: tuple(map(sum, zip(*(gauss((w * a[0], w * a[1]), bent(b)) for w, a, b in zip(v, x, y)))))
    V = Op('C3', lambda x, y: tuple(map(add, x, y)), ((0, 0),) * 3, COMPLEX3, lambda x: tuple((-a, -b) for a, b in x))
    turn = Op('Z/4', lambda x, y: (x + y) % 4, 0, small(4), lambda x: -x % 4)
    move = Op('S3', lambda x, y: THREE.index(tuple(THREE[x][i] for i in THREE[y])), 0, small(6), lambda x: next(y for y in range(6) if tuple(THREE[x][i] for i in THREE[y]) == (0, 1, 2)), False)
    def at(f, a):
        g, v = f
        if g is turn: return tuple(gauss(ROUNDS[a * k % 4], z) for k, z in enumerate(v))
        return tuple(v[THREE[a].index(i)] for i in range(3))
    space = lambda f: (1, 2, 5) if f[0] is turn else (1, 1, 1)
    kernel = lambda f, x: inner(space(f), at(f, 0), at(f, x))
    minus = lambda v, x, y: V(x, V.inverse(y)); g = pick([turn, move]); F = (g, COMPLEX3())
    b = {'vectors.of': lambda v: V, 'inner.of': inner, 'length.squared': lambda v, x: inner(v, x, x)[0], 'minus.of': minus, 'family.at': at, 'family.kernel': kernel, 'family.group': lambda f: f[0], 'family.space': space, 'kernel.drop': lambda f, x: kernel(f, 0)[0] - kernel(f, x)[0],
         'r.add': lambda x, y: x + y, 'r.neg': lambda x: -x, 'r.max': max, 'r.0': lambda: 0, 'z.re': lambda x: x[0], 'z.add': add, 'z.neg': lambda x: (-x[0], -x[1]), 'z.0': lambda: (0, 0), 'z.conj': bent}
    w = pick([(1, 2, 5), (1, 1, 1), (0, 1, 1)])
    return b, {**{x + '0': lambda: w for x in ('vectors.of', 'inner.of', 'length.squared', 'minus.of')}, **{x + '0': lambda: F for x in ('family.at', 'family.kernel', 'family.group', 'family.space', 'kernel.drop')}, 'kernel.drop1': g.some, 'family.kernel1': g.some, 'family.at1': g.some}, \
        (lambda: g.some()) if 'F' in CURRENT else COMPLEX3, None


class Table:
    """a function of a finite set"""
    def __init__(s, d): s.d = d
    def __call__(s, x): return s.d[x]
    def __eq__(s, o): return s.d == o.d


def plane(p):
    """the invertible matrices over Z/p with two rows, the subgroup that keeps the line of (1, 0), and the functions of the plane, which they move"""
    Z = list(itertools.product(range(p), repeat=2)); E = sorted((m for m in itertools.product(range(p), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % p), key=lambda m: m != (1, 0, 0, 1)); at = {m: i for i, m in enumerate(E)}
    mul = [[at[tuple((a[2 * i] * b[j] + a[2 * i + 1] * b[2 + j]) % p for i in (0, 1) for j in (0, 1))] for b in E] for a in E]
    return p, Z, E, mul, [w.index(0) for w in mul], frozenset(at[m] for m in E if m[2] == 0)
PLANES = [plane(2), plane(3)]


def coset_sum():
    p, Z, E, mul, inv, line = P = pick(PLANES); N = range(len(E)); op = Op('GL2', lambda x, y: mul[x][y], 0, lambda: pick(N), lambda x: inv[x], False)
    go = lambda g, z: tuple((E[g][2 * i] * z[0] + E[g][2 * i + 1] * z[1]) % p for i in (0, 1))
    moved = lambda v, g, y: tuple(y[Z.index(go(inv[g], z))] for z in Z)
    is_sub = lambda s: 0 in s and all(mul[a][b] in s for a in s for b in s)
    def cls(k, s, x): return min(mul[x][h] for h in s) if is_sub(s) else 0
    def rest(k, s, x): return mul[inv[cls(k, s, x)]][x]
    fixed = lambda v, s, y: y if all(moved(v, h, y) == y for h in (s if is_sub(s) else N)) else (0,) * len(Z)
    moving = lambda v, y: Table({g: moved(v, g, y) for g in N})
    cosets = lambda v, s, t: frozenset(cls(op, s, mul[mul[a][t]][b]) for a in s for b in s) if is_sub(s) else frozenset({0})
    added = Op('added', lambda x, y: tuple((a + b) % 7 for a, b in zip(x, y)), (0,) * len(Z), None)
    def total(k, s, f):
        out = k.unit
        for x in (sorted(s) if k.turns else ()): out = k(out, f(x))
        return out
    def clash(s, g): return next(((a, b) for a in sorted(s) for b in sorted(s) if a != b and g(a) == g(b)), (min(s), min(s)))
    chain = lambda f, g: Table({x: f(y) for x, y in g.d.items()})
    b = {'acting.group': lambda v: op, 'grouped': lambda k: k, 'class.of': cls, 'rest.of': rest, 'moved': moved, 'added': lambda v: added, 'fixed.by': fixed, 'moving': moving, 'cosets.of': cosets, 'hecke': lambda v, s, t, y: total(added, cosets(v, s, t), moving(v, fixed(v, s, y))),
         'normalised': lambda r, i: frozenset(z for z in Z if z[i] == 1), 'scale.by': lambda r, q, z: tuple(q * x % p for x in z), 'coordinate': lambda r, z, i: z[i], 'coset.choice': lambda v, s, u: Table({z: cls(op, s, g) for z, g in u.d.items()}), 'of.member': lambda f, x: f(x), 'chained.fn': chain,
         'sum.over': total, 'image.set': lambda s, g: frozenset(map(g, s)), 'first.clash': lambda s, g: clash(s, g)[0], 'second.clash': lambda s, g: clash(s, g)[1], 'apart.fn': lambda f, g: next((x for x in f.d if f(x) != g(x)), next(iter(f.d)))}
    good = random.random() < .7                                                                     # the matrices that send the line of (1, 0) to that of z
    u = Table({z: pick([g for g in N if not any(z) or (go(g, (1, 0))[0] * z[1] - go(g, (1, 0))[1] * z[0]) % p == 0]) if good else pick(N) for z in Z})
    J = line if good or random.random() < .5 else pick([frozenset({0}), frozenset(N), frozenset({0, 1}), frozenset({1})])
    y = tuple(random.randrange(7) for _ in Z)
    if random.random() < .8 and is_sub(J): y = total(added, J, moving(None, y))
    i = 1 if good else random.randrange(2); R = mod(p); g = lambda: pick([0, pick(N)])
    f = lambda: Table({z: pick(y) for z in Z})
    return b, {'class.of1': lambda: J, 'rest.of1': lambda: J, 'fixed.by1': lambda: J, 'cosets.of1': lambda: J, 'hecke1': lambda: J, 'coset.choice1': lambda: J, 'fixed.by2': lambda: y, 'hecke3': lambda: y, 'moving1': lambda: y, 'moved2': lambda: y, 'coset.choice2': lambda: u,
               'cosets.of2': lambda: pick([t for t in N if t not in line]), 'hecke2': lambda: pick([t for t in N if t not in line]), 'normalised1': lambda: i, 'coordinate2': lambda: i, 'scale.by1': small(p), 'scale.by2': lambda: pick(Z), 'coordinate1': lambda: pick(Z),
               'of.member1': (lambda: pick(N)) if 'moving' in CURRENT and 'chained.fn' not in CURRENT else (lambda: pick(Z)), 'moved1': g, 'class.of2': g, 'rest.of2': g, 'first.clash0': lambda: frozenset(random.sample(Z, 3)), 'second.clash0': lambda: frozenset(random.sample(Z, 3)), 'first.clash1': lambda: u, 'second.clash1': lambda: u,
               'sum.over1': lambda: frozenset(random.sample(Z, 3)), 'image.set0': lambda: frozenset(random.sample(Z, 3)), 'image.set1': lambda: u, 'chained.fn1': lambda: u, 'chained.fn0': lambda: moving(None, y), 'sum.over2': lambda: moving(None, y), 'sum.over0': lambda: added,
               'of.member0': lambda: u, 'apart.fn0': lambda: u, 'apart.fn1': lambda: pick([u, Table({z: pick(N) for z in Z})])}, R.some, R


MODELS = {'core/commutative_rings': rings, 'logic/conditions': conditions, 'standard/group_inverse': group_inverse, 'standard/cayley': cayley, 'standard/spikes': spikes, 'standard/columns': columns, 'standard/shifts': shifts, 'standard/distinct_powers': distinct_powers,
          'standard/euler_by_degree': euler, 'standard/linear_factors': linear_factors, 'standard/inverse_trace': inverse_trace, 'standard/kernels': kernels, 'standard/locally_constant': locally_constant, 'standard/positive_rationals': positive_rationals,
          'standard/denominators': denominators, 'standard/distance': distance, 'standard/coset_sum': coset_sum}
# these laws are about other values than the rest of their theory
OTHER = {'inverse_own': own_inverse, **dict.fromkeys(('pow_one', 'pow_plus', 'pow_product', 'pow_unit'), powers_of_an_operation), 'pow_both': powers_that_turn,
         **dict.fromkeys(('field_ask', 'field_powers', 'field_powers_self', 'powers_in_field', 'powers_in_field_self'), powers_in_a_field), 'one_left_at': positive_rationals_unit}
WORLD = {'ring', 'commuting', 'starred', 'sum.of', 'product.of', 'one.in', 'full', 'turning', 'grouped', 'polys', 'polys.in', 'acting.group', 'from.ratios', 'values.of', 'one.at', 'first.prime', 'field', 'base.of'}


def boxes_in(t): return set() if t[0] == 'v' else {t[0]}.union(*map(boxes_in, t[1:]))
def places(t, out):
    if t[0] == 'v': out.setdefault(t[1], []); return out
    for i, x in enumerate(t[1:]):
        out.setdefault(x[1], []).append(t[0] + str(i)) if x[0] == 'v' else places(x, out)
    return out


def value(t, env, boxes): return env[t[1]] if t[0] == 'v' else boxes[t[0]](*(value(x, env, boxes) for x in t[1:]))


def asked(t):
    """the conditions of "if A then if B then z = w, and w otherwise", and z and w"""
    out = []
    while t[0] == 'when': out.append((t[1], t[2])); t = t[3]
    return out, t


# the first thing that goes into these is the world: the ring, the operation, the representation, ...
FIRST = {'two.of', 'with', 'unit', 'inverse', 'fold', 'folds', 'follows', 'pow.of', 'moved', 'fixed.by', 'hecke', 'cosets.of', 'coset.choice', 'moving', 'added', 'normalised', 'scale.by', 'coordinate', 'variables', 'part.in', 'slope', 'slopes', 'slopes.by.degree', 'variable', 'box.sums', 'tall.columns', 'shift', 'entry',
         'entry.terms', 'cut.weights', 'endo', 'real.in', 'star.of', 'matrices.over', 'valuing', 'the.x', 'const.in', 'linear.factors', 'differences', 'char.at', 'trace.of', 'det.of', 'invertible', 'turned.back', 'sign.of', 'stalk', 'germ', 'regular', 'sect.at', 'global.of', 'where.germs', 'scalar.in', 'unchanging',
         'as.section', 'element.of', 'point.sum', 'point.product'}


def is_world(p): b = p[:-1]; return p[-1] == '0' and (b in WORLD or b in FIRST or b[:2] in ('q.', 's.'))


def holds(theory, law, sides, change=None, times=1500, met=None):
    """whether both sides are the same, in each of so many worlds; met gets for each world whether all the conditions hold there"""
    names = places(sides[1], places(sides[0], {})); inside = boxes_in(sides[0]) | boxes_in(sides[1])
    CURRENT.clear(); CURRENT.update(inside)
    if 'paired.by' in inside: CURRENT.add('B')
    if 'family.group' in inside or 'family.at' in inside: CURRENT.add('F')
    model = OTHER.get(law, MODELS[theory])
    for _ in range(times):
        boxes, kinds, other, world = model(' '.join(inside)) if model is cayley else model()
        boxes = {**BASE, **boxes, **(change or {})}; env = {}
        for v, ps in names.items():
            k = next((kinds[p] for p in ps if p in kinds), None)
            env[v] = k() if k else world if any(map(is_world, ps)) else other()
        if met is not None: met.append(all(value(a, env, boxes) == value(b, env, boxes) for a, b in asked(sides[0])[0]))
        elif not value(sides[0], env, boxes) == value(sides[1], env, boxes): return False
    return True


def laws(theory): return {n: s for n, s in CASES[theory].equations.items()}


def of_choice():
    with open(os.path.join(ROOT, 'granted', 'function_of_choice_core.chyp')) as f: return {w.split()[1] for w in f if w.startswith('rule ')}


@pytest.mark.parametrize('theory', MODELS)
def test_all_that_is_assumed_and_said(theory):
    random.seed(1); L = laws(theory); skip = of_choice(); assert L
    wrong = []
    for n, s in L.items():
        if n not in skip and not holds(theory, n, s, times=400): wrong.append(n)
    assert not wrong


def test_functions_of_a_choice():
    """f(if P then x else y) is the same for any f: here each box is a function of its own that no two arguments share"""
    names = of_choice(); found = {n: s for t in MODELS for n, s in laws(t).items() if n in names}
    assert set(found) == names
    random.seed(1)
    for n, (a, b) in found.items():
        boxes = {x: (lambda *v, x=x: (x, *v)) for x in boxes_in(a) | boxes_in(b)}; boxes['when'] = holding
        for _ in range(50):
            env = {v: random.randrange(3) for v in places(b, places(a, {}))}
            assert value(a, env, boxes) == value(b, env, boxes), n


@pytest.mark.parametrize('theory', MODELS)
def test_the_conditions_are_met(theory):
    """a law with a condition that is never met would pass for no reason"""
    random.seed(3); skip = of_choice(); empty = []
    for n, s in laws(theory).items():
        if s[0][0] == 'when' and n not in skip:
            met = []; holds(theory, n, s, times=3000, met=met)
            if sum(met) < 5: empty.append((n, sum(met)))
    assert not empty


# a law that is false, by a box that is a little wrong: the tests have to see it
FALSE = [('standard/denominators', 'travel', 'cleared', lambda m, d, p, x: m % p != 0 or x[0] % p == x[1] % p == 0),                                  # the submodule in place of its closure
         ('standard/distance', 'distance', 'kernel.drop', lambda f, x: 0), ('standard/distance', 'distance', 'inverse', lambda k, x: x),                # k(a b) in place of k(a^-1 b)
         ('standard/distance', 'distance', 'length.squared', lambda v, x: sum(w * a * a for w, (a, _) in zip(v, x))),                                   # without the imaginary parts
         ('standard/coset_sum', 'coset_sum', 'hecke', lambda v, s, t, y: y), ('standard/coset_sum', 'coset_sum', 'fixed.by', lambda v, s, y: tuple(range(len(y)))),   # a vector that J moves
         ('standard/coset_sum', 'class_moves', 'fixed.by', lambda v, s, y: y),
         ('standard/shifts', 'shifts_compose', 'cut.weights', lambda r, n, w, v, j: Row(lambda c: r.product(w(c + j), v(c)))),                             # without the cut at N
         ('standard/shifts', 'shifts_compose', 'plus', lambda x, y: x), ('standard/shifts', 'shifts_compose', 'cut.weights', lambda r, n, w, v, j: Row(lambda c: r.product(v(c), w(c + j)) if c + j < n else r.zero)),  # the order of the product
         ('standard/columns', 'columns_above', 'tall.columns', lambda k, t, h, c, s, l: Row(lambda i: c(i) if t(i) == s and l <= h(i) else k.unit)),
         ('standard/columns', 'columns_above', 'tall.columns', lambda k, t, h, c, s, l: Row(lambda i: c(i) if l < h(i) else k.unit)),
         ('standard/locally_constant', 'element_germ', 'unchanging', lambda a, f: f),                                                                    # a function that is not locally constant
         ('standard/locally_constant', 'element_sum', 'point.sum', lambda a, f, g: f), ('standard/locally_constant', 'element_product', 'point.product', lambda a, f, g: tuple(map(sum, zip(f, g)))),
         ('standard/locally_constant', 'element_only', 'where.germs', lambda a, x, y: 0),
         ('standard/kernels', 'kernels_multiply', 'meet.sub', lambda k, s, t: t), ('standard/kernels', 'cokernels_multiply', 'join.sub', lambda k, s, t: s), ('standard/kernels', 'cokernels_multiply', 'kernel', lambda c: frozenset({0})),
         ('standard/positive_rationals', 'positive_rationals', 'first.prime', lambda c: 2), ('standard/positive_rationals', 'primes_all', 'first.prime', lambda c: 3),
         ('standard/inverse_trace', 'inverse_trace', 'q.neg', lambda r, x: x), ('standard/inverse_trace', 'inverse_trace', 'turned.back', lambda r, d, A: A),
         ('standard/distinct_powers', 'powers_same', 'factorial', lambda n: n), ('standard/distinct_powers', 'power_back', 'factorial', lambda n: n), ('standard/distinct_powers', 'powers_in_field_self', 'factorial', lambda n: 1 if n < 4 else 12),
         ('standard/distinct_powers', 'field_ask', 'inverse.in', lambda r, x: 1),
         ('standard/euler_by_degree', 'euler_by_degree', 'next', lambda n: n), ('standard/euler_by_degree', 'euler_by_degree', 'variables', lambda q: q[0] - 1),
         ('standard/linear_factors', 'product_value', 'differences', lambda r, x, f: Row(lambda i: r.sum(x, f(i)))), ('standard/linear_factors', 'product_value', 'q.1', lambda r: r.zero),
         ('standard/spikes', 'spike_sum', 'reached', lambda m, n: m <= n),
         ('core/commutative_rings', 'q.mul_turn', 'q.mul', lambda r, x, y: x)]


@pytest.mark.parametrize('theory, law, box, wrong', FALSE)
def test_false_laws(theory, law, box, wrong):
    random.seed(2); assert law in laws(theory)
    assert not holds(theory, law, laws(theory)[law], {box: wrong}, times=6000)


def without(t, n):
    """the same law, but not under its condition number n"""
    return t[3] if n == 0 else (*t[:3], without(t[3], n - 1), t[4])


@pytest.mark.parametrize('theory, law, n', [
    *(('standard/denominators', 'travel', n) for n in (0, 1)), *(('standard/denominators', 'travel_both', n) for n in (0, 3)), *(('standard/group_inverse', 'inverse_own', n) for n in (0, 1)),
    *(('standard/group_inverse', 'inverse_same', n) for n in (0, 1, 2, 3)), *(('standard/group_inverse', 'inverse_kept', n) for n in (0, 1, 2)), ('standard/cayley', 'cayley_left', 0), ('standard/cayley', 'cayley_right', 0), ('standard/cayley', 'one_sided', 0),
    *(('standard/coset_sum', 'coset_sum', n) for n in (0, 1)), ('standard/coset_sum', 'proportional_same', 0), ('standard/distinct_powers', 'power_back', 0), *(('standard/distinct_powers', 'powers_same', n) for n in (0, 1)),
    ('standard/positive_rationals', 'positive_rationals', 0), ('standard/locally_constant', 'element_only', 0)])
def test_each_condition_is_needed(theory, law, n):
    random.seed(4); left, right = laws(theory)[law]
    assert not holds(theory, law, (without(left, n), right), times=20000)
