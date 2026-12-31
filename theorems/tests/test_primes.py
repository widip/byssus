"""The laws about numbers, sets of which none is reached from another, and tables of weights, tried on real ones: numbers/divisors, numbers/primes, primes/, weights/,
relations/antichains, and the known theorems in granted/ that they use. This reads the files themselves. Needs Chyp in PYTHONPATH."""
import bisect
import fractions
import functools
import itertools
import math
import random

import pytest

from test_granted import RELATIONS, closed, holds, rules, stated, value

COPIES = ('dup.', 'drop.', 'copy_')
when = lambda x, y, z, w: z if x == y else w


def tried(module):
    return [n for n in stated(module) if not n.startswith(COPIES)]


# ------------------------------------------------------------ the numbers 1, 2, 3 ...
def factor(n):
    return next((p for p in range(2, n + 1) if n % p == 0), 2)


def part(n, x):
    p, out = factor(n), 1
    while x % (out * p) == 0: out *= p
    return out


def where(x, y):
    """a prime at which the parts of x and y differ, or any number"""
    return next((p for p in range(2, max(x, y) + 1) if factor(p) == p and part(p, x) != part(p, y)), 2)


def core(x):
    return next(x // b ** 2 for b in range(math.isqrt(x), 0, -1) if x % b ** 2 == 0)


def at(f, n):
    """a function is a Python function, or a number, whose bits say where it is 2 and where 1. From 6 on it doesn't change"""
    return f(n) if callable(f) else 1 + (f >> min(n, 6) & 1)


def last(f, v):
    """a number where f is v and is not at the next one, or else any where it is v"""
    good = [n for n in range(1, 9) if at(f, n) == v]
    return next((n for n in good if at(f, n + 1) != v), min(good, default=1))


def least(f, v):
    """the least number where f is v, or any number"""
    return next((n for n in range(1, 200) if at(f, n) == v), 1)


def rest(x, y):
    return x % y or y


def bezout(x, y):
    """u and v above 0 with x u = y v + gcd(x, y)"""
    return next((u, v) for u in range(1, 2 * y + 1) if (v := (x * u - math.gcd(x, y)) // y) > 0 and x * u == y * v + math.gcd(x, y))


# a test is 1 for yes and 2 for no, and choice takes everything else for no
NUMBERS = {'choice': lambda a, x, y: x if a == 1 else y, 'alike': lambda x, y: 1 if x == y else 2, 'holds': lambda: 1, 'fails': lambda: 2, 'at': at, 'last': last, 'least': least, 'times': lambda x, y: (x + y - rest(x, y)) // y, 'remainder': rest, 'short': lambda x, y: y - x % y,
           'up': lambda x, y: bezout(x, y)[0], 'down': lambda x, y: bezout(x, y)[1], 'part_at': lambda x: lambda y: math.gcd(x, x ** y), 'mers_at': lambda x: lambda y: math.gcd(2 ** x - 1, 2 ** (x * y) - 1),
           'fermat_at': lambda n: lambda x: math.gcd(factor(n), x ** factor(n) + (factor(n) - 1) * x), 'apart_at': lambda x, y: lambda z: when(math.gcd(x, y), 1, math.gcd(x ** z, y), 1),
           'product': lambda a, b: a * b, 'gcd': math.gcd, 'over': lambda a, b: a // b if a % b == 0 else 9, 'one': lambda: 1, 'plus': lambda a, b: a + b, 'when': when, 'factor': factor,
           'power': lambda a, b: a ** b, 'less': lambda a: max(a - 1, 1), 'mers': lambda n: 2 ** n - 1, 'two': lambda: 2, 'seven': lambda: 7, 'eighth': lambda n: n % 8 or 8, 'part': part, 'where': where, 'core': core}


@pytest.mark.parametrize('module', ['granted.if_then_else', 'logic.when.says', 'granted.positive_numbers', 'granted.common_divisor', 'granted.induction', 'granted.least_number', 'numbers.divisors.given', 'numbers.divisors.says', 'numbers.primes.given', 'numbers.primes.says',
                                    'granted.exponents', 'granted.polynomials', 'numbers.induction.says', 'granted.remainder', 'granted.bezout', 'granted.power_of_sum', 'numbers.powers.given', 'numbers.powers.says',
                                    'granted.square_of_two', 'primes.mersenne.given', 'primes.mersenne.says',
                                    'granted.factorization', 'granted.square_part', 'primes.factorization.given', 'primes.factorization.says'])
def test_numbers(module):
    known, r = rules(module), random.Random(module)
    for name in tried(module):
        n = len(known[name].lhs.inputs())
        few = itertools.product(range(1, 90 if n < 2 else 24 if n < 3 else 7 if n < 4 else 4), repeat=n) if n < 6 else ()
        for given in itertools.chain(few, ([r.choice((r.randrange(1, 5), r.randrange(1, 100))) for _ in range(n)] for _ in range(400))):
            assert holds(known[name], list(given), NUMBERS, known), (name, given)


def rounds(m, k, s):
    while k > 0: k, s = k - 1, (s * s - 2) % m if m else 0
    return s


# the boxes for whole numbers, 0 and those below it too. whole(x) is the number x itself
WHOLE = {'whole': lambda x: x, 'mul': lambda a, b: a * b, 'add': lambda a, b: a + b, 'sub': lambda a, b: a - b, 'mod': lambda a, b: a % b if b else 0, 'lt': lambda a, b: int(a < b),
         'ite': lambda c, x, y: x if c else y, 'n_0': lambda: 0, 'n_1': lambda: 1, 'n_2': lambda: 2, 'n_4': lambda: 4, 'pow': lambda p: 2 ** p, 'rounds': rounds,
         'is_prime': lambda n: int(n > 1 and all(n % d for d in range(2, n)))}


def test_lucas_lehmer():
    """the known theorem on whole numbers, 0 too, with the test really done; what is said of 1, 2, 3 ... on those; and the primes 2^p - 1 that it finds are the known ones"""
    box = {**NUMBERS, **WHOLE, 'sigma': functools.cache(sigma), 'factor': functools.cache(factor)}
    for modules, first in ((('granted.lucas_lehmer',), 0), (('numbers.whole.given', 'numbers.whole.says', 'primes.lucas_lehmer.given', 'primes.lucas_lehmer.says'), 1)):
        known = rules(*modules)
        for name in itertools.chain(*map(tried, modules)):
            n = len(known[name].lhs.inputs())
            for given in itertools.product(range(first, {0: 2, 1: 13, 2: 9}.get(n, 5)), repeat=n):
                assert holds(known[name], list(given), box, known), (name, given)
    assert [p for p in range(2, 32) if value(known['lucas_def'].rhs, [p], box, known) == [0]] == [3, 5, 7, 13, 17, 19, 31]          # 2 is the known exception of the other half


# ------------------------------------------------------------ Pocklington and Proth
def bad(a, q, r):
    """a prime that divides q for which a^((n - 1) / p) - 1 has a factor in common with n = q r + 1, or any prime"""
    n = q * r + 1
    return next((p for p in range(2, q + 1) if q % p == 0 and factor(p) == p and math.gcd(a ** (q * r // p) - 1, n) != 1), 2)


PROTH = {**NUMBERS, 'bad': bad, 'factor': functools.cache(factor)}


def test_pocklington():
    """for every n below 90, however n - 1 is cut in two, and some a. It says of numbers that they are prime, and without n <= q^2 it would be wrong"""
    known, found = rules('granted.pocklington'), set()
    rule = known['pocklington']
    for n in range(2, 90):
        for q in (q for q in range(1, n) if (n - 1) % q == 0):
            r = (n - 1) // q
            for a in range(1, 14):
                passes = a ** (n - 1) % n == 1 and math.gcd(a ** ((n - 1) // factor(bad(a, q, r))) - 1, n) == 1 and q > r
                found |= {n} if passes else set()
                assert holds(rule, [q, r, max(q - r, 1), a], PROTH, known), (n, q, a)
    assert found == {n for n in range(3, 90) if factor(n) == n}
    assert any(a ** (n - 1) % n == 1 and math.gcd(a ** ((n - 1) // 2) - 1, n) == 1 and factor(n) != n for n in range(3, 2000, 4) for a in range(2, 14))           # q = 2


def test_proth():
    known = rules('primes.proth.given', 'primes.proth.says')
    r = random.Random(3)
    for name in tried('primes.proth.given') + tried('primes.proth.says'):
        n = len(known[name].lhs.inputs())
        few = itertools.product(range(1, {0: 2, 1: 40, 2: 12, 3: 6, 4: 4}.get(n, 3)), repeat=n) if n < 7 else ()
        for given in itertools.chain(few, ([r.randrange(1, 4) for _ in range(n)] for _ in range(100))):
            assert holds(known[name], list(given), PROTH, known), (name, given)
    is_prime = lambda n: all(n % d for d in range(2, math.isqrt(n) + 1))
    for e, k in ((e, k) for e in range(1, 8) for k in range(1, 2 ** e, 2)):
        n = 2 ** e * k + 1
        assert any(pow(a, n // 2, n) == n - 1 for a in range(2, 60)) == is_prime(n), n


def test_proth_as_a_program_runs_it():
    """the theorem with is_prime, lt and power_mod, on numbers, and that it says "prime" of 13 and not only "nothing to say\""""
    known, r = rules('primes.proth_test.given', 'primes.proth_test.says'), random.Random(4)
    box = {**PROTH, **WHOLE, 'power_mod': pow, 'gap': lambda x, y: max(y - x, 1)}
    for name in tried('primes.proth_test.given') + tried('primes.proth_test.says'):
        n = len(known[name].lhs.inputs())
        few = itertools.product(range(1, {0: 2, 1: 40, 2: 12, 3: 6, 4: 4}.get(n, 3)), repeat=n) if n < 7 else ()
        for given in itertools.chain(few, ([r.randrange(1, 4) for _ in range(n)] for _ in range(100))):
            assert holds(known[name], list(given), box, known), (name, given)
    rule = known['proth_test']
    no = {**box, 'is_prime': lambda n: 0}
    says = {k * 2 ** e + 1 for e in range(1, 5) for k in range(1, 2 ** e) for a in range(2, 12)
            if not all(holds(rule, list(g), no, known) for g in itertools.permutations((k, e, a)) if value(rule.lhs, list(g), {**box, 'is_prime': lambda n: n}, known) == [k * 2 ** e + 1])}
    assert {3, 5, 13, 17, 41, 97} <= says and all(factor(n) == n for n in says)


# ------------------------------------------------------------ not for machine words
def test_these_numbers_have_no_largest_one():
    """The laws are about numbers of any size. On words, where sums and products are cut to some bits, many are false without any 0 in sight, so nobody may take them for `mul` and `add` of a
    processor. And no granted rule of these theories needs the answer of a division by 0"""
    known = rules('numbers.divisors.given', 'numbers.divisors.says', 'numbers.primes.given', 'numbers.primes.says')
    words = {**NUMBERS, 'product': lambda a, b: a * b % 8, 'plus': lambda a, b: (a + b) % 8, 'over': lambda a, b: a // b if b else 0}
    for name in 'product_gcd', 'over_mul', 'gcd_part', 'euclid', 'next_apart', 'gcd_add':
        n = len(known[name].lhs.inputs())
        assert not all(holds(known[name], list(g), words, known) for g in itertools.product(range(1, 8), repeat=n)), name
    for by_zero in 0, 1, 7:         # over(x, 0) can be anything
        assert all(holds(known['over_mul'], [x, y], {**NUMBERS, 'over': lambda a, b, z=by_zero: a // b if b else z}, known) for x in range(1, 9) for y in range(1, 9))


def test_lucas_lehmer_on_a_machine():
    """what the test says if its arithmetic is that of 64-bit words. With whole numbers it doesn't matter which sign a remainder has. With products that are cut to 64 bits, without a warning, and
    the remainder of `idiv`, which has the sign of the number that is divided, it calls numbers prime that are not. byssus's compiled programs stop at such a product"""
    known = rules('granted.lucas_lehmer')
    cut = lambda x: (x + 2 ** 63) % 2 ** 64 - 2 ** 63
    floor, idiv = (lambda a, b: a % b if b else 0), (lambda a, b: a % b if a >= 0 else -(-a % b))

    def passed(keep, mod):
        def go(m, k, s):
            while k > 0: k, s = k - 1, mod(keep(keep(s * s) - 2), m)
            return s
        return {p for p in range(3, 62) if value(known['lucas_def'].rhs, [p], {**WHOLE, 'mod': mod, 'rounds': go}, known)[0] < 1}
    primes = {3, 5, 7, 13, 17, 19, 31, 61}
    assert passed(lambda x: x, floor) == passed(lambda x: x, idiv) == primes
    assert passed(cut, floor) == primes - {61}
    assert passed(cut, idiv) - primes == {35, 37, 39, 41, 44, 45, 46, 49, 51, 52, 53, 59}


def sigma(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def test_perfect_numbers():
    """the known theorems about sums of divisors, and those of primes/perfect, for small numbers; and the even perfect numbers below 10,000 are found by trying"""
    box = {**NUMBERS, 'sigma': functools.cache(sigma), 'factor': functools.cache(factor), 'less': lambda a: max(a - 1, 1)}
    modules = 'granted.sum_of_divisors', 'primes.perfect.given', 'primes.perfect.says'
    known, r = rules(*modules), random.Random(1)
    for name in itertools.chain(*map(tried, modules)):
        n = len(known[name].lhs.inputs())
        top = {1: 9, 2: 7, 3: 5}.get(n, 4)
        few = itertools.product(range(1, top), repeat=n) if n < 5 else ()
        for given in itertools.chain(few, ([r.randrange(1, top) for _ in range(n)] for _ in range(200))):
            assert holds(known[name], list(given), box, known), (name, given)
    even = [n for n in range(2, 10_000, 2) if sigma(n) == 2 * n]
    assert even == [6, 28, 496, 8128] == [2 ** k * (2 ** (k + 1) - 1) for k in range(1, 7) if factor(2 ** (k + 1) - 1) == 2 ** (k + 1) - 1]


def test_the_theorems_about_primes_say_something():
    """if factor were wrong, or if one were taken for a prime, the laws would not hold; and there are primes that divide 2^p - 1"""
    known = rules('numbers.primes.given')
    for wrong in (lambda n: n, lambda n: 1, lambda n: 4):
        assert not all(holds(known[n], [a, b, 3, 4][:len(known[n].lhs.inputs())], {**NUMBERS, 'factor': wrong}, known) for n in ('prime', 'factor_not_one', 'factor_divides')
                       for a, b in itertools.product(range(1, 9), repeat=2))
    found = {(q, p) for q in range(2, 100) for p in range(2, 30) if factor(q) == q and factor(p) == p and (2 ** p - 1) % q == 0}
    assert {(3, 2), (7, 3), (31, 5), (23, 11), (89, 11), (47, 23)} <= found and all((q - 1) % math.lcm(2, p) == 0 and (p == 2 or q % 8 in (1, 7)) for q, p in found)


# ------------------------------------------------------------ relations between 4 things
@pytest.mark.parametrize('module', ['relations.antichains.says'])
def test_antichains(module):
    known, r = rules('relations.antichains.given', module), random.Random(module)
    every = sorted(RELATIONS['all']())
    for name in tried(module):
        for _ in range(150):
            given = [frozenset(p for p in every if r.random() < k) for k in r.choices((.1, .25, .5, .8), k=5)]
            assert holds(known[name], given, {**RELATIONS, 'star': closed}, known), (name, given)


# ------------------------------------------------------------ tables of weights from 0 to infinity
INF = math.inf
times = lambda a, b: a * b if a and b else 0
plus = lambda a, b: INF if INF in (a, b) else a + b


def tables(n):
    """the boxes on tables with n rows and columns. All numbers are exact"""
    R = range(n)
    table = lambda f: tuple(tuple(f(i, j) for j in R) for i in R)
    unit = table(lambda i, j: int(i == j))

    def paths(p):                                        # one more thing to pass through at a time, as Kleene does
        for k in R:
            back = p[k][k]
            loop = INF if back >= 1 else 1 / (1 - fractions.Fraction(back))
            p = table(lambda i, j, p=p, loop=loop, k=k: plus(p[i][j], times(times(p[i][k], loop), p[k][j])))
        return table(lambda i, j: plus(p[i][j], unit[i][j]))
    return {'sum': lambda a, b: table(lambda i, j: plus(a[i][j], b[i][j])), 'high': lambda a, b: table(lambda i, j: max(a[i][j], b[i][j])),
            'join': lambda a, b: table(lambda i, j: functools.reduce(plus, (times(a[i][k], b[k][j]) for k in R))), 'stay': lambda: unit, 'nothing': lambda: table(lambda i, j: 0),
            'paths': paths, 'on': lambda a: table(lambda i, j: int(i == j and a[i][i] > 0)), 'off': lambda a: table(lambda i, j: int(i == j and a[i][i] == 0)), 'when': when}, table


@pytest.mark.parametrize('module', ['weights.flows.given', 'weights.flows.says'])
def test_tables(module):
    known, r = rules('weights.flows.given', module), random.Random(module)
    box, table = tables(3)
    F = fractions.Fraction

    def some():
        kind, k = r.random(), r.choice((.3, .7))
        entry = lambda: r.choice((F(1, 2), F(1, 3), 1, 2, INF)) if r.random() < k else 0
        return table(lambda i, j: entry() if kind < .5 or kind < .8 and i > j or kind >= .8 and i == j else 0)
    for name in tried(module):
        for _ in range(250):
            assert holds(known[name], [some() for _ in known[name].lhs.inputs()], box, known), name


def test_a_flow_that_goes_round():
    """flow_once, where the flow is really kept and the set is really met once: two things that change places, and a third apart"""
    known = rules('weights.flows.given')
    box, table = tables(3)
    p = table(lambda i, j: int((i, j) in ((0, 1), (1, 0), (2, 2))))
    v = table(lambda i, j: int(i == 0 and j < 2))
    a = table(lambda i, j: int(i == j == 0))
    [kept] = value(known['kept_def'].rhs, [v, p], box, known)
    [apart] = value(known['apart_def'].rhs, [a, p], box, known)
    assert kept == v and not any(map(any, apart))        # 0 is met again and again, so it is no such set
    down = table(lambda i, j: int(i == j + 1))
    [apart] = value(known['apart_def'].rhs, [a, down], box, known)
    assert apart == a


# ------------------------------------------------------------ the tables of von Mangoldt's function: row and column n - 1 are for the number n
def mangoldt(q):
    p = factor(q)
    while q > 1 and q % p == 0: q //= p
    return math.log(p) if q == 1 else 0


SIZE = 24


def number_tables():
    box, table = tables(SIZE)
    return {**box, 'mangoldt': lambda: table(lambda i, j: mangoldt((i + 1) // (j + 1)) / math.log(i + 1) if 0 < j < i and (i + 1) % (j + 1) == 0 else 0),
            'leaves': lambda: table(lambda i, j: mangoldt(i + 1) / math.log(i + 1) if i > 0 == j else 0), 'ones': lambda: table(lambda i, j: int(i > 0 == j)),
            'below': lambda: table(lambda i, j: INF if 0 < j < i and (i + 1) % (j + 1) == 0 else 0), 'corner': lambda: table(lambda i, j: int(i == j == 0))}, table


near = lambda a, b: all(x == y or abs(x - y) < 1e-9 for r, s in zip(a, b) for x, y in zip(r, s))


def test_mangoldt():
    known = rules('primes.primitive_sets.given', 'primes.primitive_sets.says')
    box, table = number_tables()
    box = {**box, 'paths': functools.cache(box['paths'])}
    r = random.Random(1)
    for name in ('mangoldt_sum', 'below_two', 'below_more', 'step_below', 'all_arrive', 'one_step_more', 'walks_step', 'walks_below', 'walks_part', 'steps_below'):
        assert holds(known[name], [], box, known, near), name
    for _ in range(4):
        # walks_end, with the question answered as near as the numbers are
        x = table(lambda i, j: r.choice((0, 0, 1, .5)))
        y = box['join'](box['paths'](box['mangoldt']()), x)
        assert near(box['sum'](x, box['join'](box['mangoldt'](), y)), y)
        a = table(lambda i, j: int(i == j and r.random() < .3))
        for name in ('primitive_on', 'primitive_apart', 'primitive_steps', 'primitive_is_apart'):
            assert holds(known[name], [a], box, known, near), name


# ------------------------------------------------------------ the weight nu, as an integral
def zeta(s, n=30):
    """Euler and Maclaurin"""
    return sum(k ** -s for k in range(1, n)) + n ** (1 - s) / (s - 1) + n ** -s / 2 + s * n ** (-s - 1) / 12 - s * (s + 1) * (s + 2) * n ** (-s - 3) / 720


@functools.cache
def scaled(place):
    """n nu(n) for log n = place / 40: the integral of exp(-t) / zeta(1 + t / log n) over t, by Simpson's rule"""
    size, steps, end = place / 40, 1200, 45
    f = lambda t: math.exp(-t) / zeta(1 + t / size) if t else 0
    h = end / steps
    return h / 3 * sum((1 if i in (0, steps) else 4 if i % 2 else 2) * f(i * h) for i in range(steps + 1))


def nu(n):
    at = 40 * math.log(n)
    a = int(at)
    return (scaled(a) + (scaled(a + 1) - scaled(a)) * (at - a)) / n if a > 60 else scaled(at) / n


def test_nu():
    """nu_kept and nu_leaves: what comes from the numbers n q above n is nu(n), and 1 for n = 1. What comes from q above END is about the integral of dq / (n q log(n q)^2)"""
    end = 60_000
    sieve = bytearray([1]) * end
    powers = []
    for p in range(2, end):
        if sieve[p]:
            sieve[p * p::p] = bytes(len(range(p * p, end, p)))
            q = p
            while q < end: powers.append((q, math.log(p))); q *= p
    for n in (1, 2, 3, 6, 10, 30, 210):
        comes = sum(nu(n * q) * weight / math.log(n * q) for q, weight in powers) + 1 / (n * math.log(n * end))
        assert abs(comes - (nu(n) if n > 1 else 1)) * n < 6e-3, (n, comes)


def test_weight_size():
    """1/(n log n) is at most c nu(n), with a c that goes to 1"""
    ratio = [1 / (math.log(n) * n * nu(n)) for n in (10 ** 2, 10 ** 3, 10 ** 6, 10 ** 9, 10 ** 12)]
    assert all(a > b > 1 for a, b in itertools.pairwise(ratio)) and ratio[-1] < 1.06
    assert abs((1 - 1 / ratio[-1]) * math.log(10 ** 12) / (2 * 0.5772156649) - 1) < .1          # 1 - 2 gamma / log n


def test_the_rules_about_the_weight():
    """the three rules of granted/weight_size as they are written, on tables of the numbers below 25. from(X), loss(X), positive(X) and far(X) are what the file says"""
    known, r = rules('granted.weight_size'), random.Random(3)
    box, table = number_tables()
    ratio = functools.cache(lambda n: 1 / (math.log(n) * n * nu(n)))
    corner = lambda x: table(lambda i, j: x if i == j == 0 else 0)
    first = lambda x: max(2, math.ceil(x[0][0]))
    box = {**box, 'nu': lambda: table(lambda i, j: nu(j + 1) if i == 0 < j else 0), 'weight': lambda: table(lambda i, j: 1 / ((j + 1) * math.log(j + 1)) if i == 0 < j else 0),
           'from': lambda x: table(lambda i, j: int(i == j and i + 1 >= x[0][0])), 'loss': lambda x: corner(max(map(ratio, {first(x), *range(first(x), SIZE + 1)}))),
           'positive': lambda x: corner(x[0][0] or 1), 'far': lambda x: corner(next(2 ** k for k in range(1, 400) if ratio(2 ** k) <= 1 + (x[0][0] or 1)))}
    tight = 0
    for size in (0, 1, 2, 3, 7.5, 24, 25, 1000, .5, .1, .02):
        x = table(lambda i, j: size if i == j == 0 else r.choice((0, 1, .5)))
        for name in tried('granted.weight_size'):
            assert holds(known[name], [x], box, known, near), (name, size)
        small = {**box, 'loss': lambda x: corner(.99 * box['loss'](x)[0][0])}
        tight += not holds(known['weight_size'], [x], small, known, near)
    assert tight > 5                                     # a smaller number is not good enough


def test_the_limit():
    """loss_limit: for a number above 0 there is a bound from which on the quotient is at most 1 and that number more. The quotient goes down all the way that is tried"""
    ratio = lambda n: 1 / (math.log(n) * n * nu(n))
    for size in (1, .3, .1, .06):
        far = next(k for k in range(1, 60) if ratio(2 ** k) <= 1 + size)
        assert all(ratio(2 ** k) <= 1 + size for k in range(far, 60))


def test_problem_1196_on_sets():
    """primitive_flow on sets that are known: the numbers with k prime factors, and those of one interval [m, 2 m)"""
    top = 3000
    count = [0] * top
    for n in range(2, top): count[n] = count[n // factor(n)] + 1
    for k in range(1, 6): assert 0 < sum(nu(n) for n in range(2, top) if count[n] == k) < 1
    for m in (2, 10, 100, 1000): assert 0 < sum(nu(n) for n in range(m, 2 * m)) < 1
    assert sum(nu(n) for n in range(2, top)) > 1          # all numbers together are no such set
