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


def rest(x, y):
    return x % y or y


def bezout(x, y):
    """u and v above 0 with x u = y v + gcd(x, y)"""
    return next((u, v) for u in range(1, 2 * y + 1) if (v := (x * u - math.gcd(x, y)) // y) > 0 and x * u == y * v + math.gcd(x, y))


@functools.cache
def totient(n):
    """by the primes that divide n; test_totient counts"""
    out = n
    while n > 1:
        p = factor(n); out -= out // p
        while n % p == 0: n //= p
    return out


@functools.cache
def order(a, n):
    """the smallest k > 0 with a^k = 1 modulo n, if there is one"""
    return next((k for k in range(1, n) if pow(a, k, n) == 1), 1)


@functools.cache
def root(a, n):
    """an x above 0 with x^2 = a modulo n, if there is one"""
    return next((x for x in range(1, n + 1) if (x * x - a) % n == 0), 1)


def square(a, n): return math.gcd(n, root(a, n) ** 2 + max(n - 1, 1) * a)


def between(n): return next((p for p in range(n + 1, 2 * n + 1) if factor(p) == p), n + 1)


@functools.cache
def steps(a, q, n): return next((k for k in range(1, 500) if factor(a + q * (n + k)) == a + q * (n + k)), 1) if math.gcd(a, q) == 1 else 1


@functools.cache
def primorial(n): return math.prod(p for p in range(2, n + 1) if factor(p) == p)


@functools.cache
def primitive_root(n): p = factor(n); return next(g for g in range(1, p + 1) if math.gcd(g, p) == 1 and order(g, p) == max(p - 1, 1))


@functools.cache
def prime_factors(m): return (factor(m), *(prime_factors(m // factor(m)) if m > factor(m) else ())) if m > 1 else (2,)


def all_of(l, k): return math.prod(factor(at(l, i)) for i in range(1, k + 1))


@functools.cache
def and_one(n): return 1 + sum(factor(p) == p for p in range(2, n + 1))


@functools.cache
def inverses(n): return primorial(n) + sum(primorial(n) // p for p in range(2, n + 1) if factor(p) == p)


@functools.cache
def reaching(c): return next(n for n in itertools.count(1) if c * primorial(n) <= inverses(n))      # 1, 5, 277, and for 4 it is 361139


# a test is 1 for yes and 2 for no, and choice takes everything else for no
NUMBERS = {'choice': lambda a, x, y: x if a == 1 else y, 'alike': lambda x, y: 1 if x == y else 2, 'holds': lambda: 1, 'fails': lambda: 2, 'at': at, 'last': last, 'times': lambda x, y: (x + y - rest(x, y)) // y, 'remainder': rest, 'short': lambda x, y: y - x % y,
           'up': lambda x, y: bezout(x, y)[0], 'down': lambda x, y: bezout(x, y)[1], 'part_at': lambda x: lambda y: math.gcd(x, x ** y), 'mers_at': lambda x: lambda y: math.gcd(2 ** x - 1, 2 ** (x * y) - 1),
           'totient': totient, 'order': order, 'root': root, 'prime_between': between, 'prime_above': lambda n: between(n) - n, 'prime_below': lambda n: 2 * n + 1 - between(n), 'progression': lambda a, q, n: a + q * (n + steps(a, q, n)), 'prime_steps': steps, 'primorial': primorial, 'spare': lambda n: 4 ** n - primorial(n), 'square': square, 'primitive_root': primitive_root, 'most': max, 'counted': and_one, 'inverses': inverses, 'reaching': reaching, 'prime_list': lambda m: (lambda i: prime_factors(m)[i - 1] if i <= len(prime_factors(m)) else 2), 'prime_count': lambda m: len(prime_factors(m)), 'all_of': all_of, 'three': lambda: 3, 'factorial': math.factorial, 'apart_at': lambda x, y: lambda z: when(math.gcd(x, y), 1, math.gcd(x ** z, y), 1),
           'product': lambda a, b: a * b, 'gcd': math.gcd, 'over': lambda a, b: a // b if a % b == 0 else 9, 'one': lambda: 1, 'plus': lambda a, b: a + b, 'when': when, 'factor': factor,
           'power': lambda a, b: a ** b, 'less': lambda a: max(a - 1, 1), 'mers': lambda n: 2 ** n - 1, 'two': lambda: 2, 'seven': lambda: 7, 'eighth': lambda n: n % 8 or 8, 'part': part, 'where': where, 'core': core}


@pytest.mark.parametrize('module', ['granted.if_then_else', 'logic.when.says', 'granted.positive_numbers', 'granted.common_divisor', 'granted.induction', 'numbers.divisors.given', 'numbers.divisors.says', 'numbers.primes.given', 'numbers.primes.says',
                                    'granted.exponents', 'granted.polynomials', 'numbers.induction.says', 'granted.remainder', 'granted.bezout', 'granted.totient', 'granted.wilson', 'granted.order', 'granted.prime_power', 'granted.euler_criterion', 'granted.quadratic_reciprocity', 'granted.totient_bound', 'granted.bertrand', 'granted.dirichlet', 'granted.primorial', 'numbers.powers.given', 'numbers.powers.says', 'granted.primitive_root', 'granted.prime_list', 'granted.greatest', 'granted.prime_count',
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


# ------------------------------------------------------------ Wilson, and RSA
def test_totient(): assert all(totient(n) == sum(math.gcd(k, n) == 1 for k in range(1, n + 1)) for n in range(1, 300))


def test_wilson():
    known = rules('primes.wilson.given', 'primes.wilson.says')
    for name in tried('primes.wilson.says'):
        n = len(known[name].lhs.inputs())
        for given in itertools.product(range(1, {1: 60, 2: 12, 3: 8, 4: 5}[n]), repeat=n):
            assert holds(known[name], list(given), {**NUMBERS, **WHOLE}, known), (name, given)
    assert [m + 1 for m in range(1, 40) if value(known['wilson_test'].rhs, [m], {**NUMBERS, **WHOLE}, known) == [1]] == [n for n in range(2, 41) if factor(n) == n]


def test_rsa():
    """all of its lemmas on small numbers; and the theorem where e d is 1 modulo totient(p q), so that it says something: there x^(e d) is x again, and with another d it is not"""
    known, r = rules('primes.rsa.given', 'primes.rsa.says'), random.Random(5)
    for name in tried('primes.rsa.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 5) for _ in range(n)] for _ in range(300)]:
            assert holds(known[name], given, NUMBERS, known), (name, given)
    for p, q, e in (2, 3, 1), (3, 5, 3), (5, 11, 7), (7, 13, 5), (11, 17, 3):
        d = pow(e, -1, (p - 1) * (q - 1)) if p > 2 else 3
        t = (e * d - 1) // ((p - 1) * (q - 1))
        for x in range(1, p * q + 1):
            assert pow(pow(x, e, p * q), d, p * q) == x % (p * q)
            if x < 30 and t: assert holds(known['rsa'], [p, q, e, d, t, x, p * q - x % (p * q)], NUMBERS, known), (p, q, e, d, x)
    assert any(pow(x, 3 * 5, 55) != x for x in range(55))


def test_orders():
    """where -1 is a power. Every lemma on small numbers, and each theorem where its question is answered with yes, so that it says something"""
    known, r, yes = rules('primes.minus_one.given', 'primes.minus_one.says'), random.Random(6), 0
    box = {**NUMBERS, 'bad': bad, 'factor': functools.cache(factor)}
    for name in tried('primes.minus_one.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 4) for _ in range(n)] for _ in range(150)]:
            assert holds(known[name], given, box, known), (name, given)
    for m, j, a in itertools.product(range(2, 60, 2), range(1, 4), range(1, 12)):           # n = m + 1 is odd
        if (a ** 2 ** j + 1) % (m + 1) == 0:
            yes += 1
            assert order(a, m + 1) == 2 ** (j + 1) and totient(m + 1) % 2 ** (j + 1) == 0
            for w in 1, 7: assert holds(known['order_is'], [m, a, j, w], box, known) and holds(known['divides_totient'], [m, a, j], box, known)
    assert yes == 20 and not holds(known['order_is'], [4, 2, 1, 7], {**box, 'order': lambda a, n: 2}, known)             # n = 5, a = 2: the order is 4
    # the factors of x^2 + 1, and those of the Fermat numbers 5, 17, 257, 65537 and 641 * 6700417
    assert all(p % 4 == 1 for x in range(1, 200) for p in range(3, 200, 2) if factor(p) == p and (x * x + 1) % p == 0)
    assert all((q - 1) % 2 ** (j + 1) == 0 for j, q in ((1, 5), (2, 17), (3, 257), (4, 65537), (5, 641), (5, 6700417)))
    # Pepin's test finds the primes 2^e + 1, and says nothing of the others
    assert [e for e in range(1, 17) if any(pow(a, 2 ** (e - 1), 2 ** e + 1) == 2 ** e for a in range(1, 12))] == [1, 2, 4, 8, 16]


def test_residues():
    """every lemma on small numbers; the granted theorems for all odd primes below 60, where a wrong copy would show; and Pepin's test"""
    known, r = rules('primes.residues.given', 'primes.residues.says'), random.Random(7)
    box = {**NUMBERS, 'bad': bad, 'factor': functools.cache(factor)}
    for name in tried('primes.residues.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 4) for _ in range(n)] for _ in range(150)]:
            assert holds(known[name], given, box, known), (name, given)
    primes = [p for p in range(3, 60) if factor(p) == p]
    squares = lambda p: {x * x % p for x in range(1, p)}
    for p in primes:
        for a in range(1, 40): assert (square(a, p) == p) == (a % p in squares(p) | {0})
        for a in range(1, 24): assert holds(known['euler_criterion'], [p, a, 1, 2, 3], box, known) and holds(known['middle_two'], [p, a], box, known)
        for q in primes: assert holds(known['reciprocity'], [q, p, 1, 2, 3], box, known), (p, q)
    # without "p = 1 modulo 4" it would be wrong, and the numbers come in this order
    assert (square(3, 7) == 7) != (square(7, 3) == 3)
    for k in range(1, 5): assert holds(known['pepin_test'], [k, 1, 2], box, known)
    assert [k for k in range(1, 12) if pow(3, 2 ** (2 * k - 1), 4 ** k + 1) == 4 ** k] == [k for k in range(1, 12) if factor(4 ** k + 1) == 4 ** k + 1] == [1, 2, 4, 8]


def test_lucas():
    """every lemma of Lucas's test on small numbers, the test itself for all n below 120, where it finds the primes and only those"""
    known, r = rules('primes.lucas_test.given', 'primes.lucas_test.says'), random.Random(8)
    box = {**NUMBERS, 'factor': functools.cache(factor)}
    for name in tried('primes.lucas_test.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.choice((r.randrange(1, 4), r.randrange(1, 13))) for _ in range(n)] for _ in range(200)]:
            assert holds(known[name], given, box, known), (name, given)
    passes = lambda a, m: pow(a, m, m + 1) == 1 and all(pow(a, m // p, m + 1) != 1 for p in range(2, m + 1) if m % p == 0 and factor(p) == p)
    for m in range(2, 120):
        for a in range(1, 12): assert holds(known['lucas_test'], [a, m], box, known), (a, m)
        assert any(passes(a, m) for a in range(1, m + 1)) == (factor(m + 1) == m + 1)
    # Fermat's condition alone wouldn't do: 341 = 11 * 31 passes it for 2, and there the culprit is a prime for which the other condition fails
    c = value(known['suspect_def'].rhs, [2, 340], box, known)[0]
    assert pow(2, 340, 341) == 1 and 340 % c == 0 and pow(2, 340 // c, 341) == 1


def test_spread():
    known, r = rules('primes.spread.given', 'primes.spread.says'), random.Random(9)
    box = {**NUMBERS, 'factor': functools.cache(factor), 'up_to': lambda n: lambda k: math.gcd(primorial(n), primorial(n + k))}
    for name in tried('primes.spread.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 8 if n < 4 else 5) for _ in range(n)] for _ in range(150)]:
            assert holds(known[name], given, box, known), (name, given)
    for n in range(1, 2000): assert n < between(n) <= 2 * n and factor(between(n)) == between(n)
    for a in range(1, 30):
        for q in range(1, 30): assert math.gcd(a, q) > 1 or factor(p := a + q * (5 + steps(a, q, 5))) == p


def test_certificates():
    """the lemmas on small numbers; the program on every certificate with small numbers, right or wrong; and real certificates, made by hand from factors"""
    known, r = rules('primes.lucas_test.given', 'primes.certificates.given', 'primes.certificates.says'), random.Random(10)
    box = {**NUMBERS, 'factor': functools.cache(factor), 'power': lambda a, b: a ** min(b, 200)}
    entry = lambda l, i: factor(at(l, i))
    passes = lambda a, m, q: pow(a, box['over'](m, q), m + 1) != 1 % (m + 1)
    tested = lambda a, m, l, k: 1 if all(passes(a, m, entry(l, i)) for i in range(1, k + 1)) else 2
    box |= {'tested': tested, 'unit_at': lambda a, k, m: math.gcd(m + 1, pow(a, k, m + 1) + m)}
    box['clean'] = lambda a, m, s: value(known['clean_def'].rhs, [a, m, s], box, known)[0]
    box['kept'] = lambda a, m, l: lambda k: box['clean'](a, m, all_of(l, k)) if tested(a, m, l, k) == 1 else 1
    for name in tried('primes.certificates.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 9 if n < 4 else 5) for _ in range(n)] for _ in range(150)]:
            assert holds(known[name], given, box, known), (name, given)
    certified = lambda a, primes: value(known['certified_def'].rhs, [a, lambda i: primes[i - 1], len(primes)], box, known)[0]
    found = set()
    for primes in itertools.chain(*(itertools.combinations_with_replacement((2, 3, 5, 7, 11, 13), k) for k in range(1, 7))):
        if math.prod(primes) < 500: found |= {certified(a, primes) for a in range(1, 14)}
    assert all(factor(p) == p for p in found) and found >= {p for p in range(3, 60) if factor(p) == p and all(q < 14 for q in range(2, p) if (p - 1) % q == 0 and factor(q) == q)}
    # and the other way round: every odd prime gets a certificate
    more = rules('primes.lucas_test.given', 'primes.certificates.given', 'primes.has_certificate.given', 'primes.has_certificate.says'); known.update(more)
    box['certified_for'] = lambda a, l, k, m: value(known['certified_for_def'].rhs, [a, l, k, m], box, known)[0]
    box['goes_on'] = lambda n, l: lambda k: tested(primitive_root(n), factor(n) - 1, l, k) if (factor(n) - 1) % all_of(l, k) == 0 else 1
    for name in tried('primes.has_certificate.says'):
        n = len(more[name].lhs.inputs())
        for given in [[r.randrange(1, 9 if n < 4 else 5) for _ in range(n)] for _ in range(150)]:
            assert holds(more[name], given, box, more), (name, given)
    for p in range(3, 400):
        if factor(p) == p: assert certified(primitive_root(p), prime_factors(p - 1)) == p and holds(more['complete'], [p, 1], box, more)
    assert certified(7, (2, 3, 3, 7, 11, 31, 151, 331)) == 2 ** 31 - 1          # Euler's prime
    assert certified(2, (2, 2, 5, 17)) == 2                                     # 341 = 11 * 31 has none, though 2^340 is 1 modulo 341


def test_sieve():
    known, r = rules('primes.sieve.given', 'primes.sieve.says'), random.Random(13)
    box = {**NUMBERS, 'factor': functools.cache(factor), 'in_factorial': lambda: lambda n: 1 if math.factorial(n) % primorial(n) == 0 else 2}
    for name in tried('primes.sieve.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 9 if n < 4 else 5) for _ in range(n)] for _ in range(150)]: assert holds(known[name], given, box, known), (name, given)
    for n in range(1, 12): assert totient(primorial(n)) == math.prod(p - 1 for p in range(2, n + 1) if factor(p) == p)


def test_counting():
    known, r = rules('primes.counting.given', 'primes.counting.says'), random.Random(11)
    box = {**NUMBERS, 'factor': functools.cache(factor), 'below_n': lambda: lambda n: 1 if and_one(n) <= n else 2, 'low': lambda: lambda n: 1 if math.factorial(and_one(n)) <= primorial(n) else 2}
    for name in tried('primes.counting.says'):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 40 if n < 4 else 6) for _ in range(n)] for _ in range(150)]:
            assert holds(known[name], given, box, known), (name, given)
    for n in range(1, 400): assert math.factorial(and_one(n)) < 4 ** n and n * 2 ** n <= (n + 1) * n ** and_one(n)


def test_reciprocals():
    known, r = rules('granted.prime_reciprocals', 'primes.reciprocals.given', 'primes.reciprocals.says'), random.Random(12)
    box = {**NUMBERS, 'factor': functools.cache(factor)}
    box['held'] = lambda c: lambda k: value(known['claim_def'].rhs, [c, reaching(c) + k], box, known)[0]
    for name in itertools.chain(tried('granted.prime_reciprocals'), tried('primes.reciprocals.says')):
        n = len(known[name].lhs.inputs())
        for given in [[r.randrange(1, 4) for _ in range(n)] for _ in range(100)]:
            assert holds(known[name], given, box, known), (name, given)
    assert [reaching(c) for c in (1, 2, 3)] == [1, 5, 277]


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
# ------------------------------------------------------------ Goldbach's conjecture, with boxes that search for the primes
@functools.cache
def pair(n):
    """the primes p <= q with p + q = 2 (n + 1) and the smallest p"""
    return next((p, 2 * n + 2 - p) for p in range(2, n + 2) if factor(p) == p and factor(2 * n + 2 - p) == 2 * n + 2 - p)


@functools.cache
def triple(n):
    return next((p, q, 2 * n + 5 - p - q) for p in range(2, 2 * n + 2) for q in range(2, 2 * n + 4 - p) if factor(p) == p and factor(q) == q and factor(2 * n + 5 - p - q) == 2 * n + 5 - p - q)


@functools.cache
def almost(n):
    """a prime p, and the primes of 2 (n + 1) - p, which are one or two. Two where that can be, so that both ways of Chen's theorem are used"""
    ways = [(p, factor(m), m // factor(m)) for p in range(2, 2 * n + 1) if factor(p) == p and (m := 2 * n + 2 - p) > 1 and m // factor(m) in (1, factor(m // factor(m)))]
    return max(ways, key=lambda w: w[2] > 1)


GOLDBACH = {**NUMBERS, 'factor': functools.cache(factor), 'beyond_first': lambda n: pair(n)[0], 'beyond_second': lambda n: pair(n)[1], 'apart': lambda x, y: y - x if x < y else x + 1 - y, 'checked_first': lambda n: pair(n)[0],
            'checked_second': lambda n: pair(n)[1], 'checked_end': lambda: 2 * 10 ** 18,
            'thirteen': lambda: 13, 'chen_unit': lambda x: x, 'no_small': lambda x: 39 * x + 2, 'no_small_more': lambda x: 2,
            'one_middle': lambda x: 64 * x - 3, 'one_middle_room': lambda x: 3, 'three_large': lambda x: 13 * x - 5, 'three_large_room': lambda x: 5, 'chen_rest': lambda x: x - 1, 'chen_rest_room': lambda x: 1,
            'chen_from': lambda: 1, 'found': lambda m: almost(m // 2 - 1)[0], 'minus': lambda x, y: max(x - y, 1), 'cofactor': lambda x: x // factor(x) if x > 1 else 1}


@pytest.mark.parametrize('module', ['granted.goldbach_checked', 'granted.chen_lower', 'granted.chen_middle', 'granted.chen_switch', 'primes.chen.says'])
def test_goldbach(module):
    """for the first numbers; that the conjecture holds for all is not known. n + k is the end of the computation in half of the cases with a k"""
    known = rules(module)
    for name in tried(module):
        free = len(known[name].lhs.inputs())
        for n in range(1, 60):
            for k in (1, 2 * 10 ** 18 - n if module == 'granted.goldbach_checked' else n + 3):
                assert holds(known[name], [n, k, 3, 5, 7, 11, 4, 6][:free], GOLDBACH, known), (name, n)
    assert module != 'primes.chen.says' or {almost(n)[2] > 1 for n in range(1, 60)} == {False, True}


ZEROS = [(1, 14.134725), (1, 21.022040), (3, 8.0397370), (4, 6.0209489), (5, 6.6484533), (400000, 387.4), (400001, 1.0)]     # a modulus and a height. Five true zeros and two made up, the last out of the check's reach
PLATT = {'conductor': lambda z: ZEROS[z % len(ZEROS)][0], 'scaled_height': lambda z: math.ceil(ZEROS[z % len(ZEROS)][0] * ZEROS[z % len(ZEROS)][1]), 'across': lambda z: z, 'five': lambda: 5, 'ten': lambda: 10,
         'platt_moduli': lambda: 400000, 'taller': max, 'platt_heights': lambda q: max(10 ** 8, (37500000 if q % 2 else 75000000) + 200 * q), 'suspect': lambda: 7,
         'moduli_left': lambda: 400000, 'heights_left': lambda: 10 ** 8 + 1 - 15}
LADDER = {**GOLDBACH, **PLATT, 'ladder': lambda n: ladder(n)[0], 'step': lambda n: ladder(n)[1], 'rest': lambda n: ladder(n)[2], 'ladder_end': lambda: 5 * 10 ** 26,
          'large_first': lambda m: triple(m - 2)[0], 'large_second': lambda m: triple(m - 2)[1], 'large_third': lambda m: triple(m - 2)[2]}


def ladder(n):
    """the largest prime p that leaves at least 4 of the odd number 2 n + 5, half of what is left less one, and how much more there could be"""
    p = next(p for p in range(2 * n + 1, 2, -1) if factor(p) == p)
    return p, (2 * n + 5 - p) // 2 - 1, 2 * 10 ** 18 - (2 * n + 5 - p) // 2 + 1


def chen_counts(n):
    """Chen's numbers for an even n, as in Nathanson's theorem 10.2: pi_2, S(A, P(z)), the sum of S(A_q, P(z)), S(B, P(y))"""
    least = list(range(n + 1))
    for p in range(2, math.isqrt(n) + 1):
        if least[p] == p:
            for m in range(p * p, n + 1, p): least[m] = min(least[m], p)
    primes = [p for p in range(2, n) if least[p] == p]

    def split(m):
        out = []
        while m > 1: out.append(least[m]); m //= least[m]
        return out
    small, middle = [lambda p: p ** 8 < n, lambda p: p ** 3 < n]
    ways = sum(len(split(n - p)) <= 2 for p in primes)
    left = [set(f) for p in primes if n % p for f in [split(n - p)] if not any(small(q) and n % q for q in f)]
    b = {n - p1 * p2 * p3 for p1 in primes if middle(p1) and not small(p1) and n % p1 for p2 in primes if not middle(p2) and p1 * p2 * p2 < n and n % p2
         for p3 in primes[bisect.bisect_left(primes, p2):bisect.bisect_left(primes, (n - 1) // (p1 * p2) + 1)] if n % p3}
    return ways, len(left), sum(1 for f in left for q in f if middle(q) and not small(q) and n % q), sum(not any(middle(q) and n % q for q in split(m)) for m in b)


@pytest.mark.parametrize('n', [5000, 30030, 65536, 65538, 99998, 200000])
def test_chens_weighted_count(n):
    """the elementary part of the proof, on real counts. It holds here even without the two powers of n, which are large for such small n"""
    ways, lone, one, three = chen_counts(n)
    assert ways > lone - one / 2 - three / 2 - 2 * n ** (7 / 8) - n ** (1 / 3)
    assert ways > lone - one / 2 - three / 2 > 0 and three > 0


@functools.cache
def leasts(n):
    least = list(range(n + 1))
    for p in range(2, math.isqrt(n) + 1):
        if least[p] == p:
            for m in range(p * p, n + 1, p): least[m] = min(least[m], p)
    return least


@functools.cache
def up_to(n):
    """for i = 1 ... n, the five counts of primes/chen_count as its words have them: no small factor, one middle prime, three large, rare, good"""
    least, out = leasts(n), [(1, 1, 1, 1, 1)]
    for p in range(2, n + 1):
        free, middle, triple, rare, good = out[-1]
        f, m = [], n - p
        while m > 1: f.append(least[m]); m //= least[m]
        if least[p] == p and p < n and math.gcd(p, n) == 1 and (f or [2])[0] ** 8 >= n:
            free += 1
            if not f or f[0] == (f + [2])[1] or p ** 3 <= n: rare += 2
            elif len(f) < 3: good += 1
            else: middle += sum(q ** 3 <= n for q in f[:2]); triple += f[1] ** 3 > n
        out.append((free, middle, triple, rare, good))
    return out


def counted(k): return lambda n, i: up_to(n)[min(i, n) - 1][k]


def chen_at(f, i): return counted(4)(f[1], i) if f[0] == 'good' else 1


CHEN = {**NUMBERS, 'factor': functools.cache(factor), 'most': max, 'minus': GOLDBACH['minus'], 'cofactor': GOLDBACH['cofactor'], 'at': chen_at, 'both_sides': lambda n: ('sides', n), 'good_up': lambda n: ('good', n),
        'last': lambda f, v: next((w for w in range(1, f[1]) if chen_at(f, w) == v != chen_at(f, w + 1)), 1), **{'count_' + k: counted(i) for i, k in enumerate(['free', 'middle', 'triple', 'rare', 'good'])}}


@pytest.mark.parametrize('module', ['granted.greatest', 'granted.smallest_factor', 'granted.subtraction', 'primes.smallest_factor.says', 'primes.chen_kinds.says', 'primes.chen_count.given', 'primes.chen_count.says',
                                    'primes.chen_found.says', 'primes.chen_weights.says'])
def test_chens_count(module):
    """on real numbers, with n - j and primes j among them"""
    known, r = rules(module), random.Random(module)
    for name in tried(module):
        free = len(known[name].lhs.inputs())
        for _ in range(60):
            n = r.choice((r.randrange(2, 12), r.randrange(4, 300)))
            j = r.choice([p for p in range(2, n + 1) if factor(p) == p])
            given = r.choice(([n, j, max(n - j, 1)], [j, n], [r.randrange(1, 9) for _ in range(9)], [r.choice((1, 2, n)) for _ in range(9)], [max(n - j, 1), j, n]))
            given += [r.choice((1, 2, 3, n)) for _ in range(13)]
            assert holds(known[name], given[:free], CHEN, known), (name, given[:free])


@pytest.mark.parametrize('n', [5000, 30030, 65536, 65538, 99998, 200000])
def test_our_counts_against_chens(n):
    """what granted/chen_lower, chen_middle and chen_switch say of our counts follows from the sieve's: the first is not smaller, but for N - p = 1, and the two others are not larger"""
    free, middle, triple, rare, good = up_to(n)[-1]
    ways, lone, one, three = chen_counts(n)
    assert free - 1 in (lone, lone - 1) and middle - 1 <= one and triple - 1 <= three and good - 1 <= ways
    assert rare - 1 <= 4 * n ** (7 / 8) + 2 * n ** (1 / 3) and 2 * free + 3 == middle + triple + rare + 2 * good
    assert middle > 1 and triple > 1 and good > 1


def test_platt():
    """how far the check goes, against the paper's formula, and what the two theorems say of a zero beside the line"""
    known = rules('granted.platt_check', 'granted.ternary_large')
    for name in tried('granted.platt_check'):
        free = len(known[name].lhs.inputs())
        for n in [*range(1, 60), *range(199990, 200010)]:
            for k in (1, 2, 386, 10 ** 8, 5 * 10 ** 7):
                assert holds(known[name], [n, k, 3][:free], LADDER, known), (name, n, k)
    for q in [1, 2, 3, 124999, 125000, 125002, 312499, 312501, 399999, 400000]:
        name, k = ('platt_heights_one', []) if q == 1 else ('platt_heights_odd' if q % 2 else 'platt_heights_even', [q // 2])
        paper = max(fractions.Fraction(10 ** 8, q), fractions.Fraction(75000000 if q % 2 == 0 else 37500000, q) + 200)
        assert value(known[name].rhs, k, LADDER, known) == [paper * q], q
    beside = {**LADDER, 'across': lambda z: z + 1}             # no zero is on the line: the check is false, and the theorem about large numbers promises nothing
    assert not holds(known['platt_check'], [7, 400000, 10 ** 8 + 1 - 15], beside, known)
    assert holds(known['platt_check'], [6, 1, 1], beside, known), 'the modulus 400,001 was not checked'
    wrong = {'large_first': lambda m: 2, 'large_second': lambda m: 2, 'large_third': lambda m: 2, 'ladder_end': lambda: 4}
    assert holds(known['ternary_large'], [9, 6], {**beside, **wrong}, known) and not holds(known['ternary_large'], [9, 6], {**LADDER, **wrong}, known)


GRH = {**LADDER, 'off_line': lambda: 7, 'grh_end': lambda: 10, 'near_prime': LADDER['ladder'], 'near_step': LADDER['step'], 'near_rest': LADDER['rest'], 'grh_first': LADDER['large_first'], 'grh_second': LADDER['large_second'], 'grh_third': LADDER['large_third']}


def test_ternary_from_grh():
    """with 20 in place of 10^20, so that both halves are used; and if the hypothesis were false, nothing is promised: the rules hold whatever the primes are"""
    modules = ('granted.grh_ternary', 'granted.grh_near', 'primes.ternary_grh.says')
    known = rules('primes.ternary_grh.given', *modules)
    false = {**GRH, 'across': lambda z: z + 1, 'near_prime': lambda n: 2, 'near_step': lambda n: 1, 'near_rest': lambda n: 1, 'grh_first': lambda m: 2, 'grh_second': lambda m: 2, 'grh_third': lambda m: 2}
    for name in (n for m in modules for n in tried(m) if n != 'grh_end_is'):
        free = len(known[name].lhs.inputs())
        for n in range(3, 30):
            for k in (1, 2, 5, abs(8 - n) or 1, abs(9 - n) or 1, abs(n + 1 - 10) or 1):
                assert all(holds(known[name], [n, k][:free], box, known) for box in (GRH, false)), (name, n, k)
    assert not all(holds(known['ternary_grh'], [n], {**false, 'across': lambda z: z}, known) for n in range(3, 30))
    assert value(known['grh_end_is'].rhs, [], GRH, known) == [5 * 10 ** 19]


@pytest.mark.parametrize('end', [4, 10, 5 * 10 ** 26])
def test_ternary(end):
    """the parts of Helfgott's proof, and what follows. With the end of the ladder at 5 * 10^26, small numbers only see the ladder; so it is put at 4 and at 10 too, and both sides are used"""
    known = rules('granted.order_total', 'granted.prime_ladder', 'granted.platt_check', 'granted.ternary_large', 'primes.ternary.given', 'primes.ternary.says')
    box, sides = {**LADDER, 'ladder_end': lambda: end}, set()
    names = [n for m in ('granted.order_total', 'granted.prime_ladder', 'granted.platt_check', 'granted.ternary_large', 'primes.ternary.given', 'primes.ternary.says') for n in tried(m) if n != 'ladder_end_is']
    for name in names:
        free = len(known[name].lhs.inputs())
        for n in range(3, 30):
            for k in (1, 2, 5, 9, abs(end - n) or 1, abs(end - n - 2) or 1, abs(n + 1 - end) or 1):
                assert holds(known[name], [n, k, 3, 5, 7, 11, 4, 6][:free], box, known), (name, n, k)
    for n in range(1, 30):
        assert value(known['ternary'].lhs, [n], box, known) == [2 * n + 5]
        sides.add(n + 2 < end)
    assert sides == ({True, False} if end < 30 else {True})
    assert value(known['ladder_end_is'].rhs, [], LADDER, known) == [5 * 10 ** 26]


@pytest.mark.parametrize('module, end', [(m, e) for m in ('granted.goldbach_beyond', 'primes.goldbach_follows.says', 'primes.sums_of_primes.says') for e in (3, 10, 2 * 10 ** 18)])
def test_goldbach_from_its_parts(module, end):
    """with the end of the computation at 3 and at 10 too, so that small numbers are on both sides of it"""
    known, box = rules(module), {**LADDER, 'checked_end': lambda: end, 'ladder_end': lambda: end}
    for name in tried(module):
        free = len(known[name].lhs.inputs())
        for n in range(1, 40):
            for k in (1, 2, abs(end - n) or 1, abs(n + 1 - end) or 1):
                assert holds(known[name], [n, k, 3, 5, 7, 11, 4, 6][:free], box, known), (name, n, k)
    if module == 'primes.goldbach_follows.says':
        assert [value(known['goldbach'].lhs, [n], box, known) for n in range(1, 40)] == [[2 * n + 2] for n in range(1, 40)]


@pytest.mark.parametrize('end', [3, 10, 2 * 10 ** 18])
def test_three_primes_for_every_number(end):
    known = rules('granted.even_or_odd', 'primes.three_primes.given', 'primes.three_primes.says')
    box = {**LADDER, 'checked_end': lambda: end, 'ladder_end': lambda: end, 'halved': lambda m: (m + 1) // 2}
    for name in tried('granted.even_or_odd') + tried('primes.three_primes.says'):
        for given in itertools.product(range(1, 7), repeat=len(known[name].lhs.inputs())):
            assert holds(known[name], list(given), box, known), (name, given)
    assert [value(known['three_primes'].lhs, [m], box, known) for m in range(1, 60)] == [[m + 5] for m in range(1, 60)]


def test_two_primes_from_three():
    """whenever three primes have an even sum above 4, the two that are left are primes with 2 less; for an odd sum the two can be anything"""
    known = rules('primes.goldbach_back.given', 'primes.goldbach_back.says')
    for name in tried('primes.goldbach_back.says'):
        for given in itertools.product(range(1, 6), repeat=len(known[name].lhs.inputs())) if len(known[name].lhs.inputs()) < 6 else itertools.product((1, 2, 3), repeat=len(known[name].lhs.inputs())):
            assert holds(known[name], list(given), GOLDBACH, known), (name, given)
    seen = 0
    for x, y, z in itertools.product(range(1, 20), repeat=3):
        total = factor(x) + factor(y) + factor(z)
        if total % 2 == 0:
            seen += 1
            assert holds(known['two_from_three'], [x, y, z, total // 2 - 1], GOLDBACH, known)
            assert value(known['two_sum'].lhs, [x, y, z], GOLDBACH, known) == [total - 2]
    assert seen > 100


def test_goldbach_is_not_for_odd_numbers():
    """the box for "2 (n + 1)" can't be read as any number: 11 is not the sum of two primes"""
    assert not any(factor(p) == p and factor(11 - p) == 11 - p for p in range(2, 10))
    known = rules('granted.goldbach_beyond')
    box = {**GOLDBACH, 'checked_end': lambda: 1}
    assert holds(known['goldbach_beyond'], [3, 3], box, known) and not holds(known['goldbach_beyond'], [3, 3], {**box, 'beyond_second': lambda n: pair(n)[1] + 1}, known)


def test_two_and_three_primes():
    """all lemmas on random numbers; and three_to_two wherever three primes add up to an even number: two of them add up to 2 less, whatever stands where none of them is 2"""
    known, r, seen = rules('primes.goldbach.given', 'primes.goldbach.says'), random.Random(7), 0
    for name in tried('primes.goldbach.says'):
        for _ in range(300): assert holds(known[name], [r.choice((1, 2, 3, r.randrange(1, 14))) for _ in known[name].lhs.inputs()], GOLDBACH, known), name
    for x, y, z in itertools.product(range(1, 14), repeat=3):
        total = factor(x) + factor(y) + factor(z)
        if total % 2: continue
        seen += 1
        # the inputs stand in the order of the rule's comment: x, y, z, m, w
        assert holds(known['three_to_two'], [x, y, z, total // 2 - 1, 1000], GOLDBACH, known)
        assert 2 in (factor(x), factor(y), factor(z))
    assert seen > 100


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


@pytest.mark.parametrize('module', ['granted.inductive_semirings', 'weights.flows.given', 'weights.flows.says'])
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


def test_a_function_of_a_choice():
    """the granted rules for each box on its own values: numbers, whole numbers, tables, and with() as any operation, also one that is not associative.
    The rules about arrows, their products and equalizers are tried in tests/test_etcs.py"""
    arrows = ('curried_', 'start_', 'end_', 'to_one_', 'pairing_', 'first_of_', 'second_of_', 'equal_part_', 'through_part_')
    module = 'granted.function_of_choice'
    known, r, (box, table) = rules(module), random.Random(module), tables(2)
    box = {**box, **{k: v for k, v in NUMBERS.items() if k not in box}, 'whole': WHOLE['whole'], 'sigma': sigma, 'with': lambda k, x, y: k(x, y), 'add': lambda x, y: x + y, 'mod': lambda x, y: x % y if y else x, 'rise': lambda k, c, x: k(c, x), 'fall': lambda k, c, x: k(x, c), **{k: CHEN[k] for k in ('most', 'minus', 'cofactor')},
           # the rule holds for any function: these only have as many inputs as the boxes
           'tested': lambda a, m, l, k: a * m + l ** k, 'r.exp': lambda x: 2 ** x, 'real': lambda n: n, 'inverse.in': lambda k, x: fractions.Fraction(k, x),
           'prime_weight': lambda n: 3 * n + 1, 'r.log': lambda x: 5 * x + 2, 'lim': lambda f: 5 * f + 2, 'seq.sums': lambda f: f * f + 1, 'seq.products': lambda f: 7 * f + 3, 'send': lambda c, x: 3 * c + 5 * x, 'in.part': lambda m, p, x: 7 * m + 3 * p + x}
    operations = [lambda x, y: x + y, lambda x, y: x * y, lambda x, y: 2 * x + 3 * y, max]
    for name in tried(module):
        if name.startswith(arrows): continue
        n = len(known[name].lhs.inputs())
        for _ in range(400):
            if name.startswith('on_'): given = [r.randrange(1, 3) for _ in range(2)] + [table(lambda i, j: r.randrange(3)) for _ in range(2)]
            else: given = [r.randrange(1, 6) for _ in range(n)]
            if name.startswith(('with_', 'rise_', 'fall_')): given[0] = r.choice(operations)
            assert holds(known[name], given, box, known), (name, given)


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


# ------------------------------------------------------------ digits
def said(b, l, k):
    return functools.reduce(lambda n, i: b * n + digit(l, i), range(1, k + 1), 0)


def digit(l, k):
    """digits of all kinds, and some that are too large or below 0, as the rule needs no bound"""
    return (l * 7919 * k * k + 31 * k) % 13 - 2


DIGITS = {**NUMBERS, **WHOLE, 'mod': lambda a, b: a % b if b else a, 'digit': digit, 'number_of': said, 'digit_sum': lambda l, k: sum(digit(l, i) for i in range(1, k + 1)),
          'same_rest': lambda d, j, l: lambda k: int((said(d * j + 1, l, k) - sum(digit(l, i) for i in range(1, k + 1))) % d == 0)}


def test_digits():
    known, r = rules('numbers.digits.given', 'numbers.digits.says'), random.Random(5)
    for name in tried('numbers.digits.given') + tried('numbers.digits.says'):
        n = len(known[name].lhs.inputs())
        for _ in range(300):
            assert holds(known[name], [r.randrange(1, 12) for _ in range(n)], DIGITS, known), name
    for n in range(1, 3000):            # base 10 with 3 and 9, base 16 with 15, and 11 with turns
        ten, six = [int(c) for c in str(n)], [int(c, 16) for c in f'{n:x}']
        assert n % 3 == sum(ten) % 3 and n % 9 == sum(ten) % 9 and n % 15 == sum(six) % 15 and n % 11 == sum(ten[::-1][::2]) % 11 - sum(ten[::-1][1::2]) % 11 + 11 * (sum(ten[::-1][::2]) % 11 < sum(ten[::-1][1::2]) % 11)
    assert 14 % 7 != (1 + 4) % 7        # 10 is not 1 more than a multiple of 7
