"""examples/primes: the choice of a prime test. The granted theorems and the definitions they speak of are tried on numbers, worked out here in the textbook way."""
import glob
import os
import random
import re

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime

HERE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'primes')
RT = Runtime(load(os.path.join(HERE, 'prime.chyp')))
BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
PSI = [2047, 1373653, 25326001, 3215031751, 2152302898747, 3474749660383, 341550071728321, 341550071728321, *[3825123056546413051] * 3, 318665857834031151167461, 3317044064679887385961981]
TOP = 5000
SMALL = [n for n in range(2, TOP) if all(n % d for d in range(2, int(n**.5) + 1))]
GRANTED = {'granted_lucas_lehmer': 'lucas_lehmer', 'granted_pocklington': 'pocklington_prime', 'granted_fermat': 'fermat', 'granted_strong_bases': 'strong_bases'}


def call(box, *args):
    out = RT.call(box, list(args))
    return out[0] if isinstance(out, list) else out


def chain(*items):
    """(a . (b . (c . 0)))"""
    out = 0
    for x in reversed(items):
        out = (x, out)
    return out


def strong(n, a):
    s, d = 0, n - 1
    while d % 2 == 0:
        s, d = s + 1, d // 2
    return pow(a, d, n) == 1 or any(pow(a, d * 2**r, n) == n - 1 for r in range(s))


def test_the_definitions_are_the_textbook_ones():
    assert [n for n in range(-3, TOP) if call('is.prime', n)] == SMALL
    rng = random.Random(1)
    for _ in range(400):
        a, k, n = rng.randrange(-9, 10**6), rng.randrange(0, 60), rng.randrange(1, 10**rng.randrange(1, 30))
        assert call('power', a, k) == a**k and call('rest', n, a, k) == a**k % n
        odd = 2 * rng.randrange(1, 10**rng.randrange(1, 25)) + 1
        assert call('strong', odd, BASES[k % 13]) == strong(odd, BASES[k % 13])
    for p in range(3, 130):
        m, s = 2**p - 1, 4
        for _ in range(p - 2):
            s = (s * s - 2) % m
        assert call('mersenne', p) == m and call('lucas.passes', p) == (s == 0)
    assert call('part', chain((2, 5), (7, 1))) == 224


def test_the_bounds_for_strong_tests():
    assert [call('psi', m) for m in range(-1, 16)] == [0, 0, *PSI, 0, 0]
    for m, n in enumerate(PSI, 1):
        assert all(strong(n, a) for a in BASES[:m]) and call('fermat.fails', n, 2) == 0
        k = next(k for k in range(13, 200) if not strong(n, k)) if n != PSI[0] else 3
        assert not strong(n, k)                                          # not prime, though it is strong to the first m
    sieve = bytearray([1]) * PSI[1]
    for d in range(3, 1200, 2):
        sieve[d * d::2 * d] = bytes(len(range(d * d, PSI[1], 2 * d)))
    found = [n for n in range(9, PSI[1], 2) if not sieve[n] and pow(2, n - 1, n) == 1 and strong(n, 2)]
    assert found[0] == PSI[0] and not [n for n in found if strong(n, 3)]          # psi(1) and psi(2), by trying all


def test_the_granted_theorems_on_numbers():
    for p in range(3, 14):
        assert call('is.prime', 2**p - 1) == call('lucas.passes', p)
    assert call('is.prime', 3) != call('lucas.passes', 2)                # without "2 < p" it would be false
    primes = set(SMALL)
    fits = 0
    for n in range(3, 2000, 2):
        e = next(e for e in range(20) if (n - 1) >> e & 1)
        for l in (chain((2, e)), chain((2, e), (3, 1)), chain((2, e), (4, 1)), chain((2, 1), (5, 1), (7, 1))):
            for a in (2, 3, 5, 6):
                if call('pocklington', (n, (a, l))):
                    fits += 1
                    assert n in primes
        for a in (2, 3, 5):
            if call('fermat.fails', n, a):
                assert n not in primes
        for m in (1, 2, 5, 13):
            if call('strong.fits', n, m):
                assert call('strong.all', n, m) == (n in primes)
    assert fits > 60
    assert not call('strong.fits', 2047, 1) and call('strong.all', 2047, 1)            # one number further and it would be false


@pytest.mark.parametrize('n, name, answer', [
    (1, 'trying_divisors', 'not_prime'), (2, 'trying_divisors', 'prime'), (43, 'trying_divisors', 'prime'), (10**40, 'trying_divisors', 'not_prime'), (1009, 'strong_tests', 'prime'),
    (2047, 'lucas_lehmer', 'not_prime'), (561, 'strong_tests', 'not_prime'), (3215031751, 'strong_tests', 'not_prime'), (10**9 + 7, 'strong_tests', 'prime'), (2**31 - 1, 'lucas_lehmer', 'prime'),
    (2**127 - 1, 'lucas_lehmer', 'prime'), (2**521 - 1, 'lucas_lehmer', 'prime'), (2**67 - 1, 'lucas_lehmer', 'not_prime'), (3 * 2**30 + 1, 'proth', 'prime'), (2**32 + 1, 'proth', 'not_prime'),
    (5 * 2**127 + 1, 'proth', 'prime'), (PSI[11], 'strong_tests', 'not_prime'), (3**100 * 2**5 * 11 + 1, 'pocklington', None), (10**30 + 57, 'fermat', 'unknown'), (10**30 + 59, 'fermat', 'not_prime')])
def test_the_choice(n, name, answer):
    got = call('tell', n)
    assert str(got[0]) == name
    if answer:
        assert str(got[1]) == answer
    else:
        assert str(got[1]) in ('prime', 'not_prime')


def test_the_answer_is_right():
    primes = set(SMALL)
    assert all(call('prime', n) == (n in primes) == call('prime.or.unknown', n) for n in range(-3, TOP))
    rng = random.Random(2)
    for _ in range(300):
        n = rng.randrange(3, 10**rng.randrange(4, 23)) | 1
        assert call('prime.or.unknown', n) == all(n % a == 0 and n == a or n % a and strong(n, a) for a in BASES)


def test_any_choice_is_right():
    """what prime_proof.chyp says, on choices that make no sense"""
    primes, rng, name = set(SMALL), random.Random(3), call('choice', 2)[1][0]
    some = lambda *more: rng.choice([0, 1, 2, 3, 5, 7, 13, *more])
    for _ in range(3000):
        n = rng.choice([rng.randrange(0, TOP), 2047, 341, 561, 127, 257])
        parts = chain(*((some(4, 9), some()) for _ in range(rng.randrange(3))))
        c = (some(), (rng.choice([0, name]), (some(11, 17), (some(n - 1, n, -1), (parts, some(14, -1))))))
        assert call('prime.by', c, n) == (n in primes), (n, c)


def test_the_proof_rests_on_the_granted_theorems_and_nothing_else_of_ours():
    rep = check_file(os.path.join(HERE, 'prime_proof.chyp'))
    assert rep.ok and not rep.assumed and sorted(rep.trusted) == sorted(GRANTED.values())


def test_each_granted_theorem_says_where_it_is_proved():
    files = {os.path.basename(f)[:-5]: open(f).read() for f in glob.glob(os.path.join(HERE, 'granted_*.chyp'))}
    assert files.keys() == GRANTED.keys()
    for f, text in files.items():
        for part in ('Theorem', 'Says', 'Here', 'Source', 'Formal', 'Checked'):
            assert re.search(rf'^# {part}: \S', text, re.M), (f, part)
        assert '# Kind: proved\n' in text and re.findall(r'^rule (\w+)', text, re.M) == [GRANTED[f]]
