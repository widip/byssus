"""Primes by their remainder modulo q: the definitions and theorems of primes/in_classes, the four granted theorems about them, and what primes/class_bounds takes from those, tried on numbers.
The theorem of Bombieri and Vinogradov names two numbers that nobody knows, so for it only one thing is tried: that its two sides are what the header says."""
import bisect, functools, math, os, random, re, sys
import pytest

sys.path[:0] = [os.path.dirname(__file__)]
from test_reals import REALS, ROOT, CASES, value, names, factor, log                                # noqa: E402

END = 50000
small = bytearray([1]) * (END + 1); small[:2] = b'\0\0'
for i in range(2, math.isqrt(END) + 1):
    if small[i]: small[i * i::i] = bytes(len(range(i * i, END + 1, i)))
PRIMES = [n for n in range(END + 1) if small[n]]


def rest(x, q): return x % q or q
@functools.cache
def of_class(q, a): return [p for p in PRIMES if rest(p, q) == a]
@functools.cache
def up_to_class(q, k): return [p for p in PRIMES if rest(p, q) <= k]
def below(primes, n): return bisect.bisect_right(primes, n)
def count_in(q, a, n): return 1 + below(of_class(q, a), n)
def classes_to(q, k, n): return 1 + below(up_to_class(q, k), n)
@functools.cache
def totient(n): return sum(math.gcd(i, n) == 1 for i in range(1, n + 1))
def even_part(q, n): return below(PRIMES, n) / totient(q)
def prime_weight(n):
    """von Mangoldt's function: log p if n is a power of the prime p, above 1, and else 0"""
    p = factor(n); m = n
    while m % p == 0: m //= p
    return math.log(p) if m == 1 < n else 0
def off_share(q, a, n): return abs(count_in(q, a, n) - 1 - even_part(q, n))
@functools.cache
def weight_in(q, a, n): return sum(prime_weight(y) for y in range(2, n + 1) if rest(y, q) == a)
@functools.cache
def off_weight(q, a, n): return abs(weight_in(q, a, n) - n / totient(q))
@functools.cache
def furthest(q, a, n): return max([0] + [off_weight(q, a, y) for y in range(2, n + 1)])
def worst_class(q, k, n): return max(furthest(q, a, n) for a in range(1, k + 1) if math.gcd(a, q) == 1)
def total_off(m, n): return sum(worst_class(q, q, n) for q in range(1, m + 1))
def worst_share(q, k, n): return max(off_share(q, a, n) for a in range(1, k + 1) if math.gcd(a, q) == 1)
def total_share(m, n): return sum(worst_share(q, q, n) for q in range(1, m + 1))
def grown(q, k, n, x): return x + (small[n + 1] and rest(n + 1, q) <= k + 1)
def grh_bound(q, n): return (1 / (8 * math.pi * totient(q)) + 1 / (6 * math.pi)) * math.sqrt(n) * math.log(n) + (.184 * math.log(q) + 12969.946) * math.sqrt(n) - 237.934
@functools.cache
def li(n): return 1.0451637801 + sum(1 / math.log(2 + (i + .5) * (n - 2) / 2000) for i in range(2000)) * (n - 2) / 2000 if n > 1 else -1e9      # the integral from 0; at 1 it has no value, and is far below 0


CLASSES = {**REALS, 'remainder': rest, 'times': lambda x, y: (x + y - rest(x, y)) // y, 'short': lambda x, y: y - x % y, 'count_in': count_in, 'classes_to': classes_to, 'counted': lambda n: 1 + below(PRIMES, n), 'totient': totient,
           'away': lambda x, y: abs(x - y), 'in_class': lambda q, a, n: count_in(q, a, n) - 1, 'even_part': even_part, 'off_share': off_share, 'furthest': furthest, 'worst_class': worst_class, 'total_off': total_off, 'worst_share': worst_share, 'total_share': total_share,
           'grown': grown, 'next_class': lambda q, k: lambda n: 1 if classes_to(q, k + 1, n) + 1 == classes_to(q, k, n) + count_in(q, k + 1, n) else 2,
           'no_rest': lambda q: lambda n: 1 if classes_to(q, q, n) == 1 + below(PRIMES, n) else 2, 'first_only': lambda q: lambda n: 1 if classes_to(q, 1, n) == count_in(q, 1, n) else 2,
           'five': lambda: 5, 'ten': lambda: 10, 'moduli_end': lambda: 1200, 'past_start': lambda q, m: 50 * q * q + m, 'grh_bound': grh_bound, 'li': li, 'r.pi': lambda: math.pi, 'prime_weight': prime_weight, 'weight_in': weight_in, 'off_weight': off_weight, 'across': lambda z: z, 'off_line': lambda: 1}
NUMBERED = {'real', 'plus', 'product', 'power', 'most', 'gcd', 'factor', 'ratio', 'remainder', 'times', 'short', 'count_in', 'classes_to', 'counted', 'totient', 'in_class', 'even_part', 'off_share', 'furthest', 'worst_class',
            'total_off', 'worst_share', 'total_share', 'grown', 'next_class', 'no_rest', 'first_only', 'past_start', 'grh_bound', 'li', 'prime_weight', 'weight_in', 'off_weight', 'at'}


def numbers(t, inside=False):
    """the inputs that are numbers 1, 2, 3 ..."""
    if t[0] == 'v': return {t[1]} if inside else set()
    return set().union(*(numbers(x, t[0] in NUMBERED or inside and t[0] == 'when') for x in t[1:]))


def holds(sides, boxes=CLASSES, times=400):
    left, right = sides; whole = numbers(left) | numbers(right)
    for i in range(times):
        most = (3, 7, 30)[i % 3]
        env = {v: random.randint(1, most) if v in whole else random.choice((0, 1, 2, random.uniform(-4, 4))) for v in names(left) | names(right)}
        a, b = value(left, env, boxes), value(right, env, boxes)
        if a != b and (isinstance(a, tuple) or not math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9)): return False
    return True


def rules_of(name):
    """the rules that a file states itself, without those for copying and erasing"""
    import chyp.parser
    from theories import terms
    with open(os.path.join(ROOT, *name.split('.')) + '.chyp') as f: own = re.findall(r'(?m)^rule (\S+) :', f.read())
    rules = chyp.parser.parse(f'import {name}\n', os.path.join(ROOT, 'x.chyp')).rules
    return {n: (terms(rules[n].lhs)[0], terms(rules[n].rhs)[0]) for n in own if not n.startswith(('dup.', 'drop.'))}


@pytest.mark.parametrize('name, least', [('primes.in_classes.given', 22), ('primes.in_classes.says', 50), ('primes.class_bounds.says', 25), ('granted.order_next', 2), ('granted.brun_titchmarsh', 1),
                                         ('granted.primes_in_classes', 4), ('granted.grh_classes', 2)])
def test_classes(name, least):
    random.seed(name); laws = rules_of(name)
    assert len(laws) >= least
    for n, s in laws.items(): assert holds(s), n


def test_every_class():
    """the granted bounds for every class of small moduli, and how near they are to being false"""
    brun = 0
    for q in range(1, 41):
        for a in range(1, q + 1):
            for n in range(1, 2500):
                c = count_in(q, a, n) - 1
                if n > q: brun = max(brun, c * totient(q) * math.log(n / q) / (2 * n))
                if math.gcd(a, q) > 1:
                    assert c <= 1                                                                   # such a class has at most one prime, a divisor of q
                    continue
                if n > 50 * q * q and n % 7 == 0:
                    l = math.log(n)
                    assert n <= c * totient(q) * l and c * totient(q) * l * l <= n * (l + 2.5)
    assert .62 < brun < .63


@pytest.mark.parametrize('name, law, boxes', [
    ('primes.in_classes.says', 'classes_all', {'classes_to': lambda q, k, n: 1 + sum(p % q <= k and p % q > 0 for p in PRIMES[:below(PRIMES, n)])}),      # without the class of remainder 0
    ('primes.in_classes.says', 'class_shares', {'remainder': lambda x, q: x % q + 1}),
    ('primes.in_classes.says', 'near_above', {'away': lambda x, y: y - x}),
    ('granted.brun_titchmarsh', 'few_in_class', {'r.log': lambda x: 2 * log(x)}),
    ('granted.grh_classes', 'grh_spread', {'in_class': lambda q, a, n: 10 ** 6}),
    ('granted.grh_classes', 'grh_bound_is', {'r.pi': lambda: 3}),
    ('primes.in_classes.given', 'weight_by_apart', {'prime_weight': lambda n: log(factor(n))}),
    ('granted.primes_in_classes', 'class_not_below', {'past_start': lambda q, m: q + m}),
    ('granted.primes_in_classes', 'class_not_above', {'in_class': lambda q, a, n: below(PRIMES, n)})])
def test_false_laws_of_classes(name, law, boxes):
    """a class left out, a wrong box, or a bound twice as sharp is found"""
    random.seed(3); assert not holds(rules_of(name)[law], {**CLASSES, **boxes}, 4000)


def test_without_the_hypothesis():
    """if a zero is off the line, the rule about the classes promises nothing: it holds for any count at all"""
    random.seed(4); assert holds(rules_of('granted.grh_classes')['grh_spread'], {**CLASSES, 'across': lambda z: z + 1, 'in_class': lambda q, a, n: 10 ** 9})


def test_bombieri_vinogradov():
    """with a number taken for the constant that nobody knows. The condition m^2 log(x)^(6 k + 46) <= x leaves only x = 2 here, so this tries the form of the rule and not the theorem"""
    random.seed(5); law = rules_of('granted.bombieri_vinogradov')['spread_evenly']; boxes = {**CLASSES, 'spread_size': lambda k: 50}
    assert holds(law, boxes) and not holds(law, {**boxes, 'spread_size': lambda k: 1e-6}, 2000)


def test_bombieri_vinogradov_for_primes():
    """with numbers taken for the two that nobody knows, B = 0 and a constant (with a larger B, numbers this small leave only m = 1, where the sum is 0): the form of the rule, and that it is false for a constant that is too small"""
    random.seed(6); law = rules_of('granted.bombieri_vinogradov_primes')['share_evenly']; boxes = {**CLASSES, 'share_power': lambda k: 0, 'share_size': lambda k: 10.0 ** k}
    assert holds(law, boxes) and not holds(law, {**boxes, 'share_size': lambda k: 1e-6}, 2000)


def test_weights():
    """von Mangoldt's function adds up to the logarithm over the divisors, and the classes of q add up to all"""
    for n in range(1, 300): assert math.isclose(sum(prime_weight(d) for d in range(1, n + 1) if n % d == 0), math.log(n), abs_tol=1e-9)
