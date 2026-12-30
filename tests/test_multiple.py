"""x86/arithmetic/multiple.chyp: whether a number is a multiple of d, with one product instead of a division."""
import random

from test_o3_rules import TOP, numbers, rules


def that_fit(d, signs):
    """d, the inverse of its odd part, its twos, and what the turned product is compared with."""
    k = (d & -d).bit_length() - 1
    i = pow(d >> k, -1, 2**64)
    if signs:
        q = (TOP - 1) // d
        return [d, i, k, q << k, 2 * q + 1]
    return [d, i, k, (2**64 - 1) // d + 1]


def test_the_rules_hold():
    """With numbers that fit, and with each of them one too large or too small."""
    rt, both = rules('arithmetic/multiple')
    rng = random.Random(1)
    fits = {'x86_fits_multiple': 0, 'x86_fits_umultiple': 0}
    for d in [1, 2, 3, 5, 6, 7, 10, 12, 641, 2**62, 2**62 + 4, TOP - 1, *(rng.getrandbits(62) >> rng.randrange(60) or 9 for _ in range(6))]:
        for signs, test, name in ((True, 'x86_fits_multiple', 'rem_is_0'), (False, 'x86_fits_umultiple', 'urem_is_0')):
            right = that_fit(d, signs)
            for args in (right, *([v + off * (n == at) for n, v in enumerate(right)] for at in range(len(right)) for off in (1, -1))):
                fits[test] += rt.call(test, args)
                for x in numbers(d, rng)[:20]:
                    assert len(set(both(name, [x, *args]))) == 1, (name, x, args)
        for x in numbers(d, rng):
            assert len(set(both('rem_is_0_mask', [x, d, d.bit_length() - 1]))) == 1, (x, d)
    assert all(fits.values())


def test_numbers_that_do_not_fit_are_refused():
    """The question in the rule is what makes it true."""
    rt, _ = rules('arithmetic/multiple')
    for test, signs in (('x86_fits_multiple', True), ('x86_fits_umultiple', False)):
        right = that_fit(12, signs)
        assert rt.call(test, right) == 1
        for at in range(len(right)):
            for off in (1, -1):
                assert rt.call(test, [v + off * (n == at) for n, v in enumerate(right)]) == 0, (test, at, off)
        assert rt.call(test, [0] * len(right)) == 0
