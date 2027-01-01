"""lib/machine/edges.chyp: the edges of words of any size, which the other tests use through edges.py. Here they are counted by hand once."""
import pytest

from byssus.check import BEYOND as CHECKED_BEYOND, EDGES as CHECKED
from byssus.numbers import signed
from edges import BEYOND, BITS, EDGES, FEW, HIGH, LOW, PLAIN, TOP, ask, number


@pytest.mark.parametrize('n', range(4, 129))
def test_what_fits_and_what_does_not(n):
    half = 2**(n - 1)
    assert (number('word.highest', n), number('word.lowest', n), number('word.whole', n)) == (half - 1, -half, 2 * half)
    inside, beyond = ask('word.edges.all', n), ask('word.beyond', n)
    assert {half - 1, half - 2, -half, 1 - half, half // 2, -half // 2, n, n - 1, 0, 1, -1} <= set(ask('word.edges', n)) <= set(inside)
    assert set(beyond) == {half, -half - 1, 2 * half - 1, 2 * half, 2 * half + 1, -2 * half}
    assert all(signed(x, n) == x and -half <= x < half for x in inside)
    assert not any(signed(x, n) == x or -half <= x < half for x in beyond)


def test_the_words_inside_a_register():
    assert (BITS, LOW, HIGH, TOP) == (64, -2**63, 2**63 - 1, 2**63)
    for n in 8, 16, 32:
        assert {*ask('word.limits', n), *ask('word.beyond', n)} <= set(EDGES), n
    assert ask('word.edges.all', 8) == ask('word.edges', 8)                 # no shorter word inside
    assert set(FEW) < set(EDGES) and len(EDGES) == len(set(EDGES)) == 56 and all(0 <= n < 2**64 for n in PLAIN)


def test_byssus_check_tries_no_other_edges():
    """`byssus check` has a short list of its own, so that it starts without the library: its numbers are among these."""
    assert set(CHECKED) <= set(EDGES) and set(CHECKED_BEYOND) <= set(BEYOND)
