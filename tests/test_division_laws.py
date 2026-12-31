"""The laws of division, of its rest, and of cutting and shifting as division, on every small number and on many large ones.

category/numbers/division.chyp and machine/sizes.chyp prove most of them; the ones that they assume are the ones that matter here."""
import itertools
import os
import random
import re

import pytest

from byssus.check import coded, outcome, packed
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

FILES = 'category/numbers/division.chyp', 'machine/sizes.chyp'
SMALL = (-3, -1, 0, 1, 2, 5, (1, 2))           # with a pair, which a box for numbers reads as 0
SIZES = (-1, 0, 1, 2, 7, 8, 63, 64, 65, 32768, 32769, 65535, 65536, 65537)


def assumed(file):
    text = open(os.path.join(PRELUDE, file)).read()
    return [n for n in re.findall(r'^rule (\S+) ', text, re.M) if not re.match('(run|copy|dup|drop)_', n)]


def sides(file):
    prog = load(os.path.join(PRELUDE, file))
    rt = Runtime(prog)
    for n in assumed(file):
        rule = prog.state.rules[n]
        both = coded(prog, rule)
        yield n, len(rule.lhs.inputs()), lambda xs, both=both: [outcome(rt, c, packed(list(xs))) for c in both]


@pytest.mark.parametrize('file', FILES)
def test_on_every_small_number(file):
    for n, k, run in sides(file):
        for xs in itertools.islice(itertools.product(SMALL, repeat=k), 3000):
            left, right = run(xs)
            assert left == right, (n, xs)


@pytest.mark.parametrize('file', FILES)
def test_on_large_numbers_and_every_kind_of_size(file):
    rng = random.Random(7)
    for n, k, run in sides(file):
        for _ in range(400):
            large = [rng.choice([-1, 1]) * rng.getrandbits(rng.choice([3, 20, 70, 140])) for _ in range(k)]
            xs = [x if rng.random() < .6 else rng.choice(SIZES) for x in large]
            left, right = run(xs)
            assert left == right, (n, xs)


def test_division_rests_on_few_laws():
    """What the rest of a division is, and what comes out of a division: the others follow"""
    assert set(assumed(FILES[0])) == {'div_none', 'zero_div', 'div_number', 'mod_is', 'div_more', 'div_div', 'mod_small', 'mod_range', 'mod_from_0', 'mod_equal',
                                      'mul_zero', 'opposite'}
