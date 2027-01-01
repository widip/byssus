"""The laws of granted/digits, about the binary digits of whole numbers, and `and_by_2` to `and_by_65536`, which follow from them, and the laws from digits after those: both sides are run on many numbers."""
import random
import re

import pytest

from byssus.check import check_file, outcome
from byssus.loader import Translator, load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

EDGE = [0, 1, -1, 2, -2, 3, 7, 8, 255, 256, 2**31, -2**31, 2**63 - 1, -2**63, 2**64, (1, 2)]


def test_both_sides_give_the_same():
    prog = load(f'{PRELUDE}/category/numbers/derived/doubled.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rng = random.Random(5)
    names = [n for n in prog.state.rules if prog.state.where.get(n, ('',))[0].endswith(('granted/digits.chyp', 'derived/doubled.chyp'))
             and n.startswith(('digit', 'and_')) and n != 'digit_of_doubled' and not n.endswith('_def')]
    assert len(names) == 14 and {'digits_same', 'digit_double', 'and_by_256'} <= set(names), names
    for n in names:
        rule = prog.state.rules[n]
        sides = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
        for _ in range(300):
            args = [rng.choice([rng.choice(EDGE), rng.randrange(-4, 12), rng.randrange(-2**70, 2**70) >> rng.randrange(70)]) for _ in rule.lhs.inputs()]
            if n.startswith('digit_'):
                args[-1] = rng.choice([-1, 0, 1, 2, 5, 31, 63, 64, 80])
            x = args[-1]
            for a in reversed(args[:-1]):
                x = (a, x)
            left, right = [outcome(rt, side, x) for side in sides]
            assert left == right, (n, args)


def sides_agree(prog, names, last=(), seed=6, rounds=300):
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rng = random.Random(seed)
    for n in names:
        rule = prog.state.rules[n]
        sides = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
        for _ in range(rounds):
            args = [rng.choice([rng.choice(EDGE), rng.randrange(-4, 12), rng.randrange(-2**70, 2**70) >> rng.randrange(70)]) for _ in rule.lhs.inputs()]
            if n in last:
                args[-1] = rng.choice([-1, 0, 1, 2, 5, 31, 63, 64, 80, (1, 2)])
            x = args[-1]
            for a in reversed(args[:-1]):
                x = (a, x)
            left, right = [outcome(rt, side, x) for side in sides]
            assert left == right, (n, args)


@pytest.mark.parametrize('name, rules, last', [
    ('granted/digit_at', ('digit_at', 'place_above'), ('digit_at', 'place_above')),
    ('granted/apart_sum', ('sum_of_apart',), ()),
    ('granted/and_quotient', ('and_quotient', 'place_next'), ('and_quotient', 'place_next')),
    ('granted/part_below', ('part_below',), ()),
    ('machine/derived/within', ('and_bounds', 'and_kept'), ()),
    ('category/numbers/derived/bitwise', ('or_is', 'xor_is', 'digit_of_0', 'sum_as_or'), ('digit_of_0',)),
    ('category/numbers/derived/turned', ('xor_all', 'digit_of_ones', 'digit_of_0'), ('digit_of_ones', 'digit_of_0')),
    ('category/numbers/derived/logic', ('and_0', 'and_within', 'and_of_part', 'or_of_sides', 'sum_as_or'), ()),
    ('category/numbers/derived/lowest', ('and_lowest', 'lowest.below'), ())])
def test_the_laws_from_digits(name, rules, last):
    sides_agree(load(f'{PRELUDE}/{name}.chyp'), rules, last)


@pytest.mark.parametrize('law, firsts, seconds', [
    ('place_add', [*range(-4, 20), 63, 64, 100], [*range(-4, 20), 63, 64, 100, (1, 2)]),
    ('shr_is', EDGE, [-70000, -64, -1, *range(9), 31, 63, 64, 65, 80, 65536, 65537, 70000, (1, 2)]),
    ('shl_is', EDGE, [-70000, -64, -1, *range(9), 31, 63, 64, 65, 80, 65535, 65536, 65537, 70000, (1, 2)])])
def test_shifts_are_powers_of_two(law, firsts, seconds):
    """Not for random numbers: the right sides double a number as often as the second one says."""
    prog = load(f'{PRELUDE}/derived/machine/powers.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    left, right = [tr.translate('?', g) for g in (prog.state.rules[law].lhs, prog.state.rules[law].rhs)]
    for a in firsts:
        for b in seconds:
            assert outcome(rt, left, (a, b)) == outcome(rt, right, (a, b)), (a, b)


def test_a_sum_without_carries_for_all_small_numbers():
    """Two random numbers seldom share no digit: so here all pairs from -9 to 16, and both answers of the question are seen."""
    prog = load(f'{PRELUDE}/granted/apart_sum.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rule = prog.state.rules['sum_of_apart']
    left, right = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
    apart = 0
    for a in range(-9, 17):
        for b in range(-9, 17):
            assert outcome(rt, left, (a, (b, 1000))) == outcome(rt, right, (a, (b, 1000))), (a, b)
            apart += a & b == 0
    assert apart > 100


@pytest.mark.parametrize('name', ['category/numbers/derived/bitwise', 'category/numbers/derived/turned', 'category/numbers/derived/logic', 'category/numbers/derived/lowest', 'machine/derived/apart', 'machine/derived/within'])
def test_the_proofs_from_digits(name):
    """What is assumed there is only about copies, fixed numbers, and that a box gives a number."""
    r = check_file(f'{PRELUDE}/{name}.chyp')
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    with open(f'{PRELUDE}/{name}.chyp') as f:
        assumed = re.findall(r'(?m)^rule (\S+)', f.read())
    assert all(n.startswith(('fact.', 'dup_', 'drop_')) or n.endswith('_is_number') for n in assumed), assumed


@pytest.mark.parametrize('file, law, premise, inputs', [
    ('granted/part_below', 'part_below', lambda a, b: b >= 0 and a & ~b == 0, 2),
    ('machine/derived/within', 'and_bounds', lambda x, y: y >= 0, 2),
    ('machine/derived/within', 'and_kept', lambda x, y: 0 <= x <= y and y & (y + 1) == 0, 2)])
def test_laws_with_a_premise_for_all_small_numbers(file, law, premise, inputs):
    """The premise of these laws is seldom true for random numbers: so here all pairs from -9 to 40, and how often it is true is counted."""
    prog = load(f'{PRELUDE}/{file}.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rule = prog.state.rules[law]
    left, right = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
    assert len(rule.lhs.inputs()) == inputs
    true = 0
    for a in range(-9, 41):
        for b in range(-9, 41):
            x = (a, b)
            assert outcome(rt, left, x) == outcome(rt, right, x), (a, b)
            true += premise(a, b)
    assert true > 60


def test_or_and_xor_as_sums_need_no_law_of_sizes():
    """machine/sizes has laws of `and`, `or` and `xor` that are to be proved from these: so these may not rest on them."""
    prog = load(f'{PRELUDE}/category/numbers/derived/bitwise.chyp')
    assert {'or_is', 'xor_is'} <= set(prog.state.rules)
    assert not {'or_turn', 'xor_turn', 'and_turn'} & set(prog.state.rules)
