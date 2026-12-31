"""lib/x86/arithmetic/derived/: each rule of lib/x86/arithmetic/division.chyp and multiple.chyp, proved for words of any size and then for `x86.word`."""
import os
import random
import re

import pytest

from byssus.check import check_file, outcome
from byssus.kernel.matcher import find_iso
from byssus.loader import Translator, load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

RULES = {'division': ['div_by_magic', 'div_by_shift', 'rem_by_mask', 'udiv_by_magic', 'udiv_by_shift', 'urem_by_mask', 'rem_by_div', 'urem_by_div', 'sign_top'],
         'multiple': ['rem_is_0', 'urem_is_0', 'rem_is_0_mask'],
         'digits': ['low_by_digits', 'high_by_digits'], 'optimize': ['low_rem', 'low_high'], 'carry': ['zero8_carries']}          # what is assumed there; the other rules have their proof in the same file
PROOFS = {'optimize': 'small', 'carry': 'small'}                                          # the others: in the file of the same name


def path(name):
    return os.path.join(PRELUDE, name + '.chyp')


@pytest.mark.parametrize('name', RULES)
def test_every_rule_is_proved_and_says_the_same(name):
    proofs = path('x86/arithmetic/derived/' + PROOFS.get(name, name))
    r = check_file(proofs)
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert set(RULES[name]) <= {p.name for p in r.proofs}
    given, proved = load(path('x86/arithmetic/' + name)), load(proofs)
    done = {p.name for p in check_file(path('x86/arithmetic/' + name)).proofs}
    here = [n for n in given.state.rules if given.state.where.get(n, ('',))[0] == given.path and n not in done]
    assert [n for n in here if not n.endswith('_def')] == RULES[name]
    for rule in here:                                                                  # the definitions too
        a, b = given.state.rules[rule], proved.state.rules[rule]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), rule


def test_no_size_is_written_in_the_general_files():
    for name in ('category/numbers/derived/quotients', 'machine/derived/division', 'machine/derived/signed', 'machine/derived/shifted', 'machine/derived/remainders', 'machine/derived/multiples', 'machine/derived/divides',
                 'machine/derived/carries', 'machine/derived/digits'):
        assert not re.search(r'n\.(63|64|9223372036854775808|18446744073709551616)\b', open(path(name)).read())


def test_the_general_theorem_for_other_sizes():
    """word.div_by_magic and word.udiv_by_magic with words of 8 to 64 bits, and an m that fits: the test in front holds, and the fast way gives x / d."""
    prog = load(path('machine/derived/shifted'))
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rnd, seen = random.Random(1), 0
    fits = {name: tr.translate('?', prog.state.rules[name + '_def'].lhs) for name in ('word.magic', 'word.magic_s')}
    sides = {name: (tr.translate('?', r.lhs), tr.translate('?', r.rhs)) for name in ('word.div_by_magic', 'word.udiv_by_magic') for r in [prog.state.rules[name]]}
    for n in (8, 16, 32, 64):
        for _ in range(150):
            d, s = rnd.choice((3, 5, 7, 10, 11, 100, 127)), rnd.randrange(1, n - 2)
            m = (1 << n + s) // d + 1
            x = rnd.randrange(-(1 << n - 1), 1 << n - 1)
            for box, rule in (('word.magic', 'word.udiv_by_magic'), ('word.magic_s', 'word.div_by_magic')):
                if outcome(rt, fits[box], (n, (d, (m, s)))) == outcome(rt, fits[box], (n, (0, (m, s)))):
                    continue                                                           # this m is not near enough
                seen += 1
                left, right = (outcome(rt, side, (n, (d, (m, (s, x))))) for side in sides[rule])
                assert left == right, (rule, n, d, m, s, x)
    assert seen > 100


def test_whether_d_divides_x_for_other_sizes():
    """word.urem_is_0 and word.rem_is_0 with words of 8 to 32 bits: the numbers that belong to d fit, one off does not, and the fast way says if d divides x."""
    prog = load(path('machine/derived/divides'))
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rnd = random.Random(1)
    fits = {name: tr.translate('?', prog.state.rules[name + '_def'].lhs) for name in ('word.counts', 'word.counts_s')}
    sides = {name: (tr.translate('?', r.lhs), tr.translate('?', r.rhs)) for name in ('word.urem_is_0', 'word.rem_is_0') for r in [prog.state.rules[name]]}

    def tuple_(*xs):
        x = xs[-1]
        for a in reversed(xs[:-1]):
            x = (a, x)
        return x
    for n in (8, 16, 24, 32):
        for _ in range(40):
            d = rnd.choice((3, 5, 6, 7, 10, 12, 100, 120))
            k = (d & -d).bit_length() - 1
            i = pow(d >> k, -1, 1 << n)
            u, q = ((1 << n) - 1) // d, ((1 << n - 1) - 1) // d
            for box, rule, given in (('word.counts', 'word.urem_is_0', (n, d, i, k, u + 1, u)), ('word.counts_s', 'word.rem_is_0', (n, d, i, k, q << k, 2 * q + 1, q))):
                yes = outcome(rt, fits[box], tuple_(*given))
                assert yes != outcome(rt, fits[box], tuple_(*given[:-2], given[-2] + 1, given[-1])), (box, given)
                for x in (rnd.randrange(-q, q + 1) * d, rnd.randrange(-(1 << n - 1), 1 << n - 1)):
                    left, right = (outcome(rt, side, tuple_(*given, x)) for side in sides[rule])
                    assert left == right, (rule, given, x)
