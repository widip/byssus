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
         'digits': ['low_by_digits', 'high_by_digits'], 'optimize': ['low_rem', 'low_high'], 'carry': ['zero8_carries'], 'division32': ['rem_is_short'],
         'floor': ['floor_by_magic', 'floor_by_shift', 'left_by_mask', 'left_by_div'],
         '../registers/width': ['udiv32_wide', 'urem32_wide', 'zero_udiv64', 'zero_urem64_l', 'zero_urem64_r']}          # what is assumed there; the other rules have their proof in the same file
PROOFS = {'optimize': 'small', 'carry': 'small', '../registers/width': 'division32'}                                          # the others: in the file of the same name


def path(name):
    return os.path.normpath(os.path.join(PRELUDE, name + '.chyp'))


@pytest.mark.parametrize('name', RULES)
def test_every_rule_is_proved_and_says_the_same(name):
    proofs = path('x86/arithmetic/derived/' + PROOFS.get(name, name))
    r = check_file(proofs, again=False)             # what it rests on is checked too, but not again for each of these files
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert set(RULES[name]) <= {p.name for p in r.proofs}
    given, proved = load(path('x86/arithmetic/' + name)), load(proofs)
    done = {p.name for p in check_file(path('x86/arithmetic/' + name), again=False).proofs}
    here = [n for n in given.state.rules if given.state.where.get(n, ('',))[0] == given.path and n not in done]
    assert [n for n in here if not n.endswith('_def')] == RULES[name]
    for rule in here:                                                                  # the definitions too
        a, b = given.state.rules[rule], proved.state.rules[rule]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), rule


def test_no_size_is_written_in_the_general_files():
    for name in ('category/numbers/derived/quotients', 'machine/derived/division', 'machine/derived/signed', 'machine/derived/shifted', 'machine/derived/remainders', 'machine/derived/multiples', 'machine/derived/divides',
                 'machine/derived/carries', 'machine/derived/digits', 'machine/derived/narrow', 'machine/derived/floor'):
        assert not re.search(r'n\.(31|32|63|64|2147483648|4294967296|9223372036854775808|18446744073709551616)\b', open(path(name)).read())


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


def test_dividing_half_words_of_other_sizes():
    """machine/derived/narrow.chyp with words of 4 to 128 bits: the test in front holds, and the two sides are the same, also after dividing by 0."""
    prog = load(path('machine/derived/narrow'))
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    names = ['word.half_udiv', 'word.half_urem', 'word.half_urem_by', 'word.half_udiv_in', 'word.half_urem_in']
    sides = {name: [tr.translate('?', g) for r in [prog.state.rules[name]] for g in (r.lhs, r.rhs)] for name in names}
    rnd = random.Random(1)
    for h in (2, 4, 8, 16, 32, 64):
        for _ in range(150):
            x, y = (rnd.choice((0, 1, -1, 1 << h, (1 << h) - 1, rnd.randrange(-1 << 2 * h, 1 << 2 * h), rnd.randrange(1 << h))) for _ in 'xy')
            for name, (left, right) in sides.items():
                a, b, c, d = (outcome(rt, side, (2 * h, (h, (x, (y, z))))) for side in (left, right) for z in ('no', 'yes'))
                assert a == b == c == d, (name, h, x, y)                    # the same for every z: so it is not z that comes out
    for n, h in ((64, 31), (63, 32), (64, 0)):                              # not two halves: nothing is claimed
        assert outcome(rt, sides['word.half_udiv'][0], (n, (h, (9, (2, 5))))) == outcome(rt, sides['word.half_udiv'][1], (n, (h, (9, (2, 5)))))
