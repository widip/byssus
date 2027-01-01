"""The laws of granted/digits, about the binary digits of whole numbers, and `and_by_2` to `and_by_65536`, which follow from them: both sides are run on many numbers."""
import random

from byssus.check import outcome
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
