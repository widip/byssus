"""The rules about numbers, tried on every input at once by z3 (`pip install z3-solver`).

This is what 60 samples of `byssus check` cannot see: a rule that is false for one number in a
billion. With 100 bits a rule also has to hold for numbers that no register can hold.
"""
import os

import pytest

pytest.importorskip('z3')
from z3_laws import PRELUDE, File, Unsup, prove  # noqa: E402

# in lib/x86/: how many rules it proves, at least
FILES = {'registers/width': 144, 'flags/tests': 22, 'flags/choices': 11, 'flags/ranges': 71, 'flags/laws': 199, 'flags/paths': 5, 'flags/parity': 5, 'flags/pick': 21, 'flags/pick_checked': 20,
         'memory/optimize': 0, 'memory/overlap': 3, 'memory/pointers': 6, 'memory/pick': 12, 'memory/pick_checked': 12,
         'arithmetic/optimize': 7, 'arithmetic/multiples': 1, 'arithmetic/division': 1, 'arithmetic/division32': 40, 'arithmetic/digits': 3, 'arithmetic/products': 5,
         'arithmetic/sums': 3, 'arithmetic/widen': 3, 'arithmetic/carry': 34, 'arithmetic/pick': 14, 'arithmetic/pick_checked': 5, 'arithmetic/floor': 0,
         'logical/optimize': 11, 'logical/same': 10, 'logical/equal': 25, 'logical/pick_checked': 9,
         'shift/equal': 7, 'shift/optimize': 17, 'shift/none': 2, 'shift/pick': 12, 'shift/pick_times': 62, 'shift/pick_checked': 8,
         'bit/optimize': 14, 'bit/count': 2, 'bit/pick': 11, 'bmi/optimize': 12, 'bmi/pick': 11,
         'address/pick': 4, 'transfer/optimize': 4, 'transfer/pick': 9, 'transfer/pick_checked': 12, 'vector/lanes': 19}
WRONG = """import lib.x86.pick
import lib.x86.vector.lanes
gen n.63 : 0 -> 1
rule high_bits : x86_low32 * id ; x86_add64 ; x86_low64 = x86_add64
rule sign : x86_zero32 ; x86_low64 = x86_low32
rule halves : x86_wide32 ; x86_upper32 = del * x86_low32
rule turned : sw ; x86.cmpq ; x86.if_l = x86.cmpq ; x86.if_l
rule two_places : id * id * x86_store64 ; x86_store64 = del * del * x86_store64
rule load_short : id * copy * id ; sw * id * id ; id * x86_store32 ; x86_load32 = id * del * del
rule no_sign : x86_below = x86_less
"""


@pytest.mark.parametrize('width', [64, 100])
@pytest.mark.parametrize('name', FILES)
def test_no_rule_is_false(name, width):
    f = File(os.path.join(PRELUDE, 'x86', name + '.chyp'))
    proved, unknown = 0, []
    for n in f.rules:
        try:
            verdict, at = prove(f, n, width, timeout=1000)
        except Unsup:
            continue
        assert verdict != 'FALSE', (n, at)
        proved += verdict == 'proved'
        unknown += [n] * (verdict not in ('proved', 'FALSE'))
    if width == 64 and proved < FILES[name]:         # one second is short on a busy machine
        for n in unknown:
            verdict, at = prove(f, n, width, timeout=15_000)
            assert verdict != 'FALSE', (n, at)
            proved += verdict == 'proved'
            if proved >= FILES[name]:
                break
    assert width > 64 or proved >= FILES[name]


def test_wrong_rules_are_refused(tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'wrong.chyp').write_text(WRONG)
    f = File(str(tmp_path / 'wrong.chyp'))
    assert len(f.rules) == 7
    for n in f.rules:
        assert prove(f, n)[0] == 'FALSE', n


def test_distances_between_places():
    """One second is too short to find out about this rule: it was false for a number of bytes above 2^64."""
    f = File(os.path.join(PRELUDE, 'x86', 'memory', 'overlap.chyp'))
    left, right = f.both('apart_same', [8655918483806093312, 874096102360458113, 316912650057665030510568931330,
                                        112611494042615169, -233589550177277824])
    assert left == right
    assert prove(f, 'apart_same', 100, timeout=120_000)[0] == 'proved'
