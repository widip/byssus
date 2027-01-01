"""Laws that were once false for numbers above 64 bits, and the proofs of 0 = 1 that they allowed."""
import random
import shutil

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.specialize import PRELUDE
from test_o3_rules import rules
from edges import BEYOND, EDGES

# x & x = x, of 2^63, which no register holds
WORD = """import lib.laws
import lib.x86.arithmetic.optimize
gen n.9223372036854775808 : 0 -> 1
gen n.m9223372036854775808 : 0 -> 1
rule copy_n.9223372036854775808 : n.9223372036854775808 ; copy = n.9223372036854775808 * n.9223372036854775808
rule and_big : n.9223372036854775808 * n.9223372036854775808 ; x86_and = n.9223372036854775808
rule low_big : n.9223372036854775808 ; x86_low64 = n.m9223372036854775808
rule eq_big  : n.9223372036854775808 * n.9223372036854775808 ; eq = n.1
rule eq_not  : n.m9223372036854775808 * n.9223372036854775808 ; eq = n.0
rewrite zero_is_one : n.0
  = n.m9223372036854775808 * n.9223372036854775808 ; eq by -eq_not
  = (n.9223372036854775808 ; x86_low64) * n.9223372036854775808 ; eq by -low_big
  = (n.9223372036854775808 ; copy ; x86_and) * n.9223372036854775808 ; eq by -and_same
  = (n.9223372036854775808 * n.9223372036854775808 ; x86_and) * n.9223372036854775808 ; eq by copy_n.9223372036854775808
  = n.9223372036854775808 * n.9223372036854775808 ; eq by and_big
  = n.1 by eq_big
"""
# x / -3 is not x / 3
DIVISOR = """import lib.laws
import lib.x86.arithmetic.division
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.6 : 0 -> 1
gen n.3 : 0 -> 1
gen n.m3 : 0 -> 1
gen n.m2 : 0 -> 1
gen n.m6148914691236517206 : 0 -> 1
rule fits     : n.m3 * n.m6148914691236517206 * n.0 ; x86_fits_div = n.1
rule fast     : n.6 * n.m6148914691236517206 * n.0 ; x86_by_magic = n.3
rule slow     : n.6 * n.m3 ; x86_div = n.m2
rule low_6    : n.6 ; x86_low64 = n.6
rule copy_6   : n.6 ; copy = n.6 * n.6
rule copy_m3  : n.m3 ; copy = n.m3 * n.m3
rule copy_m   : n.m6148914691236517206 ; copy = n.m6148914691236517206 * n.m6148914691236517206
rule del_m    : n.m6148914691236517206 ; del = id0
rule del_m2   : n.m2 ; del = id0
rule eq_3     : n.3 * n.3 ; eq = n.1
rule eq_m2    : n.m2 * n.3 ; eq = n.0
rewrite zero_is_one : n.0
  = n.m2 * n.3 ; eq by -eq_m2
  = (n.6 * n.m3 ; x86_div) * n.3 ; eq by -slow
  = ((n.6 ; x86_low64) * n.m3 ; x86_div) * n.3 ; eq by -low_6
  = ((n.6 ; x86_low64) * n.m3 * n.m6148914691236517206 ; x86_div * del) * n.3 ; eq by -del_m
  = ((n.6 ; x86_low64) * n.m3 * n.m6148914691236517206 * n.0 ; x86_div * del * del) * n.3 ; eq by -del_n0
  = ((n.m3 ; copy) * (n.m6148914691236517206 ; copy) * (n.0 ; copy) * (n.6 ; x86_low64 ; copy) ; sw[0, 2, 4, 6, 3, 5, 7, 1] ; x86_fits_div * x86_by_magic * x86_div ; ite) * n.3 ; eq by div_by_magic
  = ((n.m3 ; copy) * (n.m6148914691236517206 ; copy) * (n.0 ; copy) * (n.6 ; copy) ; sw[0, 2, 4, 6, 3, 5, 7, 1] ; x86_fits_div * x86_by_magic * x86_div ; ite) * n.3 ; eq by low_6
  = ((n.m3 ; copy) * n.m6148914691236517206 * n.m6148914691236517206 * (n.0 ; copy) * (n.6 ; copy) ; sw[0, 2, 4, 6, 3, 5, 7, 1] ; x86_fits_div * x86_by_magic * x86_div ; ite) * n.3 ; eq by copy_m
  = ((n.m3 ; copy) * n.m6148914691236517206 * n.m6148914691236517206 * n.0 * n.0 * (n.6 ; copy) ; sw[0, 2, 4, 6, 3, 5, 7, 1] ; x86_fits_div * x86_by_magic * x86_div ; ite) * n.3 ; eq by copy_n0
  = ((n.m3 ; copy) * n.m6148914691236517206 * n.m6148914691236517206 * n.0 * n.0 * n.6 * n.6 ; sw[0, 2, 4, 6, 3, 5, 7, 1] ; x86_fits_div * x86_by_magic * x86_div ; ite) * n.3 ; eq by copy_6
  = (n.m3 * n.m3 * n.m6148914691236517206 * n.m6148914691236517206 * n.0 * n.0 * n.6 * n.6 ; sw[0, 2, 4, 6, 3, 5, 7, 1] ; x86_fits_div * x86_by_magic * x86_div ; ite) * n.3 ; eq by copy_m3
  = (n.1 * (n.6 * n.m6148914691236517206 * n.0 ; x86_by_magic) * (n.6 * n.m3 ; x86_div) ; ite) * n.3 ; eq by fits
  = (n.6 * n.m6148914691236517206 * n.0 ; x86_by_magic) * (n.6 * n.m3 ; x86_div ; del) * n.3 ; eq by ite_1
  = (n.6 * n.m6148914691236517206 * n.0 ; x86_by_magic) * (n.m2 ; del) * n.3 ; eq by slow
  = n.3 * (n.m2 ; del) * n.3 ; eq by fast
  = n.3 * n.3 ; eq by del_m2
  = n.1 by eq_3
"""
FIXED = {
    'logical/same': ['and_same', 'or_same'],
    'registers/width': ['low64_sar64', 'wide_sign64', 'wide64_low_r'],
    'arithmetic/division': ['sign_top', 'div_by_magic', 'udiv_by_magic', 'urem_by_div'],
    'flags/ranges': ['range_shr64_x', 'range_udiv64', 'fits_urem64', 'range_when_not_less'],
    'arithmetic/pick': ['pick_div', 'pick_rem'],
}
# f(x) = (x + 1) & (x + 1)
AND = "\t.globl\tf\nf:\n\tleaq\t1(%rdi), %rax\n\tandq\t%rax, %rax\n\tret\n"


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


@pytest.mark.parametrize('proof', [WORD, DIVISOR])
def test_zero_is_not_one(work, proof):
    (work / 'zero.chyp').write_text(proof)
    r = check_file(str(work / 'zero.chyp'))
    assert not r.ok
    assert not r.proofs[0].ok or 'rule fits is false' in str(r.errors)


@pytest.mark.parametrize('name', FIXED)
def test_the_fixed_laws_hold_for_all_numbers(name):
    rt, both = rules(name)
    rng = random.Random(3)
    for rule in FIXED[name]:
        for _ in range(400):
            args = [rng.choice([0, 1, 2, 3, -1, -3, *EDGES, *BEYOND, rng.getrandbits(70) - 2**69]) for _ in rt.prog.state.rules[rule].lhs.inputs()]
            left, right = both(rule, args)
            assert left == right, (rule, args)


def test_check_finds_a_law_that_only_registers_obey(work):
    """It did not when its samples stopped at 64 bits."""
    (work / 'word.chyp').write_text("""import lib.laws
import lib.x86
rule same : copy ; x86_and = id
rewrite twice : copy ; x86_and = id by same
""")
    assert not check_file(str(work / 'word.chyp')).ok


def test_a_value_of_64_bits_needs_no_cut(work):
    """and_same asks for the cut x86_low64. words.py proves that the result of leaq has it already."""
    (work / 'f.s').write_text(AND)
    assert main(['optimize', str(work / 'f.s'), 'f', '--as', 'fast']) == 0
    proof = (work / 'fast_proof.chyp').read_text()
    assert 'andq' not in (work / 'fast.s').read_text()
    assert 'and_same_x86_add64' in proof and check_file(str(work / 'fast_proof.chyp')).ok
