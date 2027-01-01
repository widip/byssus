"""The laws about numbers in Lean. Lean itself isn't needed here: lean/checked.txt says what it has checked, and this test compares. With Lean at hand, it checks again. Needs Chyp in
PYTHONPATH, and takes about half a minute."""
import functools
import os
import re
import shutil
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
pytest.importorskip('pysat'); pytest.importorskip('numpy')   # small_worlds needs both
import in_lean
import small_worlds


@functools.cache
def now(): return in_lean.write(None, in_lean.theories())


def test_lean_has_checked_what_the_laws_say_now():
    """if this fails, a law about numbers is new or has changed. Run `tools/in_lean.py check DIR note`; the law may need a proof in lean/proofs.txt, or it is false"""
    was = in_lean.checked()
    assert {t: in_lean.line(*found) for t, found in now().items()} == was


def test_what_is_believed():
    """a few results are taken on trust, and most theories don't need them"""
    need = {t: on for t, (_, _, on) in now().items() if on}
    assert set(need) <= {*in_lean.ALONE, 'primes/chen', 'primes/class_bounds', 'primes/goldbach_follows', 'primes/sums_of_primes', 'primes/ternary', 'primes/ternary_grh', 'primes/three_primes'} and set().union(*need.values()) == set(in_lean.BELIEVED)
    base = open(os.path.join(in_lean.HERE, 'base.txt'), encoding='utf-8').read()
    for name in in_lean.BELIEVED: assert len(re.findall(rf'(?m)^def {name} : Prop', base)) == 1
    for file in 'base.txt', 'boxes.txt', 'mertens.txt', 'proofs.txt':                      # nothing that lets Lean believe more
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', open(os.path.join(in_lean.HERE, file), encoding='utf-8').read())


@pytest.mark.parametrize('law, says', [
    ('![X0,X1,X2]: (f_plus(X0,X1)=f_plus(X1,X0))', '∀ x0 x1 : ℕ+, b_plus x0 x1 = b_plus x1 x0'),
    ('![X0,X1]: (((p_two(X1))) <=> (?[Z0]: (p_one(Z0) & f_plus(Z0,Z0)=X1)))', '∀ x1 : ℕ+, ((b_two = x1) ↔ (∃ z0 : ℕ+, b_one = z0 ∧ b_plus z0 z0 = x1))')])
def test_how_a_law_is_written(law, says): assert in_lean.Writer({}).law(in_lean.used_only(small_worlds.parse(law))) == says


def test_two_boxes_with_one_name():
    w = in_lean.Writer({})
    assert [w.box('f_half', 1), w.box('f_half', 3), w.box('f_half', 1), w.box('f_copy_2e_turned', 1)] == ['b_half', 'b_half_3', 'b_half', 'b_copy_turned']


@pytest.mark.skipif(not shutil.which('lean') or 'LEAN_PATH' not in os.environ, reason='Lean and mathlib are not here')
def test_lean(tmp_path):
    in_lean.write(str(tmp_path), in_lean.theories())
    errors, axioms = in_lean.check(str(tmp_path))
    assert not errors and set(axioms) == set(now()) and set().union(*axioms.values()) == {'propext', 'Classical.choice', 'Quot.sound'}
    laws = tmp_path / 'Laws.lean'                                           # and a false law is refused
    true = laws.read_text(encoding='utf-8'); false = true.replace('b_plus (b_factorial x0) b_one', 'b_plus (b_factorial x0) b_two')
    assert false != true
    laws.write_text(false, encoding='utf-8')
    assert any('wilson' in e or 'Hand.lean' in e for e in in_lean.check(str(tmp_path))[0])
