"""The laws nearest the end of zeros/ in Lean. Lean itself isn't needed here: lean/zeros/checked.txt says what it has checked, and this test compares. With Lean at hand, and LEAN_PATH as in
lean/zeros/README.md, it checks again, in four minutes. Needs Chyp in PYTHONPATH."""
import os
import re
import shutil
import subprocess
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
pytest.importorskip('chyp.parser')
import zeros_in_lean       # noqa: E402


def test_lean_has_checked_what_the_laws_say_now():
    """if this fails, a law, a definition or a proof has changed: run `tools/zeros_in_lean.py note FILE`"""
    assert zeros_in_lean.part('checked.txt') == zeros_in_lean.line(*zeros_in_lean.written())


def test_each_granted_law_is_there():
    text, proved = zeros_in_lean.written()
    for g in 'functional_equation', 'zeta_zeros', 'bound_from_remainder', 'one_sided_criterion':
        with open(os.path.join(HERE, 'granted', g + '.chyp')) as f:
            laws = [n for n in re.findall(r'(?m)^rule (\S+)', f.read()) if not n.startswith(('dup.', 'drop.'))]
        assert laws and set(laws) <= set(proved)
    assert 'def law_riemann : Prop := ∀ x0 : ℝ, (b_or (b_and (b_vanishes b_zeta x0) (b_and (b_not (b_even_negative x0)) (b_not (b_is_one x0)))) (b_on_line x0)) = (b_on_line x0)' in text
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text)


@pytest.mark.skipif(not shutil.which('lean') or 'TauCeti' not in os.environ.get('LEAN_PATH', ''), reason='Lean and the proof of 2026 are not here')
def test_lean(tmp_path):
    p = subprocess.run([sys.executable, os.path.join(HERE, 'tools', 'zeros_in_lean.py'), 'check', str(tmp_path / 'Zeros.lean')], capture_output=True, text=True)
    assert p.returncode == 0 and 'Lean proves all 10' in p.stdout, p.stdout + p.stderr
