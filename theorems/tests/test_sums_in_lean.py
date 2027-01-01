"""The world of lean/sums, where the laws about sums, lenses, arrays, modules, finite sets and steps hold. Lean isn't needed: lean/sums/checked.txt says what it has checked. With Lean at hand, it checks again"""
import os
import shutil
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools'))
import sums_in_lean as tool


def test_lean_has_checked_what_the_laws_say_now():
    definitions, laws = tool.written()
    assert len(laws) >= 203 and tool.noted(definitions, laws) == tool.text('checked.txt'), 'a law, the world or a proof has changed: python3 tools/sums_in_lean.py check DIR note'


@pytest.mark.skipif(not (shutil.which('lean') and os.environ.get('LEAN_PATH')), reason='needs Lean and mathlib')
def test_lean_checks_it(tmp_path):
    assert tool.check(str(tmp_path)) == ''
