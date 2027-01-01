"""The worlds of lean/programs and lean/steps, where the laws about programs and their steps hold. Lean isn't needed: checked.txt there says what it has checked. With Lean at hand, it checks again"""
import os
import re
import shutil
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools'))
import programs_in_lean as tool


@pytest.mark.parametrize('world, least', [('programs', 117), ('steps', 141)])
def test_lean_has_checked_what_the_laws_say_now(world, least):
    definitions, laws = tool.written(world)
    assert len(laws) >= least and tool.noted(world, definitions, laws) == tool.text(world, 'checked.txt'), 'a law, the world or a proof has changed: python3 tools/programs_in_lean.py check DIR note'


@pytest.mark.skipif(not (shutil.which('lean') and os.environ.get('LEAN_PATH')), reason='needs Lean and mathlib')
@pytest.mark.parametrize('world', ['programs', 'steps'])
def test_lean_checks_it(world, tmp_path):
    assert tool.check(world, str(tmp_path)) == ''


def test_what_rice_supposes_is_left_out():
    left = [f'{name}: {law}' for name in [x for w in tool.WORLDS.values() for x in w] for law in re.findall(r'^rule (\S+)', tool.source(name), re.M) if tool.SUPPOSED.match(f'{name}: {law}')]
    assert len(left) == 9 and all(x.startswith('computer/rice') for x in left)
