"""Theories that must not meet. In arrays/jagged every value can be a number (0 + x = x for each x), and a picked row is "one after another" again.
With "the value at a place" as a map, which algebra/sums has, a sequence could be read at itself, and x = y would likely follow, as it did once."""
import functools
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


@functools.cache
def below(name):
    there = ROOT / (name.replace('.', '/') + '.chyp')
    own = re.findall(r'(?m)^import (\S+)', there.read_text()) if there.exists() else []
    return frozenset([name]).union(*map(below, own))


def having(files, part):
    return {f for f in files if any(x.startswith(part + '.') or x == part for x in below(f))}


def test_no_theory_runs_any_program_and_erases_runs():
    """core/programs can run any program, also one that never ends. unification/machine lets a choice erase a run. With both, x = y (tests/contradictions/liar.chyp)."""
    files = ['.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in ROOT.rglob('*.chyp') if 'tests' not in p.parts]
    runs, erases = having(files, 'core.programs'), having(files, 'unification.machine')
    assert runs and erases and not runs & erases


def test_no_theory_has_sums_and_jagged_arrays():
    files = ['.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in ROOT.rglob('*.chyp') if 'tests' not in p.parts]
    sums, jagged = having(files, 'algebra.sums'), having(files, 'arrays.jagged')
    assert sums and jagged and not sums & jagged
