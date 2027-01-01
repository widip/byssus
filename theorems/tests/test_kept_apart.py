"""Two theories that must not meet. In arrays/jagged every value can be a number (0 + x = x for each x), and a picked row is "one after another" again.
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


def test_no_theory_has_sums_and_jagged_arrays():
    files = ['.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in ROOT.rglob('*.chyp') if 'tests' not in p.parts]
    sums, jagged = ({f for f in files if any(x.startswith(part + '.') for x in below(f))} for part in ('algebra.sums', 'arrays.jagged'))
    assert sums and jagged and not sums & jagged
