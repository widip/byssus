"""Steps that erase a program that may never end: Chyp accepts them, `byssus check` must not. What README says about the proofs in examples/."""
import subprocess
import sys
from pathlib import Path

import pytest

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
REFUSED = 'from-python/isomorphism_proof.chyp'
PROOFS = sorted(p.relative_to(EXAMPLES).as_posix() for p in [*EXAMPLES.glob('*/*_proof.chyp'), *EXAMPLES.glob('linux/*_run.chyp')])


def check(name: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, '-m', 'byssus', 'check', EXAMPLES / name], capture_output=True, text=True, cwd=EXAMPLES.parent)


@pytest.mark.parametrize('name, why', [('unsound/zero_is_one.chyp', 'erases forever, which is not known to end'), ('unsound/x_is_y.chyp', 'it may never end')])
def test_false_proofs_are_refused(name, why):
    done = check(name)
    assert done.returncode and why in done.stdout


def test_every_step_of_x_is_y_holds():
    """So it is only the erasing that is wrong, and Chyp, which doesn't look at it, accepts the file."""
    assert '13 of 13 proofs hold' in check('unsound/x_is_y.chyp').stdout


def test_one_of_the_sixteen_is_refused():
    assert len(PROOFS) == 16 and REFUSED in PROOFS


@pytest.mark.parametrize('name', PROOFS)
def test_the_proofs_in_examples(name):
    done = check(name)
    assert bool(done.returncode) == (name == REFUSED), done.stdout
    if name == REFUSED:
        assert '52 of 52 proofs hold' in done.stdout
