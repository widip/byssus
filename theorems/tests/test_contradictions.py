"""Proofs that all values are the same, made from laws that this library once assumed. Chyp must refuse each of them now.

A proof here has to name only what the library still has, or its refusal would say nothing. If a box gets another name, change it here too."""
import glob
import os

import pytest

pytest.importorskip('chyp', reason='needs the folder of Chyp in PYTHONPATH')
from chyp import parser, checker       # noqa: E402  parser first: chyp's modules import each other
from chyp.parts import Part, ProofStepPart, TheoremPart       # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def steps_of(text):
    state = parser.parse(text, os.path.join(ROOT, 'piece.chyp'))
    checker.check(state)
    steps = [p for p in state.parts if isinstance(p, (ProofStepPart, TheoremPart))]
    problems = [m for _, _, m in state.errors if not m.endswith('already defined.')]
    assert steps, problems
    return steps, problems


@pytest.mark.parametrize('path', sorted(glob.glob(os.path.join(HERE, 'contradictions', '*.chyp'))), ids=os.path.basename)
def test_chyp_refuses(path):
    steps, _ = steps_of(open(path).read())
    assert any(p.status != Part.VALID for p in steps), 'the library assumes something false: x = y follows for all values'


def test_why_only_named_programs_are_called():
    """If a program in unification/ could call any program, the liar would be one, and Chyp would accept x = y."""
    text = open(os.path.join(HERE, 'contradictions', 'liar.chyp')).read()
    law = 'rule calls_any : id * id ; call = id * id ; run\n'
    steps, problems = steps_of(text.replace('def one =', law + 'def one =', 1).replace('run_call.of', 'run_call.of, calls_any'))
    assert not problems and all(p.status == Part.VALID for p in steps)
