"""tools/upstream_check.py must refuse what Chyp alone lets through. Needs Chyp in PYTHONPATH."""
import os
import subprocess
import sys

import pytest

pytest.importorskip('chyp.parser', reason='needs https://github.com/akissinger/chyp in PYTHONPATH')
TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools', 'upstream_check.py')
BOXES = 'gen n.0 : 0 -> 1\ngen n.1 : 0 -> 1\ngen f : 0 -> 1\n'


def run(folder, files, *args):
    for name, text in files.items():
        (folder / name).write_text(text)
    r = subprocess.run([sys.executable, TOOL, *args, str(folder / list(files)[-1])], capture_output=True, text=True)
    assert not r.stderr, r.stderr
    return r.returncode == 0, r.stdout


def test_a_proof_that_holds(tmp_path):
    ok, said = run(tmp_path, {'a.chyp': BOXES + 'def f = n.0\n', 'p.chyp': 'import a\nimport a\nrewrite r : f = n.0 by f_def\n'})
    assert ok and 'proves, at the end: f = n.0' in said and 'takes 0 rules on trust' in said


@pytest.mark.parametrize('proof', [
    'rewrite r : n.0 = n.1',
    'rewrite r : n.0 = n.1 by f_def',
    'theorem r : n.0 = n.0',
    'theorem r : n.0 = n.1 proof qed',
    'rewrite r : n.0 = n.1 by nothing',
    '# only a comment',
])
def test_proofs_that_do_not_hold(tmp_path, proof):
    assert not run(tmp_path, {'p.chyp': BOXES + 'def f = n.0\n' + proof + '\n'})[0]


def test_a_false_proof_in_an_imported_file(tmp_path):
    ok, said = run(tmp_path, {'a.chyp': BOXES + 'rewrite lie : n.0 = n.1\n', 'b.chyp': 'import a\n',
                              'p.chyp': 'import b\nrewrite r : n.0 = n.1 by lie\n'})
    assert not ok and 'a.chyp:4: this step does not hold' in said


@pytest.mark.parametrize('two', ['def f = n.0\ndef f = n.1', 'let g = n.0\ndef g = n.1', 'rule a : f = n.0\nrule a : f = n.1'])
def test_two_statements_with_one_name(tmp_path, two):
    ok, said = run(tmp_path, {'p.chyp': BOXES + two + '\nrewrite r : n.0 = n.0\n'})
    assert not ok and 'is something else in' in said


def test_the_proof_is_about_the_program(tmp_path):
    proof = BOXES + 'gen f0 : 0 -> 1\nrule f_spec : f = f0\nrule f0_is : f0 = n.0\ntheorem f_def : f = n.0\nproof\n  rewrite LHS\n    = f0 by f_spec\n    = n.0 by f0_is\nqed\n'
    ok, said = run(tmp_path, {'f.chyp': BOXES + 'def f = n.0\n', 'f_proof.chyp': proof})
    assert ok and 'is about the definitions in' in said, said
    ok, said = run(tmp_path, {'f.chyp': BOXES + 'def f = n.1\n', 'f_proof.chyp': proof})
    assert not ok and 'the proof is not about this definition of f' in said


def test_what_is_taken_on_trust_is_shown(tmp_path):
    ok, said = run(tmp_path, {'a.chyp': BOXES + 'rule cheat : n.0 = n.1\ndef f = n.0\nrewrite more : f = n.0 by f_def\n',
                              'p.chyp': 'import a\nrewrite r : n.0 = n.1 by cheat\n'}, '--rules')
    assert ok and 'takes 1 rules on trust: 0 in this file, 1 in what it imports' in said
    assert 'a.chyp:4: rule cheat : n.0 = n.1' in said


def test_one_statement_with_two_proofs(tmp_path):
    a = BOXES + 'def f = n.0\nrewrite r : f = n.0 by f_def\n'
    ok, said = run(tmp_path, {'a.chyp': a, 'p.chyp': 'import a\nrewrite r : f = n.0 by simp(f_def)\nrewrite s : f = n.0 by r\n'})
    assert ok and 'takes 0 rules on trust' in said
    # the import only assumes it, so proving it with itself leaves it on trust
    ok, said = run(tmp_path, {'a.chyp': BOXES + 'rule r : f = n.1\n', 'p.chyp': 'import a\nrewrite r : f = n.1 by r\n'})
    assert ok and 'takes 1 rules on trust' in said
    ok, said = run(tmp_path, {'a.chyp': a, 'p.chyp': 'import a\nrewrite r : f = f by f_def = f by -f_def\n'})
    assert not ok and 'is something else in' in said
    # the same diagram, written in another way
    g = BOXES + 'gen g : 2 -> 2\nrule r : sw ; g = g\n'
    for text, good in (('sw[1, 0] ; g = id * id ; g', True), ('g = sw ; g', False)):
        ok, said = run(tmp_path, {'a.chyp': g, 'p.chyp': f'import a\nrule r : {text}\ndef f = n.0\nrewrite s : f = n.0 by f_def\n'})
        assert ok == good and good != ('is something else in' in said)
