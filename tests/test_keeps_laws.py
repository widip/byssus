"""`byssus laws`: a change of the program can't get past its laws."""
import os

import pytest

from byssus.cli import main

PROGRAM = '# the program\nimport lib.run\ndef both = add ; add\n'
LAWS = 'import program\nimport given\nrule both_right : both = wanted\n'
GIVEN = 'import lib.laws\ndef wanted = id * add ; add\nrule regroup : add * id ; add = id * add ; add\n'
PROGRAM = PROGRAM.replace('add ; add', 'add * id ; add')
PROOF = '''import program
import given
rewrite both_right :
  both
  = add * id ; add by both_def
  = id * add ; add by regroup
  = wanted by -wanted_def
'''


@pytest.fixture
def laws(tmp_path, capsys):
    def run(*args, **files):
        for name, text in {**dict(program=PROGRAM, laws=LAWS, given=GIVEN, proof=PROOF), **files}.items():
            path = tmp_path / f'{name}.chyp'
            path.write_text(text) if text else path.unlink(missing_ok=True)
        code = main(['laws', str(tmp_path), *args])
        out = capsys.readouterr().out.strip().splitlines()
        assert (code == 0) == out[-1].startswith('PROVED  ')
        return '\n'.join(out)
    return run


def test_proved(laws):
    assert laws().startswith('PROVED  all 1 law, in ')
    # a comment in the program or the proof changes nothing that people have to read
    seal = laws()[-17:-1]
    assert laws('--seal', seal, program=PROGRAM + '# more\n', proof=PROOF + '# more\n').startswith('PROVED')


def test_changed_program(laws):
    assert 'does not hold' in laws(program=PROGRAM.replace('; add', '; mul'))


@pytest.mark.parametrize('laws_, given, seen', [
    (LAWS.replace('= wanted', '= both'), GIVEN, 'the laws are not the ones that were sealed'),
    (LAWS, GIVEN.replace('def wanted = id * add ; add', 'def wanted = add * id ; add'), 'the laws are not the ones that were sealed'),
])
def test_changed_laws(laws, laws_, given, seen):
    assert seen in laws('--seal', laws()[-17:-1], laws=laws_, given=given)


@pytest.mark.parametrize('files, seen', [
    (dict(proof=''), 'there is no proof.chyp'),
    (dict(proof='import program\n'), 'NOT PROVED  1 of 1 law: both_right'),
    (dict(proof='import laws\n'), 'would prove themselves'),
    (dict(proof='import program\nimport given\nrule both_right : both = wanted\n'), 'has no proof'),
    (dict(proof='import program\nimport given\nrewrite both_right :\n  wanted\n  = id * add ; add by wanted_def\n'), 'something else is proved'),
    # an assumption, in the proof or in the program
    (dict(proof='import program\nimport given\nrule trust_me : both = wanted\nrewrite both_right :\n  both\n  = wanted by trust_me\n'), 'Only given.chyp may'),
    (dict(program=PROGRAM + 'rule sure : add * id ; add = id * add ; add\n', proof=PROOF.replace('by regroup', 'by sure')), 'Only given.chyp may'),
    # a box of the law with another meaning in the proof
    (dict(proof='import program\ndef wanted = add * id ; add\nrewrite both_right :\n  both\n  = add * id ; add by both_def\n  = wanted by -wanted_def\n'),
     'wanted is another box'),
    # a second meaning for a box of byssus, or for one of the laws
    (dict(program=PROGRAM + 'def add = del * del ; n.0\n'), 'is a box of byssus'),
    (dict(program=PROGRAM + 'def wanted = add * id ; add\n'), 'already defined'),
])
def test_ways_around(laws, files, seen):
    text = laws(**files)
    assert 'NOT PROVED' in text and seen in text


def test_changed_library(laws, tmp_path, capsys):
    main(['new', str(tmp_path)])
    capsys.readouterr()
    assert laws().startswith('PROVED')
    with open(tmp_path / 'lib' / 'laws.chyp', 'a') as f:
        f.write('\nrule all_the_same : id = del ; n.0\n')
    assert 'is not as byssus ships it' in laws()
