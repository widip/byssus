"""`byssus moves`: a proof as a diagram, and the laws that match it."""
import os
import re
import shutil

import pytest

from byssus.files import Problem
from byssus.loader import check_proofs, load
from byssus.cli import main
from byssus.moves import drawings, moves, openable, take, text_picture, unfolded, work
from byssus.specialize import PRELUDE

START = '''import lib.laws
import lib.loops

def double = copy ; add

rewrite double_add :
  add ; double
'''
GOAL = 'double * double ; add'
STEPS = [('double_def', ()), ('copy_add', ()), ('-regroup_add', ()), ('regroup_add', (3, 4)), ('turn_add', (3,)),
         ('-regroup_add', (3, 4)), ('regroup_add', (4, 5)), ('-double_def', ()), ('-double_def', ())]


@pytest.fixture
def proof(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    path = tmp_path / 'twice.chyp'
    path.write_text(START + '\ndef after = double\n')
    return str(path)


def test_a_proof_made_of_moves_is_checked(proof):
    for i, (rule, near) in enumerate(STEPS):
        w = work(proof, 'double_add', GOAL)
        assert w.steps == i
        found = moves(w, near, [rule])
        assert found[0].done == (i == len(STEPS) - 1)
        take(w, found[0])
    prog = load(proof)
    assert not prog.errors and 'after' in prog.defs
    assert [r.ok for r in check_proofs(prog.state)] == [True]


def test_every_move_is_a_step_that_chyp_accepts(proof):
    for rule, near in STEPS[:3]:
        take(w := work(proof, 'double_add'), moves(w, near, [rule])[0])
    with open(proof) as f:
        before = f.read()
    count = len(moves(work(proof, 'double_add')))
    assert count > 5
    for i in range(count):
        w = work(proof, 'double_add')
        take(w, moves(w)[i])
        assert all(r.ok for r in check_proofs(load(proof).state))
        with open(proof, 'w') as f:
            f.write(before)


def test_what_kind_of_law_is_missing(proof, capsys):
    """Copies, erasures and definitions never change the drawing of the goal, so once a proof has it, it keeps it."""
    seen = []
    for rule, near in STEPS:
        w = work(proof, 'double_add', GOAL)
        drawing = drawings(w)
        seen.append(drawing(w.now))
        for m in moves(w):
            assert m.drawing == drawing(m.result)
            if m.rule.removeprefix('-').startswith(('copy_', 'double_def')):
                assert bool(m.drawing) == bool(seen[-1]), m.rule
        take(w, moves(w, near, [rule])[0])
    assert seen[0] == '' and seen[-1] == 'center' and '' not in seen[seen.index('center'):]
    assert main(['moves', proof, 'double_add']) == 0 and 'drawing' not in capsys.readouterr().out


def test_a_drawing_does_not_use_later_laws(proof):
    with open(proof, 'w') as f:
        f.write('import lib.laws\ngen f : 1 -> 1\nrewrite first : f ; copy\nrule f_copy : f ; copy = copy ; f * f\nrewrite second : f ; copy\n'
                'gen g : 1 -> 1\ngen quote.g : 0 -> 1\ngen n.1 : 0 -> 1\ndef g = id * n.1 ; add ; quote.g * id ; run\nrewrite third : g ; copy\n')
    assert [drawings(w)(w.now) for w in (work(proof, n, 'copy ; f * f') for n in ('first', 'second'))] == ['', 'computer']
    w = work(proof, 'third', 'copy ; g * g')
    assert unfolded(w, w.now, openable(w)).num_edges() == 2                           # a program that calls itself stays closed


def test_a_law_can_not_prove_itself(proof):
    assert not [m for m in moves(work(proof, 'double_add')) if 'double_add' in m.rule]


def test_picture_and_messages(proof, capsys):
    assert text_picture(work(proof, 'double').now) == '  [1] copy : in1 -> w1 w2\n  [2] add : w1 w2 -> w3\n  out: w3'
    with pytest.raises(Problem, match='no `rewrite nothing`'):
        work(proof, 'nothing')
    with pytest.raises(Problem, match='is a definition'):
        take(w := work(proof, 'double'), moves(w)[0])
    assert main(['moves', proof, 'double_add', '--to', 'no.such.box']) == 1
    assert main(['moves', proof, 'double_add', '--by=-double_def']) == 0
    assert '0 moves' in capsys.readouterr().out


def test_the_guide(proof, tmp_path, capsys):
    """Its proof holds, its command works on the example of `byssus new`, and its table names rules that these imports bring."""
    template = os.path.join(os.path.dirname(PRELUDE), 'template')
    with open(os.path.join(template, 'AGENTS.md')) as f:
        guide = f.read()
    part = guide[guide.index('## Proofs'):guide.index('## Do your tests')]
    (tmp_path / 'x.chyp').write_text(re.search(r'    import lib.laws\n(?:    .*\n|\n)*', part)[0].replace('\n    ', '\n').strip() + '\n')
    assert [r.ok for r in check_proofs(load(str(tmp_path / 'x.chyp')).state)] == [True]
    known = load(proof).state.rules
    named = re.findall(r'`(\w+)`', ' '.join(line.split('|')[1] for line in part.splitlines() if line.startswith('| `')))
    assert len(named) == 15 and all(n in known for n in named)
    shutil.copy(os.path.join(template, 'hello.chyp'), tmp_path)
    command = re.search(r"byssus moves hello.chyp scale_copy --to '(.*)'", part)
    assert main(['moves', str(tmp_path / 'hello.chyp'), 'scale_copy', '--to', command[1]]) == 0
    assert 'reaches it' in capsys.readouterr().out
