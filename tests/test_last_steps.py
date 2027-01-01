"""`byssus moves --finish`: the steps that are left when the diagram is the same drawing as the goal. Chyp checks every proof."""
import json
import random
import shutil

import pytest

from byssus.board import act, state
from byssus.cli import main
from byssus.diagram import term
from byssus.files import Problem
from byssus.kernel.matcher import find_iso
from byssus.loader import check_proofs, load
from byssus.moves import moves, rest, take, work
from byssus.specialize import PRELUDE

TOP = '''import lib.laws
import lib.loops
def double = copy ; add
def mix = copy * copy ; id * sw * id ; (double * id ; add) * add
'''
CASES = {
    'def': ('double ; copy', 'copy ; double * double'),
    'two_outputs': ('mix ; copy * copy ; id * sw * id', 'copy * copy ; id * sw * id ; mix * mix'),
    'order': ('copy ; copy * copy', 'copy ; copy * id ; copy * id * id ; sw[3, 1, 0, 2]'),
    'erased': ('copy * id ; id * add ; id * double ; id * copy ; id * del * id ; id * del', 'id * del'),
    'constants': ('n.0 ; copy ; (id * n.1 ; add) * id', 'n.0 * n.1 * n.0 ; add * id'),
}


@pytest.fixture(scope='module')
def folder(tmp_path_factory):
    made = tmp_path_factory.mktemp('last')
    shutil.copytree(PRELUDE, made / 'lib')
    return made


def finished(path, goal):
    """Writes the steps that are left, and has Chyp check them."""
    w = work(path, 'x', goal)
    steps = rest(w)
    for m in steps:
        take(w, m)
        w = work(path, 'x', goal)
    assert find_iso(w.now, w.goal)
    assert all(r.ok for r in check_proofs(load(path).state))
    return steps


@pytest.mark.parametrize('name', CASES)
def test_cases(folder, name):
    start, goal = CASES[name]
    path = folder / 'x.chyp'
    for a, b in (start, goal), (goal, start):
        path.write_text(f'{TOP}rewrite x : {a}\n')
        assert finished(str(path), b)


@pytest.mark.parametrize('seed', range(12))
def test_random_walks(folder, seed):
    """A goal that was reached by random steps that only copy, erase and open definitions."""
    rng = random.Random(seed)
    path = folder / f'r{seed}.chyp'
    wires, parts = 2, []
    for _ in range(5):
        box, takes, gives = rng.choice([('copy', 1, 2), ('add', 2, 1), ('cons', 2, 1), ('double', 1, 1), ('fst', 1, 1), ('del', 1, 0), ('n.1', 0, 1), ('sw', 2, 2)])
        if takes <= wires and wires - takes + gives > 0:
            at = rng.randint(0, wires - takes)
            parts.append(' * '.join(['id'] * at + [box] + ['id'] * (wires - takes - at)))
            wires += gives - takes
    start = ' ; '.join(parts) or 'id * id'
    path.write_text(f'{TOP}rewrite x : {start}\n')
    w = work(str(path), 'x')
    law = [n for n in w.prog.state.rules if n.startswith(('copy_', 'del_')) or n in ('double_def', 'mix_def')]
    only = [n for n in law if n in ('copy_comm', 'copy_assoc', 'copy_del_l', 'copy_del_r', 'copy_add', 'copy_cons', 'copy_fst', 'del_add', 'del_cons', 'del_fst', 'double_def',
                                    'copy_n1', 'del_n1')]
    for _ in range(8):
        found = moves(w, only=[*only, *('-' + n for n in only)])
        found = [m for m in found if m.result.num_edges() < 14]
        if found:
            w.now = rng.choice(found).result
    goal = term(w.now)
    if find_iso(work(str(path), 'x').now, w.now):
        return
    finished(str(path), goal)


def test_what_it_refuses(folder, capsys):
    path = str(folder / 'x.chyp')
    with open(path, 'w') as f:
        f.write(f'{TOP}rewrite x : add\n')
    assert main(['moves', path, 'x', '--finish']) == 1 and 'needs the goal' in capsys.readouterr().err
    assert main(['moves', path, 'x', '--finish', '--to', 'sw ; add']) == 1 and 'another drawing' in capsys.readouterr().err
    with open(path, 'w') as f:
        f.write('import lib.run\nrewrite x : add ; copy\n')
    assert [r.detail.split(':')[0] for r in check_proofs(load(path).state)] == ['the proof has no steps yet']
    with pytest.raises(Problem, match='Add `import lib.laws`'):
        rest(work(path, 'x', 'copy * copy ; id * sw * id ; add * add'))


def test_command_and_page(folder, capsys):
    path = str(folder / 'x.chyp')
    start, goal = CASES['def']
    for finish in (lambda: main(['moves', path, 'x', '--to', goal, '--finish']), lambda: act(path, 'x', goal, {'finish': 1})):
        with open(path, 'w') as f:
            f.write(f'{TOP}rewrite x : {start}\n')
        assert not finish()
        assert json.loads(json.dumps(state(path, 'x', goal)))['finished'] and all(r.ok for r in check_proofs(load(path).state))
    assert 'x reaches it after ' in capsys.readouterr().out
