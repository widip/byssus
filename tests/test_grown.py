"""`check` goes on to inputs that grow, shows a small input for a false rule, and sees a rule that runs a program more often on one side."""
import random

import pytest

from byssus import check
from byssus.check import check_file, grown, shortest, try_rule
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

HEAD = 'import lib.list\ngen n.900 : 0 -> 1\n\n'
FALSE = {'long': 'copy ; list.size * list.size ; mul ; id * n.900 ; lt = del ; n.1',         # false from 30 items on, and 30 is not in the rule
         'left': ' ; '.join(['fst'] * 14) + ' ; pairp = del ; n.0'}                          # false for fourteen pairs to the left


def loaded(tmp_path, rules, head=HEAD):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    f = tmp_path / 'own.chyp'
    f.write_text(head + ''.join(f'rule {n} : {r}\n' for n, r in rules.items()))
    return load(str(f))


@pytest.mark.parametrize('name', FALSE)
def test_rules_that_only_inputs_that_grow_break(tmp_path, monkeypatch, name):
    prog = loaded(tmp_path, FALSE)
    assert try_rule(prog, Runtime(prog), prog.state.rules[name])[0] == 'false'
    monkeypatch.setattr(check, 'grown', lambda *_: iter(()))
    assert try_rule(prog, Runtime(prog), prog.state.rules[name])[0] == 'held'


def test_they_grow():
    def leaves(x):
        return leaves(x[0]) + leaves(x[1]) if type(x) is tuple else 1
    sizes = [leaves(x) for (x,) in grown(random.Random(6), 1, 80)]
    assert max(sizes[:10]) <= 16 and max(sizes[40:]) >= 35


def test_a_small_input_is_shown(tmp_path):
    prog = loaded(tmp_path, {'turn': 'list.turn = id', **FALSE})
    said = try_rule(prog, Runtime(prog), prog.state.rules['turn'])[1]
    assert len(said) < 60, said


def test_shortest_keeps_the_failure():
    def size(x):
        return 1 + size(x[1]) if type(x) is tuple else 0
    long = 0
    for i in range(12):
        long = (i, long)
    small = shortest([long, 77], lambda a: size(a[0]) >= 3)
    assert size(small[0]) == 3 and small[1] == 0


ZERO = open(__file__.replace('test_grown.py', 'zero_is_one.chyp')).read()


def test_a_proof_of_zero_is_one_with_a_program_that_ends_on_one_input(tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'zero.chyp').write_text(ZERO)
    report = check_file(str(tmp_path / 'zero.chyp'))
    assert not report.ok


@pytest.mark.parametrize('name', ['list_laws', 'string_laws'])
def test_laws_of_lists_and_strings(tmp_path, name):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    assert check_file(str(tmp_path / 'lib' / f'{name}.chyp')).ok


def test_which_of_them_need_a_program_that_ends(tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    f = tmp_path / 'own.chyp'
    f.write_text('import lib.list_laws\n')
    prog = load(str(f))
    rt = Runtime(prog)
    assert {n for n, r in prog.state.rules.items() if n.startswith('list.') and check.runs_on_one_side(prog, rt, r)} == {'list.fold_start', 'list.size_map'}
