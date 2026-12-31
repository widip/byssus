"""`check` gives the same pair or symbol to several inputs of a rule, not only different values and numbers."""
import random

import pytest

from byssus import check
from byssus.check import alike, check_file, try_rule
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE


HEAD = 'import lib.machine.bounds\n\n'
# from l to u, where both are z, there is only z. False if l and u are the same pair and x is 0: `<=` reads a pair as 0
ONLY_U = ('copy * copy * id ; id * copy * id * copy * id ; sw[0, 6, 3, 4, 1, 2, 5] ; (whole.is * eq ; mul) * (whole.le * whole.le ; mul) ; mul = '
          'copy * copy * copy ; id * copy * id * copy * id * id ; id * id * copy * id * id * id * id * id ; sw[0, 7, 4, 5, 1, 2, 6, 3, 8] ; '
          '((whole.is * eq ; mul) * (whole.le * whole.le ; mul) ; mul) * %s ; mul')
WRONG, RIGHT = ONLY_U % 'eq', ONLY_U % '(id * (id * n.0 ; add) ; eq)'


def loaded(tmp_path, rules):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    f = tmp_path / 'own.chyp'
    f.write_text(HEAD + ''.join(f'rule {n} : {r}\n' for n, r in rules.items()))
    return load(str(f))


def test_a_rule_that_is_false_for_two_equal_pairs(tmp_path):
    prog = loaded(tmp_path, {'only_u': WRONG, 'only_number': RIGHT})
    rt = Runtime(prog)
    assert try_rule(prog, rt, prog.state.rules['only_u'])[0] == 'false'
    assert try_rule(prog, rt, prog.state.rules['only_number'])[0] == 'held'


def test_it_is_these_inputs_that_find_it(tmp_path, monkeypatch):
    prog = loaded(tmp_path, {'only_u': WRONG})
    monkeypatch.setattr(check, 'alike', lambda *_: iter(()))
    assert try_rule(prog, Runtime(prog), prog.state.rules['only_u'])[0] == 'held'


@pytest.mark.parametrize('rule', ['id * n.0 ; add = id', 'copy ; band = id', 'copy ; eq = copy ; (id * n.0 ; add) * id ; eq'])
def test_laws_of_numbers_that_a_pair_breaks(tmp_path, rule):
    prog = loaded(tmp_path, {'wrong': rule})
    assert try_rule(prog, Runtime(prog), prog.state.rules['wrong'], runs=0, close=0)[0] == 'false'


def test_equal_inputs_of_every_form():
    seen = [x for x in alike(random.Random(3), 3, 300) if x[0] == x[1] == x[2]]
    assert {type(x[0]) for x in seen} == {int, str, tuple} and len(seen) > 60


def test_check_says_so(tmp_path):
    loaded(tmp_path, {'only_u': WRONG})
    assert not check_file(str(tmp_path / 'own.chyp')).ok
