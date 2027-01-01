"""What `byssus check` says about a proof that rests on rules nobody proved. From an audit, 2026-12-30: a false rule that no
example refuted gave `ok` with nothing about it, and of two rules that contradict each other only one was listed."""
import shutil
import subprocess
import sys

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE

NAMES = 'import lib.run\ngen z : 0 -> 1\ngen y : 1 -> 1\ngen n.0 : 0 -> 1\ngen n.1 : 0 -> 1\n'
# right on every input but 1005006, which no example is near to
HIDDEN = '''import lib.run
gen n.0 : 0 -> 1
gen n.1005006 : 0 -> 1
gen n.1002 : 0 -> 1
gen n.1003 : 0 -> 1
def odd.one = copy ; (id * (n.1003 * n.1002 ; mul) ; eq) * id ; mul
rule bad : odd.one = del ; n.0
rule there : n.1005006 ; odd.one = n.1005006
rule gone : n.1005006 ; del = id0
rewrite no :
  n.1005006 = n.1005006 ; odd.one by -there
  = n.1005006 ; del ; n.0 by bad
  = n.0 by gone
'''


def check(folder, capsys, text, *flags):
    if not (folder / 'lib').exists():
        shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'f.chyp').write_text(text)
    status = main(['check', *flags, str(folder / 'f.chyp')])
    return status, capsys.readouterr().out


def test_a_false_rule_that_no_example_refutes(tmp_path, capsys):
    status, said = check(tmp_path, capsys, HIDDEN)
    assert status == 0 and '1 of 1 proofs hold' in said
    assert 'only if these rules hold, which were tried on examples and are not proved: bad\n' in said     # the other two have no input: tried is all
    assert check(tmp_path, capsys, HIDDEN, '--strict')[0] == 1
    assert '"rules_trusted": [\n   "bad"\n  ]' in check(tmp_path, capsys, HIDDEN, '--json')[1]


def test_from_inside_its_folder(tmp_path, capsys, monkeypatch):
    """A rule of the library is not one of yours, also where the file is named without its folder."""
    text = 'import lib.laws\nrewrite one : cons ; fst\n  = id * del by fst_cons\n'
    assert 'only if' not in check(tmp_path, capsys, text)[1]
    monkeypatch.chdir(tmp_path)
    assert main(['check', 'f.chyp']) == 0
    assert 'only if' not in capsys.readouterr().out


@pytest.mark.parametrize('rules, first, second', [('z = n.0', 'z', 'n.1'), ('y = del ; n.0', 'n.1 ; y', 'n.1')])
def test_two_rules_about_one_box(tmp_path, capsys, rules, first, second):
    text = NAMES + f'rule a : {rules}\nrule b : {first} = {second}\n'
    status, said = check(tmp_path, capsys, text)
    assert status == 1 and 'rule b is false' in said and 'rule a already says what' in said
    assert check(tmp_path, capsys, text.replace(f'= {second}\n', '= n.0\n'))[0] == 0


def test_both_are_listed_if_neither_says_what_the_box_is(tmp_path, capsys):
    status, said = check(tmp_path, capsys, NAMES + 'rule a : n.0 ; y = n.0\nrule b : n.0 ; y = n.1\n')
    assert status == 0 and 'assumes: a, b' in said
    assert check(tmp_path, capsys, NAMES + 'rule a : n.0 ; y = n.0\n', '--strict')[0] == 1


def test_nothing_is_said_about_the_library_and_choices(tmp_path, capsys):
    status, said = check(tmp_path, capsys, '''import lib.laws
gen n.0 : 0 -> 1
gen n.5 : 0 -> 1
rule yes : n.5 * id * id ; ite = id * del
rule no : n.0 * id * id ; ite = del * id
rewrite same : n.5 * id * id ; ite = id * del by yes
rewrite other : n.0 * id * id ; ite = del * id by no
''', '--strict')
    assert status == 0 and 'only if' not in said, said
