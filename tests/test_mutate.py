"""`byssus mutate`: small changes to a chyp file, and whether its tests notice them."""
import json
import os
import shutil

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.mutate import mutants
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

PROGRAM = '''import lib.run
gen n.3 : 0 -> 1
gen quote.neg : 0 -> 1
gen quote.same : 0 -> 1
def neg = n.0 * id ; sub
def same = id
def abs = copy ; ((id * n.0 ; lt) * quote.neg * quote.same ; ite) * id ; run
def twice = copy ; add                  # its inputs may change places
def turn = sw[1, 2, 0] ; id * cons ; cons
'''


@pytest.fixture
def folder(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'p.chyp').write_text(PROGRAM)
    return tmp_path


def tried(capsys, *args):
    status = main(['mutate', *map(str, args), '--json', '--jobs', '2'])
    return status, {(m['in'], m['old'], m['new']): m for m in json.loads(capsys.readouterr().out)}


def test_every_change_is_one_place_and_still_a_program(folder):
    found = mutants(str(folder / 'p.chyp'))
    changes = {(m.where, m.old, m.new) for m in found}
    assert {('neg', 'sub', 'add'), ('neg', 'n.0', 'n.1'), ('abs', 'lt', 'eq'), ('abs', 'ite', '(id * sw ; ite)'),
            ('abs', 'quote.neg', 'quote.same'), ('turn', 'sw[1, 2, 0]', 'sw[2, 1, 0]')} <= changes
    for m in found:
        (folder / 'q.chyp').write_text(m.text)
        assert load(str(folder / 'q.chyp')).errors == [], m
        assert m.text.count('\n') == PROGRAM.count('\n')


def test_what_the_tests_miss(folder, capsys):
    """These tests never try a negative number."""
    test = 'test "$(byssus run p.chyp abs n.4)" = n.4 && test "$(byssus run p.chyp twice n.4)" = n.8'
    status, found = tried(capsys, folder / 'p.chyp', '--test', test, '--only', 'abs', '--only', 'neg', '--only', 'twice')
    assert status == 1
    assert found['twice', 'add', 'sub']['result'] == found['abs', 'ite', '(id * sw ; ite)']['result'] == 'caught'
    missed = found['neg', 'sub', 'add']
    assert missed['result'] == 'survived' and missed['differs'].split(' gives ')[0].endswith(' ; neg')
    assert (folder / 'p.chyp').read_text() == PROGRAM and sorted(os.listdir(folder)) == ['lib', 'p.chyp']


def test_a_false_rule_is_noticed_by_check(folder, capsys):
    (folder / 'r.chyp').write_text('import lib.laws\nrule r : id * n.1 ; mul ; id * n.0 ; add = id * n.0 ; add\nrule s : add = sw ; add\n')
    status, found = tried(capsys, folder / 'r.chyp')
    assert found['r', 'mul', 'add']['result'] == 'caught'
    same = found['s', 'sw', '(id * id)']                 # still true, so nothing can notice
    assert status == 1 and same['result'] == 'survived' and same['differs'] == ''


def test_a_change_that_never_ends(folder, capsys):
    (folder / 'l.chyp').write_text('''import lib.run
gen down : 1 -> 1
gen quote.down.on : 0 -> 1
gen quote.down.off : 0 -> 1
def down.off = id
def down.on = id * n.1 ; sub ; down
def down = copy ; (id * quote.down.on * quote.down.off ; ite) * id ; run
''')
    status, found = tried(capsys, folder / 'l.chyp', '--only', 'down.on', '--test', 'timeout 5 byssus run l.chyp down n.3')
    assert found['down.on', 'sub', 'add']['result'] == 'caught'


def test_tests_that_fail_anyway(folder, capsys):
    assert main(['mutate', str(folder / 'p.chyp'), '--test', 'echo no ; false']) == 1
    assert 'already fails without any change:\nno' in capsys.readouterr().err
    assert main(['mutate', str(folder / 'p.chyp'), '--only', 'nothing']) == 1
    assert 'is called nothing' in capsys.readouterr().err


def test_a_wrong_rule_about_memory_is_false(tmp_path, capsys):
    """Found this way: with an empty memory, reading at a wrong place gives 0 too."""
    main(['new', str(tmp_path / 'p')])
    rules = tmp_path / 'p' / 'lib' / 'x86/memory/pick.chyp'
    rules.write_text(rules.read_text() + '\nrule wrong_load8 : x86_load8 = x86.movswq.load\n')
    capsys.readouterr()
    assert main(['check', str(rules)]) == 1
    assert 'rule wrong_load8 is false' in capsys.readouterr().out


def test_shifting_a_number_of_64_bits_by_32_bit_rules():
    """Found when `check` began to try large numbers: low32_sar32 was false for them."""
    rt = Runtime(load(f'{PRELUDE}/x86.chyp'))
    for x in (2**40 + 5, -2**63, 2**31, -7):
        assert rt.call('x86_sar32', [x, 1]) == rt.call('x86_low32', [x]) >> 1
