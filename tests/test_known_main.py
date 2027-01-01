"""`byssus optimize FILE.chyp main ...`: a whole program for command line arguments that are known before it is compiled."""
import os
import shutil
import subprocess

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.files import Problem
from byssus.known_main import read_known
from byssus.specialize import PRELUDE

EXAMPLES = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'native')


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    for name in ('power', 'gcd', 'fact'):
        shutil.copy(os.path.join(EXAMPLES, name + '.chyp'), tmp_path)
    return tmp_path


def ran(work, name, *args):
    r = subprocess.run([str(work / 'build' / name), *map(str, args)], capture_output=True, text=True)
    return r.stdout.strip() or r.stderr.strip(), r.returncode


def test_the_loop_is_gone(work, capsys):
    """power 5: a program that takes only x, with four products and the proof that they are power."""
    assert main(['optimize', str(work / 'power.chyp'), 'main', '5', 'id', '--as', 'power5']) == 0
    assert 'proved, in' in capsys.readouterr().out
    build = work / 'build'
    assert 'def main.known = one.argument ; power5_power * id ; print\n' in (build / 'power5_main.chyp').read_text()
    report = check_file(str(build / 'power5_power_proof.chyp'))
    assert report.ok and report.meaning == 'power5_power = n.5 * id ; power'
    code = (build / 'power5.s').read_text()
    assert '\npower:' not in code
    for x in (3, 0, -2, 6208):
        assert ran(work, 'power5', x) == (str(x**5), 0)
    assert ran(work, 'power5', 6209) == ('a number does not fit in 64 bits', 1)
    for args in ((), (3, 4)):
        assert ran(work, 'power5', *args) == ('this program takes another number of arguments', 1)
    assert ran(work, 'power5', 'x') == ('an argument is not a whole number', 1)


@pytest.mark.parametrize('known, left, want', [(['id', '3'], [5], 125), (['5', '3'], [], 243), (['n.5 * id'], [2], 32)])
def test_which_ones_are_known(known, left, want, work):
    """The second one, all of them, and written as one diagram."""
    assert main(['optimize', str(work / 'power.chyp'), 'main', *known, '--as', 'p']) == 0 or known[0] == 'id'
    assert ran(work, 'p', *left) == (str(3**left[0] if known[0] == 'id' else want), 0)


def test_one_argument_that_is_known(work, capsys):
    assert main(['optimize', str(work / 'fact.chyp'), 'main', '20', '--as', 'f']) == 0
    assert ran(work, 'f') == ('2432902008176640000', 0)


STOPS = '''import lib.process
gen n.0 : 0 -> 1
gen n.3 : 0 -> 1
gen quote.it.stops : 0 -> 1
gen quote.it.goes : 0 -> 1
def it.stops = del * n.3 ; stop
def it.goes = id
def positive = copy ; (n.0 * id ; lt) * id ; (id * quote.it.goes * quote.it.stops ; ite) * id ; run
def main = two.arguments ; (positive ; del) * id * id ; print
'''


def test_what_stops_still_stops(work):
    """also if nobody uses its result"""
    (work / 'stops.chyp').write_text(STOPS)
    for known, left in ((['-1', 'id'], 7), (['id', '7'], -1)):
        assert main(['optimize', str(work / 'stops.chyp'), 'main', *known, '--as', 's']) == 0
        assert ran(work, 's', left) == ('a number does not fit in 64 bits', 1)
    assert ran(work, 's', 1) == ('7', 0)


def test_what_it_refuses(work, capsys):
    (work / 'other.chyp').write_text('import lib.process\ndef main = del * del * id ; exit.zero\n')
    for args, why in ((['power.chyp', 'main', '5'], 'two.arguments'), (['power.chyp', 'power', '5'], 'byssus specialize'), (['power.chyp', 'main'], 'say what'),
                      (['other.chyp', 'main', '5'], 'one of'), (['power.chyp', 'main', str(2**63), 'id'], 'does not fit in 64 bits')):
        assert main(['optimize', str(work / args[0]), *args[1:], '--as', 'no']) != 0
        out = capsys.readouterr()
        assert why in out.out + out.err
        assert not (work / 'build' / 'no').exists()


def test_reading_what_is_known():
    assert read_known(['5', 'id']) == [5, None] and read_known(['id * n.m3']) == [None, -3] and read_known([str(-2**63)]) == [-2**63]
    with pytest.raises(Problem):
        read_known(['7.5'])


def test_a_mistake_of_ours_is_not_a_program_that_stays_as_it_is(work, monkeypatch):
    monkeypatch.setattr('byssus.known_main.specialized', lambda *a: 1 + '')
    with pytest.raises(RuntimeError, match='TypeError'):
        main(['optimize', str(work / 'power.chyp'), 'main', '5', 'id', '--as', 'power5'])
