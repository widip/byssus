"""Loops are proved once: the next `byssus compile` takes the saved proof, unless something that it depends on changed."""
import os
import re
import shutil

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE

PROGRAM = '''import lib.run
import lib.process

gen one : 1 -> 1
gen quote.one.more : 0 -> 1
gen quote.one.end : 0 -> 1
def one.end = del ; n.1
def one.more = copy ; id * (id * n.1 ; sub ; one) ; mul
def one = copy ; (id * quote.one.more * quote.one.end ; ite) * id ; run

gen two : 1 -> 1
gen quote.two.more : 0 -> 1
gen quote.two.end : 0 -> 1
def two.end = del ; n.2
def two.more = copy ; id * (id * n.1 ; sub ; two) ; add
def two = copy ; (id * quote.two.more * quote.two.end ; ite) * id ; run

def main = one.argument ; (one ; two) * id ; print
'''


@pytest.fixture
def folder(tmp_path, monkeypatch):
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'cache'))
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'both.chyp').write_text(PROGRAM)
    return tmp_path


def compiled(folder, capsys):
    """Which loops were saved before, and what was written."""
    capsys.readouterr()
    assert main(['compile', str(folder / 'both.chyp')]) == 0
    said = dict((n, bool(b)) for n, b in re.findall(r'^(\w+) is not finished.*checked its proof( before)?:', capsys.readouterr().out, re.M))
    build = folder / 'build'
    return said, {f: (build / f).read_text() for f in sorted(os.listdir(build)) if re.search(r'_loop.*chyp$|\.s$', f)}


def test_the_second_time_nothing_is_proved_again(folder, capsys):
    first, files = compiled(folder, capsys)
    assert first == {'one': False, 'two': False}
    shutil.rmtree(folder / 'build')
    assert compiled(folder, capsys) == ({'one': True, 'two': True}, files)


def test_a_change_asks_for_the_loops_that_it_reaches(folder, capsys):
    compiled(folder, capsys)
    (folder / 'both.chyp').write_text(PROGRAM.replace('del ; n.2', 'del ; n.3'))
    said, files = compiled(folder, capsys)
    assert said == {'one': True, 'two': False} and 'n.3' in files['two_loop.chyp']


def test_a_change_to_the_library_asks_for_all(folder, capsys):
    """Also in a file that the program doesn't import, but the proofs of its loops do."""
    compiled(folder, capsys)
    with open(folder / 'lib' / 'loops.chyp', 'a') as f:
        f.write('# changed\n')
    assert compiled(folder, capsys)[0] == {'one': False, 'two': False}
