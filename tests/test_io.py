"""io.chyp: the two ends of C's main, printing and reading lines, in native programs."""
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.specialize import PRELUDE
from byssus.x86.build import compile_program
from test_native import needs_tools

NATIVE = Path(__file__).parents[1] / 'examples' / 'native'
GUIDE = Path(PRELUDE).parent / 'template' / 'AGENTS.md'
pytestmark = needs_tools

HELLO = '''import lib.io
gen s.hello_world : 0 -> 1
def main = no.arguments ; s.hello_world * id ; put.text ; exit.zero
'''
# the first argument, a number, a list, the next line, how many lines are left, and those lines; the status is 3
ALL = '''import lib.io
gen n.7 : 0 -> 1
gen n.m12 : 0 -> 1
gen n.3 : 0 -> 1
gen quote.put.line : 0 -> 1
def main =
  first.argument ; put.line ; n.m12 * id ; put.number ; (n.7 * n.0 ; cons) * id ; put.value
  ; get.line ; put.line
  ; get.lines ; (copy ; list.size * (id * (n.47 ; string.one) ; string.merge)) * id ; sw * id ; id * put.number ; put.line
  ; n.3 * id ; exit.status
'''
SIZE = '''import lib.io
def main = first.argument ; app.read ; id * (list.size * id ; put.number) ; exit.trouble
'''
# The short way and the long way are the same diagram
SAME = '''import lib.io
rewrite hello_is_print_text :
  put.text ; exit.zero
  = n.1 * id * id ; write.text ; exit.zero by put.text_def
  = print.text by -print.text_def
'''


@pytest.fixture(scope='module')
def made(tmp_path_factory):
    folder = tmp_path_factory.mktemp('io')
    shutil.copytree(PRELUDE, folder / 'lib')
    for name, text in {'hello': HELLO, 'all': ALL, 'size': SIZE, 'greet': (NATIVE / 'greet.chyp').read_text()}.items():
        (folder / f'{name}.chyp').write_text(text)
        compile_program(str(folder / f'{name}.chyp'))
    return folder


def run(made, name, *args, comes=''):
    r = subprocess.run([made / 'build' / name, *args], input=comes, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def test_hello(made):
    assert run(made, 'hello') == run(made, 'hello', 'what', 'ever') == (0, 'hello world\n', '')


def test_ask(made):
    assert run(made, 'greet', comes='Ana Paz\nmore\n') == (0, 'what is your name hello Ana Paz\n', '')
    assert run(made, 'greet') == (0, 'what is your name hello \n', '')                        # nobody answers


@pytest.mark.parametrize('comes, line, left', [('', '', []), ('a', 'a', []), ('\n', '', []), ('a\n\nb c\n', 'a', ['', 'b c']), ('é\nb\nc', 'é', ['b', 'c'])])
def test_all_of_them(made, comes, line, left):
    assert run(made, 'all', 'x y', comes=comes) == (3, f'x y\n-12\n(7)\n{line}\n{len(left)}\n{"/".join(left)}\n', '')


def test_no_first_argument_and_a_long_line(made):
    assert run(made, 'all', comes='c' * 4095 + 'd\n') == (3, '\n-12\n(7)\n' + 'c' * 4095 + '\n1\nd\n', '')


def test_trouble_is_the_status(made):
    (made / 'five').write_text('12345')
    assert run(made, 'size', str(made / 'five')) == (0, '5\n', '')
    assert run(made, 'size', str(made / 'none')) == (1, '0\n', '')


def test_the_short_way_is_the_long_way(made):
    (made / 'same.chyp').write_text(SAME)
    assert not check_file(str(made / 'same.chyp')).errors


def test_the_guide(tmp_path):
    text = GUIDE.read_text()
    code = text.split('A hello world, `hello_world.chyp`:\n')[1].split('`byssus run')[0]
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'hello_world.chyp').write_text(re.sub('^    ', '', code, flags=re.M))
    assert main(['compile', str(tmp_path / 'hello_world.chyp')]) == 0
    r = subprocess.run([tmp_path / 'build' / 'hello_world'], capture_output=True, text=True)
    assert (r.returncode, r.stdout) == (0, 'hello world\n')
    defined = ''.join((Path(PRELUDE) / f'{f}.chyp').read_text() for f in ('io', 'app', 'process'))
    table = text.split('| C | box | wires |\n')[1].split('\n\n')[0]
    boxes = [b for row in table.split('\n')[1:] for b in re.findall(r'`([a-z]+\.[a-z]+)`', row.split(' | ')[1])]
    assert len(boxes) == 15 and all(f'def {b} ' in defined for b in boxes), boxes
