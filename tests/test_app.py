"""Files, folders, arguments and other programs, from native programs: file.chyp, app.chyp and interact_app.chyp."""
import os
import shutil
import subprocess
import time
from pathlib import Path

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE
from test_native import needs_tools

HERE = Path(__file__).parent
pytestmark = needs_tools

LAST = """# without arguments: the last thing before `exit` is a system call, and nothing uses what it gives
import lib.file
gen n.3 : 0 -> 1
gen quote.go.on : 0 -> 1
gen quote.end.now : 0 -> 1
gen n.97 : 0 -> 1
def go.on = n.0 * id ; cons
def end.now = room * id ; copy * id ; id * (n.97 * id * id ; write.byte) ; folder.make ; del * id ; n.3 * id ; exit
def main = id * del * id ; ((id * n.1 ; eq) * quote.end.now * quote.go.on ; ite) * id ; run
"""
PATHS = """# paths OLD NEW LINK FOLDER: gives OLD the name NEW, says what LINK leads to, and goes into FOLDER
import lib.file
gen n.3 : 0 -> 1
let tell = print ; snd
let path = (id * (id * n.8 ; mul) ; add) * id ; read.word                              # argv, which one, world -> path, world
def rename.it = copy * id ; id * (id * n.1 * id ; path) ; sw * id ; id * (id * n.2 * id ; path) ; file.rename ; tell
def follow.it = id * n.3 * id ; path ; file.kind.through ; sw * id ; id * tell ; tell
def go.there = id * n.4 * id ; path ; folder.enter ; tell
def where.am.i = room * n.32 * id ; folder.here ; (id * n.1 ; sub) * id ; n.1 * room * id * id ; file.write ; del * id
def main = del * (copy ; id * copy) * id ; id * id * rename.it ; id * follow.it ; go.there ; where.am.i ; n.0 * id ; cons
"""
TALK = """# a program that never has the world: it reads todo.txt, counts its lines with wc, lists the folder `in`, saves a file, and stops
import lib.interact_app
gen n.44 : 0 -> 1
gen quote.lines : 0 -> 1
gen quote.a : 0 -> 1
gen quote.b : 0 -> 1
gen quote.c : 0 -> 1
gen quote.d : 0 -> 1
gen quote.e : 0 -> 1
gen quote.f : 0 -> 1
gen quote.g : 0 -> 1
gen s.given : 0 -> 1
gen s.wc : 0 -> 1
gen s.in : 0 -> 1
gen s.said : 0 -> 1
def lines = unpair ; unpair * id ; id * cons ; run
let go = (id * n.0 ; cons) * id ; cons
def a = del ; quote.b * (s.given ; string.of ; to.file) ; go
def b = snd ; quote.c * (((s.wc ; string.of) * n.0 ; cons) * snd ; to.start) ; go
def c = snd ; quote.d * (snd ; to.text) ; go
def d = del ; quote.e * ((s.in ; string.of) ; to.folder) ; go
def e = snd ; quote.f * (snd ; id * (n.44 ; string.one) ; string.merge ; to.text) ; go
def f = del ; quote.g * ((s.said ; string.of) * (s.in ; string.of) ; to.save) ; go
def g = snd ; quote.g * to.exit ; go
def main = del * del * id ; (quote.lines * (quote.a * n.0 ; cons) ; state.program) * id ; interact.app
"""


@pytest.fixture(scope='module')
def programs(tmp_path_factory):
    folder = tmp_path_factory.mktemp('programs')
    shutil.copytree(PRELUDE, folder / 'lib')
    shutil.copy(HERE / 'app_boxes.chyp', folder)
    shutil.copy(HERE.parent / 'examples' / 'native' / 'todo.chyp', folder)
    (folder / 'last.chyp').write_text(LAST)
    (folder / 'paths.chyp').write_text(PATHS)
    (folder / 'talk.chyp').write_text(TALK)
    old = os.getcwd()
    os.chdir(folder)
    try:
        for name in ('app_boxes', 'todo', 'last', 'talk', 'paths'):
            assert main(['compile', name + '.chyp']) == 0
    finally:
        os.chdir(old)
    return folder / 'build'


def test_boxes(programs, tmp_path):
    def box(*args, given=b'', **env):
        out = subprocess.run([programs / 'app_boxes', *args], input=given, cwd=tmp_path, capture_output=True, timeout=20, env={**os.environ, **env})
        assert out.returncode == 0, (args, out)
        return out.stdout
    data = bytes(range(256)) * 700                            # more than the 65536 bytes that are read at once
    (tmp_path / 'data').write_bytes(data)
    (tmp_path / 'empty').write_bytes(b'')
    assert box('cat', 'data') == b'0\n' + data
    assert box('cat', 'empty') == b'0\n'
    assert box('cat', 'nope') == b'-2\n'
    assert box('cat', '.') == b'-21\n'                        # a folder can be opened, but not read
    assert box('cat', '/proc/self/comm') == b'0\napp_boxes\n'     # Linux says that its size is 0
    assert box('cp', 'data', 'other') == b'0\n' and (tmp_path / 'other').read_bytes() == data
    assert box('cp', 'empty', 'other') == b'0\n' and (tmp_path / 'other').read_bytes() == b''
    assert box('cp', 'data', 'nope/x') == b'-2\n'
    assert box('addto', 'other', 'one ') == box('addto', 'other', 'ñ') == b'0\n'
    assert (tmp_path / 'other').read_text() == 'one ñ'
    assert box('in', given=data) == data
    assert box('var', 'SOME', SOME='a=b', SOMETHING='c') == b'a=b\n1\n'
    assert box('var', 'SOM', SOME='a=b') == b'\n0\n'
    assert box('mkdir', 'new') == b'0\n' and (tmp_path / 'new').is_dir()
    assert box('mkdir', 'new') == b'-17\n'
    (tmp_path / 'link').symlink_to('data')
    assert box('kind', 'data') == b'%d\n1\n' % len(data)
    assert box('kind', 'new').endswith(b'\n2\n') and box('kind', 'link') == b'4\n3\n' and box('kind', '/dev/null') == b'0\n4\n'
    assert box('kind', 'nope') == b'-2\n0\n'
    assert box('ls', 'new') == b'0\n' and box('ls', 'data') == b'-20\n'
    names = [f'{"x" * (i % 90)}{i}' for i in range(1500)] + ['.hidden', 'ñ']           # more than one round of folder.read
    for n in names:
        (tmp_path / 'new' / n).touch()
    assert box('ls', 'new') == b'0\n' + b'\n'.join(sorted(n.encode() for n in names)) + b'\n'


def test_other_programs(programs):
    def start(*args):
        out = subprocess.run([programs / 'app_boxes', 'start', *args], capture_output=True, timeout=20, env={**os.environ, 'SOME': 'thing'})
        assert out.returncode == 0
        return out.stdout
    assert start('cat') == b'input of the other program0\n'
    assert start('/bin/echo', 'a b', '', 'c') == b'a b  c\n0\n'
    assert start('false') == b'1\n'
    assert start('nosuchprogram') == b'127\n'
    assert start('printenv', 'SOME') == b'thing\n0\n'
    assert start('sh', '-c', 'exit 200') == b'200\n'
    assert start('sh', '-c', 'kill -TERM $$') == b'143\n'
    assert start('seq', '50000') == b''.join(b'%d\n' % i for i in range(1, 50001)) + b'0\n'      # more than a pipe holds


@pytest.fixture
def todo(programs, tmp_path):
    """Runs todo in an empty folder, and gives (exit status, what it printed, what it complained about)."""
    def run(*args, cwd=tmp_path, **more):
        out = subprocess.run([programs / 'todo', *args], cwd=cwd, capture_output=True, text=True, timeout=20, **more)
        return out.returncode, out.stdout, out.stderr
    run.program = programs / 'todo'
    return run


def test_todo(todo, tmp_path):
    good = (0, '', '')
    assert todo() == (0, 'nothing to do\n', '')
    assert todo('buy', 'some', 'bread') == todo('feed the ñandú') == todo('third') == good
    assert todo() == (0, '1. buy some bread\n2. feed the ñandú\n3. third\n', '')
    assert todo('done', '2') == good
    assert todo('done deal') == todo('x' * 10000) == good
    assert (tmp_path / 'todo.txt').read_text() == 'buy some bread\nthird\ndone deal\n' + 'x' * 10000 + '\n'
    for _ in range(4):
        assert todo('done', '1') == good
    assert (tmp_path / 'todo.txt').read_text() == '' and todo() == (0, 'nothing to do\n', '')


def test_todo_says_what_it_can_not_do(todo, tmp_path):
    def bad(text):
        return 1, '', text + '\n'
    file = tmp_path / 'todo.txt'
    assert todo('done', '1') == bad('the list has no such number') and not file.exists()
    file.write_text('a\nb\n')
    for args in ('done',), ('done', 'x'), ('done', '0'), ('done', '-1'), ('done', ''), ('done', 'deal'):
        assert todo(*args) == bad('which number is done')
    assert todo('done', '3') == todo('done', '9') == bad('the list has no such number')
    assert todo('done', '1', '2') == todo('done', 'this', 'one', 'too') == bad('only one number at a time')
    assert todo('') == todo(' ', '') == todo('\n') == bad('there is nothing to add')
    assert todo('done', str(2 ** 64 + 1))[0] == 1               # does not fit in 64 bits, and is not number 1
    assert file.read_text() == 'a\nb\n'
    assert todo('c', cwd='/proc') == bad('the list cannot be saved')              # nobody can make a file there
    with open('/dev/full', 'w') as full:
        out = subprocess.run(todo.program, cwd=tmp_path, stdout=full, stderr=subprocess.PIPE, text=True, timeout=20)
    assert (out.returncode, out.stderr) == bad('the output cannot be written')[::2]
    file.unlink()
    file.mkdir()
    assert todo() == todo('c') == todo('done', '1') == bad('the list cannot be read')


def test_todo_with_files_from_elsewhere(todo, tmp_path):
    file = tmp_path / 'todo.txt'
    file.write_bytes(b'a\nb')                                   # the last line has no end
    assert todo('c') == (0, '', '') and file.read_bytes() == b'a\nb\nc\n'
    assert todo('d\ne', 'f') == (0, '', '') and file.read_bytes() == b'a\nb\nc\nd e f\n'     # one thing is one line
    file.write_bytes(b'a\nb')
    assert todo('done', '1') == (0, '', '') and file.read_bytes() == b'b\n'
    file.write_bytes(b'a\r\nb\r\nc\r\n')                       # from Windows
    assert todo() == (0, '1. a\n2. b\n3. c\n', '')
    assert todo('done', '2') == (0, '', '') and file.read_bytes() == b'a\r\nc\r\n'


def test_todo_keeps_the_list_if_it_can_not_be_saved(todo, tmp_path):
    file = tmp_path / 'todo.txt'
    file.write_text('a\nb\n')
    (tmp_path / 'todo.txt.new').mkdir()                        # so the second file can't be made
    assert todo('done', '1') == (1, '', 'the list cannot be saved\n') and file.read_text() == 'a\nb\n'
    (tmp_path / 'todo.txt.new').rmdir()
    assert todo('done', '1') == (0, '', '') and file.read_text() == 'b\n'
    assert [p.name for p in tmp_path.iterdir()] == ['todo.txt']


def test_todo_with_a_long_list(todo, tmp_path):
    """The time grows with the list, not with its square: 20,000 things took 23 seconds before, and now a fraction of one."""
    things = [f'{i} something to do' for i in range(20000)]
    (tmp_path / 'todo.txt').write_text('\n'.join(things) + '\n')
    start = time.monotonic()
    assert todo()[1] == ''.join(f'{i}. {t}\n' for i, t in enumerate(things, 1))
    assert time.monotonic() - start < 5


def test_last_call_before_the_end(programs, tmp_path):
    """Nothing uses what the last system call gives, but it has to happen."""
    assert subprocess.run([programs / 'last'], cwd=tmp_path, timeout=20).returncode == 3
    assert (tmp_path / 'a').is_dir()


def test_paths(programs, tmp_path):
    (tmp_path / 'old').write_text('12345')
    (tmp_path / 'link').symlink_to('new')
    out = subprocess.run([programs / 'paths', tmp_path / 'old', tmp_path / 'new', tmp_path / 'link', '/usr/lib'], capture_output=True, timeout=20)
    assert out.stdout == b'0\n1\n5\n0\n/usr/lib' and not (tmp_path / 'old').exists()


def test_not_for_qemu(programs, capsys):
    assert main(['compile', str(programs.parent / 'last.chyp'), '--for', 'qemu']) == 1
    assert 'a system call of Linux' in capsys.readouterr().err


def test_process(programs, tmp_path):
    (tmp_path / 'given').write_text('one two\nthree\n')
    (tmp_path / 'in').mkdir()
    for n in 'cab':
        (tmp_path / 'in' / n).touch()
    out = subprocess.run([programs / 'talk'], cwd=tmp_path, capture_output=True, text=True, timeout=20)
    assert out.returncode == 0 and out.stdout.split() == ['2', '3', '14', 'a,b,c'] and (tmp_path / 'said').read_text() == 'in'
