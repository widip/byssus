"""`byssus run` for whole programs, and `--release`, which specializes the calls whose inputs are written in the program."""
import os
import platform
import shutil
import subprocess
import sys

import pytest

from byssus.cli import main
from byssus.codebase import main_file
from byssus.files import Problem, loaded, program, used
from byssus.release import Calls, compared
from byssus.runtime import Runtime

HERE = os.path.dirname(os.path.abspath(__file__))
EXAMPLES = os.path.join(HERE, '..', 'examples')
native = pytest.mark.skipif((platform.system(), platform.machine()) != ('Linux', 'x86_64') or not shutil.which('ld'), reason='needs Linux on x86-64 and binutils')

GREET = '''import words.hello
import lib.app

# as in C: the status is how many arguments there are
def main = app.arguments ; copy * id ; list.size * (copy ; fst * snd) * id ; id * id * del * id ; id * greet ; cons
'''
HELLO = '''import lib.app

gen s.hello_ : 0 -> 1

# name, world -> world
def greet = (s.hello_ ; string.text) * id * id ; (id * (id * (n.10 * n.0 ; cons) ; list.join) ; list.join) * id ; app.print
'''
FACT = '''import lib.process
import interp

gen n.1 : 0 -> 1
gen s.arg : 0 -> 1
gen s.lit : 0 -> 1
gen s.if : 0 -> 1
gen s.mul : 0 -> 1
gen s.sub : 0 -> 1
gen s.self : 0 -> 1

let e.arg = s.arg * n.0 ; cons
let e.one = s.lit * n.1 ; cons
let e.less = s.sub * (e.arg * e.one ; cons) ; cons
let e.fact = s.if * (e.arg * ((s.mul * (e.arg * (s.self * e.less ; cons) ; cons) ; cons) * e.one ; cons) ; cons) ; cons
def fact = e.fact * id ; cons ; interp
def main = one.argument ; fact * id ; print
'''


def write(folder, **files):
    for name, text in files.items():
        path = folder / (name.replace('__', '/') + '.chyp')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def run(*args, **more):
    return subprocess.run([sys.executable, '-m', 'byssus', 'run', *map(str, args)], capture_output=True, text=True, **more)


@native
def test_a_directory_with_only_the_program(tmp_path):
    """No lib/, a module in a folder, options that look like byssus's, and nothing is left in the directory."""
    write(tmp_path / 'greet', greet=GREET, words__hello=HELLO, other='this is no chyp')
    env = {**os.environ, 'XDG_CACHE_HOME': str(tmp_path / 'cache')}
    before = sorted(p.name for p in (tmp_path / 'greet').rglob('*'))
    first = run(tmp_path / 'greet', '--release', '-n', env=env)
    assert (first.returncode, first.stdout) == (2, 'hello --release\n'), first.stderr
    assert 'compiling' in first.stderr
    again = run(tmp_path / 'greet' / 'greet.chyp', '--', 'you', env=env)
    assert (again.returncode, again.stdout, again.stderr) == (1, 'hello you\n', '')
    assert sorted(p.name for p in (tmp_path / 'greet').rglob('*')) == before
    write(tmp_path / 'greet', words__hello=HELLO.replace('hello_', 'bye_'))
    changed = run(tmp_path / 'greet', 'you', env=env)
    assert (changed.returncode, changed.stdout) == (1, 'bye you\n'), changed.stderr


def test_which_main(tmp_path):
    write(tmp_path / 'one', a='def main = id\n', b='def main.other = id\n')
    assert main_file(str(tmp_path / 'one')) == str(tmp_path / 'one' / 'a.chyp')
    write(tmp_path / 'two', a='def main = id\n', b='def main = id\n')
    with pytest.raises(Problem, match='2 files'):
        main_file(str(tmp_path / 'two'))
    write(tmp_path / 'two', two='def main = id\n')
    assert main_file(str(tmp_path / 'two')) == str(tmp_path / 'two' / 'two.chyp')
    for wrong in 'one/b.chyp', 'none':
        with pytest.raises(Problem):
            main_file(str(tmp_path / wrong))


def test_messages(tmp_path, capsys):
    write(tmp_path, bad='import lib.process\n\ndef main = del * del * id ; nowhere.to.be.found\n', one='import lib.run\n\ndef twice = copy ; add\ndef main = id\n')
    assert main(['run', str(tmp_path / 'one.chyp'), 'twice', 'n.4']) == 0       # a definition, and there is no lib/ here either
    assert capsys.readouterr().out == 'n.8\n'
    assert main(['run', str(tmp_path / 'one.chyp'), '4']) == 1
    assert '-- 4' in capsys.readouterr().err
    if platform.system() == 'Linux':
        assert main(['run', str(tmp_path / 'bad.chyp')]) == 1
        assert f'{tmp_path}/bad.chyp:3: Undefined term: nowhere.to.be.found' in capsys.readouterr().err
        write(tmp_path, bad='import lib.process\n\ndef main = del * del * id\n')
        assert main(['run', str(tmp_path / 'bad.chyp')]) == 1
        assert f'{tmp_path}/bad.chyp:3: main has to give' in capsys.readouterr().err
    assert not (tmp_path / 'lib').exists()


def test_what_is_known(tmp_path):
    """Only recursions without memory and the system, also when the known part is inside a pair."""
    write(tmp_path, fact=FACT + '''
gen quote.greet : 0 -> 1
def greet = del ; n.1
''')
    shutil.copy(os.path.join(EXAMPLES, 'interpreter', 'interp.chyp'), tmp_path)
    assert used(str(tmp_path / 'fact.chyp')) == sorted({n for f in program(str(tmp_path / 'fact.chyp')) for n in used(f)})
    main(['new', str(tmp_path)])
    found = Calls(loaded(str(tmp_path / 'fact.chyp'))).found(str(tmp_path))
    assert [(name, box, every) for name, _, box, _, every in found] == [('fact', 'interp', False)]


@native
def test_release_gives_the_same_answers(tmp_path, capfd):
    write(tmp_path, fact=FACT)
    shutil.copy(os.path.join(EXAMPLES, 'interpreter', 'interp.chyp'), tmp_path)
    assert main(['compile', str(tmp_path), '--as', 'plain']) == 0
    capfd.readouterr()
    assert main(['compile', '--release', str(tmp_path), '--as', 'fast']) == 0
    assert 'interp is specialized to s.if' in capfd.readouterr().out
    size = {}
    for name in 'plain', 'fast':
        size[name] = (tmp_path / 'build' / (name + '.s')).read_text().count('\n\t')
    assert size['fast'] < size['plain'] / 3
    for n in '0', '1', '7', '20', '21', 'x':
        plain, fast = [subprocess.run([tmp_path / 'build' / name, n], capture_output=True, text=True) for name in ('plain', 'fast')]
        assert (plain.returncode, plain.stdout, plain.stderr) == (fast.returncode, fast.stdout, fast.stderr)


@native
def test_release_of_the_examples(tmp_path):
    """todo.chyp works with files, so most of it stays, and its texts are worked out while compiling."""
    shutil.copy(os.path.join(EXAMPLES, 'native', 'todo.chyp'), tmp_path)
    for name, flag in ('plain', []), ('fast', ['--release']):
        assert main(['compile', *flag, str(tmp_path / 'todo.chyp'), '--as', name]) == 0
        (tmp_path / name).mkdir()
    said = {}
    for name in 'plain', 'fast':
        said[name] = [subprocess.run([tmp_path / 'build' / name, *a], cwd=tmp_path / name, capture_output=True, text=True)
                      for a in ([], ['buy', 'some', 'bread'], ['sleep'], [], ['done', '1'], ['done', '9'], ['done'], [])]
    assert [(r.returncode, r.stdout, r.stderr) for r in said['plain']] == [(r.returncode, r.stdout, r.stderr) for r in said['fast']]


NEXT = '''import lib.process
import lib.run

gen n.2 : 0 -> 1
gen quote.more : 0 -> 1
gen quote.choose.again : 0 -> 1
gen quote.choose.last : 0 -> 1

def more = id * n.1 ; add
def choose = copy ; (id * quote.choose.again * quote.choose.last ; ite) * id ; run
def choose.again = id * n.1 ; sub ; choose
def choose.last = del ; quote.more
def main = one.argument ; ((n.2 ; choose) * id ; run) * id ; print
'''


@native
def test_an_answer_that_names_another_program(tmp_path, capfd):
    """All that `choose` needs is known. What it gives names `more`, which the file with that answer does not have."""
    write(tmp_path, next=NEXT)
    assert main(['compile', '--release', str(tmp_path / 'next.chyp')]) == 0
    assert 'stays as it is' in capfd.readouterr().out
    done = subprocess.run([tmp_path / 'build' / 'next', '5'], capture_output=True, text=True, timeout=20)
    assert done.stdout == '6\n'


def test_check_without_a_library(tmp_path, capsys):
    """The files of the library are added in a copy, and messages name the files of the user."""
    write(tmp_path, good='import lib.list\nimport parts.other\n\ndef first = other ; fst\n', parts__other='def other = id\n')
    for target in tmp_path, tmp_path / 'good.chyp':
        assert main(['check', str(target)]) == 0
        assert f'ok   {tmp_path}/good.chyp' in capsys.readouterr().out
    write(tmp_path, bad='import lib.list\n\ndef first = nowhere.to.be.found\n')
    assert main(['check', str(tmp_path)]) == 1
    assert f'{tmp_path}/bad.chyp:3: Undefined term: nowhere.to.be.found' in capsys.readouterr().out
    assert not (tmp_path / 'lib').exists()


LOOP = '''import lib.machine.common
import lib.run

gen sum : 1 -> 1
gen quote.sum : 0 -> 1
gen quote.sum.more : 0 -> 1
gen quote.sum.done : 0 -> 1

# sum[n, r]: n + ... + 1 + r
def sum = copy ; (unpair ; (n.0 * id ; lt) * del) * quote.sum.more * quote.sum.done * id ; branch
def sum.done = unpair ; del * id
def sum.more = unpair ; copy * id ; id * add ; ((id * n.1 ; sub) * id ; cons) ; sum
'''


def test_the_comparison_reaches_loops(tmp_path):
    """a loop that goes wrong only above 10: random values rarely are the state of a loop"""
    (tmp_path / 'lib').symlink_to(os.path.join(HERE, '..', 'byssus', 'prelude'))
    wrong = 'copy * id ; (n.10 * id ; lt) * n.0 * add ; ite'
    write(tmp_path, right=LOOP, wrong=LOOP.replace('id * add ;', f'id * ({wrong}) ;').replace('gen sum ', 'gen n.10 : 0 -> 1\ngen sum '))
    right, wrong = [Runtime(loaded(str(tmp_path / f'{name}.chyp'))) for name in ('right', 'wrong')]
    for made, same in (right, True), (wrong, False):
        assert (compared(right, made, 'sum', (), 'sum') == '') == same
