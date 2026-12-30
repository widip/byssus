"""What a compiled program does when its output can't be written, and long lines. From an audit, 2026-12-30: `fact 5 > /dev/full` said
nothing and exited with 0, and `echo` broke lines of more than 4,095 characters."""
import os
import random
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from byssus.diagram import Unsupported
from byssus.specialize import PRELUDE
from byssus.x86.build import compile_program

NATIVE = Path(__file__).parents[1] / 'examples' / 'native'
FULL = 'the output cannot be written\n'
SAYS = '''import lib.app
gen s.hello : 0 -> 1
def main = no.arguments ; (s.hello ; string.of) * id ; app.print ; exit.zero
'''
SHIFTS = '''import lib.process
def main = two.arguments ; BOX * id ; print
'''


@pytest.fixture(scope='module')
def made(tmp_path_factory):
    folder = tmp_path_factory.mktemp('output')
    shutil.copytree(PRELUDE, folder / 'lib')
    texts = {n: (NATIVE / f'{n}.chyp').read_text() for n in ('hello', 'fact', 'reverse', 'echo')}
    texts |= {'says': SAYS, 'shl': SHIFTS.replace('BOX', 'shl'), 'shr': SHIFTS.replace('BOX', 'shr')}
    for name, text in texts.items():
        (folder / f'{name}.chyp').write_text(text)
        compile_program(str(folder / f'{name}.chyp'))
    return folder / 'build'


@pytest.mark.parametrize('line, right', [('hello', 'hello from chyp\n'), ('fact 5', '120\n'), ('reverse 1 3', '((1 2 3) 3 2 1)\n'), ('says', 'hello')])
def test_output_that_cannot_be_written(made, line, right):
    name, *args = line.split()
    r = subprocess.run([made / name, *args], capture_output=True, text=True)
    assert (r.returncode, r.stdout, r.stderr) == (0, right, '')
    with open('/dev/full', 'w') as full:
        r = subprocess.run([made / name, *args], stdout=full, stderr=subprocess.PIPE, text=True)
        assert (r.returncode, r.stderr) == (1, FULL)
        assert subprocess.run([made / name, *args], stdout=full, stderr=full).returncode == 1       # and nobody can be told
    r = subprocess.run(['sh', '-c', '"$0" "$@" >&-', made / name, *args], stderr=subprocess.PIPE, text=True)
    assert (r.returncode, r.stderr) == (1, FULL)


def test_a_write_that_takes_only_a_part(made):
    """A pipe that is full takes a part of what is written, if it may not wait. The rest has to follow, or be reported."""
    read, write = os.pipe()
    os.set_blocking(write, False)
    p = subprocess.Popen([made / 'echo'], stdin=subprocess.PIPE, stdout=write, stderr=subprocess.PIPE)
    os.close(write)
    _, said = p.communicate(b'x' * 200_000 + b'\n')          # more than a pipe holds
    os.close(read)
    assert (p.returncode, said.decode()) == (1, FULL)


@pytest.mark.parametrize('size', [0, 1, 4094, 4095, 4096, 8190, 8191, 20000])
def test_echo_keeps_long_lines(made, size):
    text = 'a' * size + '\n\nb\n' + 'c' * size + '\n'
    assert subprocess.run([made / 'echo'], input=text, capture_output=True, text=True).stdout == text


def test_shifts(made):
    rng = random.Random(0)
    top = 2 ** 63
    for a in (0, 1, -1, 5, -7, top - 1, -top, *(rng.randrange(-top, top) for _ in range(3))):
        for b in (-5, -1, 0, 1, 3, 31, 62, 63, 64, 65536, 65537, top - 1):
            for box, n in ('shl', a << b if 0 <= b <= 65536 else 0), ('shr', a >> min(max(b, 0), 70)):
                r = subprocess.run([made / box, str(a), str(b)], capture_output=True, text=True)
                want = (0, f'{n}\n', '') if -top <= n < top else (1, '', 'a number does not fit in 64 bits\n')
                assert (r.returncode, r.stdout, r.stderr) == want, (box, a, b)


def test_the_four_shapes_of_a_c_function(made):
    """functions.chyp has one box for each shape, and four files whose main uses one."""
    runs = {'void': ((), 0, 'hello\n', 1, FULL), 'int': (('x',), 0, 'hello\n', 1, ''), 'two': (('5', '3'), 16, '', 16, ''), 'args': (('a', 'bc', 'd'), 3, 'a bc d\n', 1, FULL)}
    shutil.copy(NATIVE / 'functions.chyp', made.parent)
    for name, (args, status, printed, status_full, said) in runs.items():
        shutil.copy(NATIVE / f'functions_{name}.chyp', made.parent)
        compile_program(str(made.parent / f'functions_{name}.chyp'))
        r = subprocess.run([made / f'functions_{name}', *args], capture_output=True, text=True)
        assert (r.returncode, r.stdout, r.stderr) == (status, printed, '')
        with open('/dev/full', 'w') as full:
            r = subprocess.run([made / f'functions_{name}', *args], stdout=full, stderr=subprocess.PIPE, text=True)
        assert (r.returncode, r.stderr) == (status_full, said)


def test_a_copy_of_the_library_from_before(tmp_path, capsys):
    """Each project has its own lib/, so one that was made with 1.0.0 still has to compile."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    system, native = tmp_path / 'lib' / 'system.chyp', tmp_path / 'lib' / 'native.chyp'
    system.write_text(''.join(l for l in system.read_text().splitlines(True) if not re.search(r'write\.(linux|rest|some)', l)))
    native.write_text(native.read_text().split('# ------------------------------------------------------------ shifts')[0])
    for name, text in {'hello': (NATIVE / 'hello.chyp').read_text(), 'shl': SHIFTS.replace('BOX', 'shl')}.items():
        (tmp_path / f'{name}.chyp').write_text(text)
    compile_program(str(tmp_path / 'hello.chyp'))
    assert 'will not notice when its output cannot be written' in capsys.readouterr().out
    assert subprocess.run([tmp_path / 'build' / 'hello'], capture_output=True, text=True).stdout == 'hello from chyp\n'
    with pytest.raises(Unsupported, match='shl is not supported'):
        compile_program(str(tmp_path / 'shl.chyp'))


def test_a_call_whose_result_is_known_but_may_never_end(tmp_path):
    """`choose` gives the same program whenever it ends, so nobody needs to look at what it gives. Its call was left out,
    and `choose` of -1 was not noticed to go on for ever."""
    text = '''import lib.process
gen quote.more : 0 -> 1
gen choose : 1 -> 1
gen quote.again : 0 -> 1
gen quote.last : 0 -> 1
def more = id * n.1 ; add
def choose = copy ; (id * quote.again * quote.last ; ite) * id ; run
def again = id * n.1 ; sub ; choose
def last = del ; quote.more
def main = two.arguments ; (choose * id ; run) * id ; print
'''
    (tmp_path / 'choose.chyp').write_text(text)
    compile_program(str(tmp_path / 'choose.chyp'))
    program = tmp_path / 'build' / 'choose'
    assert subprocess.run([program, '3', '5'], capture_output=True, text=True).stdout == '6\n'
    with pytest.raises(subprocess.TimeoutExpired):
        subprocess.run([program, '-1', '5'], capture_output=True, timeout=1)
