"""One layer, two systems: qemu.chyp does what system.chyp says, and the machine that QEMU makes does what Linux does."""
import os
import random
import shutil
import socket
import subprocess
import sys
import time

import pytest

from byssus.boot import FIRMWARE, QEMU
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, _poke, deeply
from test_native import EXAMPLES, HIGH, PRELUDE, folder, native, needs_tools  # noqa: F401

needs_qemu = pytest.mark.skipif(not shutil.which(QEMU) or not any(map(os.path.isfile, FIRMWARE)), reason='needs QEMU and OVMF')
LINE = 65536                                     # qemu.line


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    d = tmp_path_factory.mktemp('system')
    shutil.copytree(PRELUDE, d / 'lib')
    (d / 'both.chyp').write_text('''import lib.x86.system.qemu
import lib.process
gen quote.seen : 0 -> 1
def seen = id
def see = quote.seen * id * id ; cons * id ; cons ; qemu.enter
''')
    prog = load(str(d / 'both.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog)


def chain(data):
    out = 0
    for b in reversed(data):
        out = (b, out)
    return out


def printed(out):
    """All bytes for each file. Linux takes many at once, and a serial port one by one."""
    text, entries = {1: b'', 2: b''}, []
    while isinstance(out, tuple):
        out, e = out
        entries.append(e)
    for to, data in reversed(entries):
        while isinstance(data, tuple):
            text[to] += bytes([data[0]])
            data = data[1]
    return text


def test_write_and_exit_mean_the_same(rt):
    rng = random.Random(1)
    for n in (0, 1, 2, 9):
        data = bytes(rng.randrange(256) for _ in range(n))
        mem = 0
        for i, b in enumerate(data):
            mem = _poke(((4096 + i, 1), b), mem)
        for to in (1, 2):
            said = rt.call('write', [to, 4096, n, (mem, 0)])
            sent = rt.call('qemu.write', [to, 4096, n, (mem, (7, (8, 0)))])
            assert sent[0] == said[0] == mem and sent[1][:1] == (7,) and sent[1][1][0] == 8
            assert printed(sent[1][1][1]) == printed(said[1]) == {to: data, 3 - to: b''}
    for status in (0, 1, 255, 256, -1):
        got, devices = rt.call('qemu.exit', [status, (0, (0, (0, 5)))])
        assert (got, devices[1][1]) == rt.call('exit', [status, (0, 5)])


@pytest.mark.parametrize('line', ['', '5', '5 3', '  5   -3 ', 'a' * 50 + ' b'])
def test_arguments_are_as_linux_leaves_them(rt, line):
    argc, (argv, (mem, _)) = deeply(lambda: rt.call('see', [0, (0, (chain(line.encode()), (0, 0)))]))
    words = [b'', *line.encode().split()]
    assert argc == len(words)

    def peek(at, size):
        return rt.call('read.word' if size == 8 else 'read.byte', [at, (mem, 0)])[0]
    for i, w in enumerate(words):
        at = peek(argv + 8 * i, 8)
        assert bytes(peek(at + k, 1) for k in range(len(w) + 1)) == w + b'\0'
    assert peek(argv + 8 * argc, 8) == 0


def boot(path, *args):
    folder, name = os.path.split(str(path))
    r = subprocess.run([sys.executable, '-m', 'byssus', 'boot', os.path.join(folder, 'build', os.path.splitext(name)[0] + '.efi'), *args],
                       capture_output=True, timeout=100, env={**os.environ, 'PYTHONPATH': os.path.join(os.path.dirname(__file__), '..')})
    return r.returncode, r.stdout, r.stderr


@needs_tools
@needs_qemu
@pytest.mark.parametrize('name, runs', [
    ('hello', ['']),
    ('power', ['5 3', '5 -3', '63 2', 'x 1', '1']),
    ('reverse', ['1 5', f'{HIGH} {HIGH}', '1 40000000']),     # lists, and a stack that gets full
    ('sums', ['3 1000']),                                     # a program made while running, for the interpreter: there is no `as`
    ('axpy', ['1 2 3 10 20 30']),
])
def test_a_machine_without_linux_gives_the_same(folder, name, runs):  # noqa: F811
    path = folder / f'{name}.chyp'
    assert main(['compile', str(path)]) == 0
    assert main(['compile', str(path), '--for', 'qemu']) == 0
    for args in runs:
        assert boot(path, *args.split()) == native(path, *args.split()), args


@needs_tools
@needs_qemu
def test_too_many_letters_are_refused(folder):  # noqa: F811
    path = folder / 'power.chyp'
    assert main(['compile', str(path), '--for', 'qemu']) == 0
    ok, far = '0' * 4091 + '5 3', '0' * 4092 + '5 3'
    assert boot(path, *ok.split()) == (0, b'243\n', b'')
    assert boot(path, *far.split()) == (1, b'', b'this program takes another number of arguments\n')


def test_boot_says_what_is_wrong(tmp_path, capsys):
    assert main(['boot', str(tmp_path / 'none.efi')]) == 1
    assert 'no such file' in capsys.readouterr().err


@needs_qemu
def test_a_file_that_is_no_program(tmp_path, capfd):
    (tmp_path / 'bad.efi').write_bytes(b'no program' * 1000)
    assert main(['boot', str(tmp_path / 'bad.efi')]) == 1
    assert 'without a status' in capfd.readouterr().err


# ------------------------------------------------------------ what comes in

def coming(data, to=0, state=0):
    return (state, (to, chain(data)))


def lines_of(rt, printed):
    """Every line that read.line gives, with its length."""
    world, out = (0, printed), []
    while True:
        n, world = deeply(lambda: rt.call('read.line', [world]))
        if n < 0:
            return out
        out.append(bytes(rt.call('read.byte', [131072 + i, world])[0] for i in range(n + 1)))


@pytest.mark.parametrize('data', [b'', b'\n', b'a', b'a\nbc\n\nd', b'ab\x08c\n\x08d\x7f\x7fe'])
def test_lines(rt, data):
    want = {b'ab\x08c\n\x08d\x7f\x7fe': [b'ac', b'e']}.get(data, data.splitlines())
    assert lines_of(rt, coming(data)) == [w + b'\0' for w in want]


def test_numbers_come_in(rt):
    world = (0, coming(b'12\n-7'))
    for want in ((1, 12), (1, -7), (0, 0)):
        got, (number, world) = rt.call('read.number', [world])
        assert (got, number) == want


def read_with(rt, box, printed, most=50):
    """What `read` or `qemu.read` gives, one byte after the other."""
    world, out = (0, printed if box == 'read' else (0, (0, printed))), b''
    for _ in range(most):
        n, world = deeply(lambda: rt.call(box, [9, world]))
        if not n:
            assert rt.call(box, [9, world])[0] == 0       # and it stays the end
            return out
        out += bytes([rt.call('read.byte', [9, world])[0]])
    raise AssertionError('no end')


def test_the_serial_port_gives_what_linux_gives(rt):
    data = b'some text\n'
    assert read_with(rt, 'read', coming(data)) == read_with(rt, 'qemu.read', coming(data + b'\4')) == data


UP = 128
A, C, D, ONE, ENTER, SHIFT, RIGHT, CTRL, LEFT = 30, 46, 32, 2, 28, 42, 54, 29, 75


@pytest.mark.parametrize('keys, want', [
    ([A, A + UP, ONE, ONE + UP, ENTER], b'a1\n'),
    ([SHIFT, A, ONE, SHIFT + UP, A, RIGHT, A, RIGHT + UP, A], b'A!aAa'),
    ([CTRL, C, CTRL + UP, C], b'c'),
    ([224, LEFT, 224, LEFT + UP, 59, 86, 0, A], b'a'),              # keys without a character
])
def test_keys(rt, keys, want):
    assert read_with(rt, 'qemu.read', coming(bytes([*keys, CTRL, D]), 3)) == want


def press(path, keys, tmp_path):
    """Start a program, and press keys on the keyboard of the machine as QEMU's monitor does."""
    from byssus.boot import CLEAR, command
    out, err, monitor = (str(tmp_path / n) for n in ('out', 'err', 'monitor'))
    c = command(str(path.parent / 'build' / (path.stem + '.efi')), [], out, err)
    c[c.index('-monitor') + 1] = f'unix:{monitor},server,nowait'
    qemu = subprocess.Popen(c, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
    try:
        end = time.time() + 60
        started = b''
        while time.time() < end and not started.endswith(b'ready\n'):
            time.sleep(0.1)
            started = open(out, 'rb').read() if os.path.exists(out) else b''
        with socket.socket(socket.AF_UNIX) as s:
            s.connect(monitor)
            for k in keys:
                s.send(f'sendkey {k} 20\n'.encode())
                time.sleep(0.1)
            code = qemu.wait(60)
    finally:
        qemu.kill()
        qemu.wait()
    return code // 2, CLEAR.sub(b'', open(out, 'rb').read(), count=1)


@needs_tools
@needs_qemu
def test_a_keyboard(folder, tmp_path):  # noqa: F811
    path = folder / 'typed.chyp'
    path.write_text((folder / 'echo.chyp').read_text().replace(
        'def main = no.arguments ; echo', 'gen s.ready : 0 -> 1\ndef main = no.arguments ; n.1 * s.ready * id ; write.text ; echo'))
    assert main(['compile', str(path), '--for', 'qemu']) == 0
    assert press(path, 'shift-h i shift-1 x backspace left ret ctrl-d'.split(), tmp_path) == (0, b'ready\nHi!x\x08 \x08\nHi!\n')


@needs_tools
@needs_qemu
def test_what_comes_in_is_the_same_as_on_linux(folder):  # noqa: F811
    for name, data in (('sum', b'1\n-3\n44'), ('sum', b''), ('sum', b'1\nx\n'), ('sum', b'9' * 30), ('echo', b'a\n\n' + b'x' * 5000 + b'\nb')):
        path = folder / f'{name}.chyp'
        assert main(['compile', str(path)]) == 0
        assert main(['compile', str(path), '--for', 'qemu']) == 0
        linux = subprocess.run([str(folder / 'build' / name)], input=data, capture_output=True, timeout=20)
        qemu = subprocess.run([sys.executable, '-m', 'byssus', 'boot', str(folder / 'build' / f'{name}.efi')], input=data, capture_output=True,
                              timeout=100, env={**os.environ, 'PYTHONPATH': os.path.join(os.path.dirname(__file__), '..')})
        assert (qemu.returncode, qemu.stdout, qemu.stderr) == (linux.returncode, linux.stdout, linux.stderr), (name, data[:9])
