"""A program and the world as two processes: interact.chyp."""
import random
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from test_native import needs_tools
from test_stateful import chain
from test_system import needs_qemu

EXAMPLE = Path(__file__).parent.parent / 'examples' / 'native' / 'entered.chyp'
USE = """import lib.run
import lib.interact
import lib.stateful
gen quote.script : 0 -> 1
gen quote.lines : 0 -> 1
gen quote.adds.start : 0 -> 1
gen quote.adds.got : 0 -> 1
gen quote.adds.more : 0 -> 1
gen quote.adds.end : 0 -> 1
gen quote.adds.stop : 0 -> 1
def script = fst ; unpair ; sw ; cons                                 # the state is the list of requests that are left
def lines = unpair ; unpair * id ; id * cons ; run                    # ((line that is next . state) . answer)
def adds.start = fst ; quote.adds.got * id ; cons ; id * to.read ; cons
def adds.got = copy ; ((snd ; id * s.end ; eq) * quote.adds.end * quote.adds.more ; ite) * id ; run
def adds.more = unpair ; add ; quote.adds.got * id ; cons ; id * to.read ; cons
def adds.end = fst ; copy ; (quote.adds.stop * id ; cons) * to.print ; cons
def adds.stop = fst ; copy ; id * to.exit ; cons
def scripted = quote.script * id ; state.program
def adds = quote.lines * (quote.adds.start * n.0 ; cons) ; state.program
def quits = quote.lines * (quote.adds.stop * n.2 ; cons) ; state.program
def talk = scripted * id ; interact
def one.step = cons ; interact.world
def world.steps = world.process * id * id ; state.trace
def requests = to.print * to.write * to.ask * to.text * to.exit * to.read * to.line ; id * id * id * id * id * cons ; id * id * id * id * cons ; id * id * id * cons ; id * id * cons ; id * cons ; cons
gen quote.shows : 0 -> 1
def shows = unpair ; add ; copy ; id * to.exit ; cons                   # stops with (the state + the answer that it gets) as status
def first = quote.shows * id * id ; state.program * id ; interact
def table = (n.1 * adds ; cons) * ((n.2 * quits ; cons) * n.0 ; cons) ; cons
def main = one.argument ; (id * table ; assoc) * id ; interact         # which program: only known while it runs
"""
ECHO = """import lib.run
import lib.interact
gen n.10 : 0 -> 1
gen quote.reads : 0 -> 1
gen quote.says : 0 -> 1
gen quote.says.it : 0 -> 1
gen quote.says.end : 0 -> 1
gen quote.lines : 0 -> 1
# every line that comes in, with a - in front of each
def lines = unpair ; unpair * id ; id * cons ; run
def reads = del ; (quote.says * n.0 ; cons) * to.line ; cons
def says.end = del ; (quote.reads * n.0 ; cons) * (n.0 ; to.exit) ; cons
def says.it = snd ; (quote.reads * n.0 ; cons) * id ; id * (n.45 * id ; cons ; to.text) ; cons
def says = copy ; ((snd ; id * s.end ; eq) * quote.says.end * quote.says.it ; ite) * id ; run
def main = del * del * id ; (quote.lines * (quote.reads * n.0 ; cons) ; state.program) * id ; interact
"""


def said(out):
    """What was printed. The same list has what is still to come in, as file 0."""
    text = b''
    while isinstance(out, tuple):
        out, (to, data) = out
        part = b''
        while to == 1 and isinstance(data, tuple):
            part += data[0].encode() if isinstance(data[0], str) else bytes([data[0]])
            data = data[1]
        text = part + text
    return text


def world(data=b''):
    return 0, (0, (0, chain(data)))


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    folder = tmp_path_factory.mktemp('interact')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'use.chyp').write_text(USE)
    prog = load(str(folder / 'use.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog)


def test_the_proofs_hold(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    path = tmp_path / 'laws.chyp'
    shutil.copy(tmp_path / 'lib' / 'interact_laws.chyp', path)
    report = check_file(str(path))
    assert report.ok, report.errors
    assert not report.assumed and len(report.proofs) == 7


def test_the_boxes_for_requests(rt):
    a, b, c, d, e = 1, 2, 3, 4, 5
    assert rt.call('requests', [a, b, c, d, e]) == (('print', a), (('write', b), (('ask', c), (('text', d), (('exit', e), (('read', 0), ('line', 0)))))))
    assert rt.call('first', [7, world()]) == (7, world())     # the first answer is 0


def letters(x):
    return chr(x[0]) + letters(x[1]) if isinstance(x, tuple) else ''


def test_requests(rt):
    """Random lists of requests: what is printed, what each one answers, and the status."""
    rng = random.Random(0)
    for _ in range(80):
        numbers = [rng.randrange(-99, 100) for _ in range(rng.randrange(4))]
        left, text, requests, answers = list(numbers), '', [], []
        for _ in range(rng.randrange(7)):
            kind, v = rng.choice(['print', 'write', 'ask', 'read', 'line', 'text', 'other', 0]), rng.choice([0, 12, -7, 'word'])
            v = chain(rng.choice([b'', b'a', b'two lines\n'])) if kind == 'text' else 0 if kind in ('read', 'line') else v
            requests.append(0 if kind == 0 else (kind, v))
            text += {'print': f'{v}\n', 'write': f'{v}', 'ask': f'{v} ', 'text': letters(v)}.get(kind, '')
            answer = left.pop(0) if left and kind in ('ask', 'read', 'line') else 'end'
            answers.append(0 if kind not in ('ask', 'read', 'line') else chain(str(answer).encode()) if kind == 'line' and answer != 'end' else answer)
        typed, status = ''.join(f'{n}\n' for n in numbers).encode(), rng.randrange(256)
        code, out = rt.call('talk', [chain([*requests, ('exit', status), ('print', 'too late')]), world(typed)])
        assert code == status
        assert said(out[1]).decode() == text, requests
        # the world alone, as a process, and box after box
        end, got = rt.call('world.steps', [world(typed), chain(requests)])
        assert got == chain(answers), requests
        w = world(typed)
        for r, a in zip(requests, answers):
            b, w = rt.call('one.step', [r, w])
            assert b == a
        assert w == end


@needs_tools
def test_programs_that_come_out_of_memory(rt, tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'use.chyp').write_text(USE)
    assert main(['compile', str(tmp_path / 'use.chyp')]) == 0
    for args, typed, wanted in (('1', b'3\n-5\n44', (42, b'42\n')), ('1', b'', (0, b'0\n')), ('2', b'7\n', (2, b''))):
        done = subprocess.run([tmp_path / 'build' / 'use', args], input=typed, capture_output=True, timeout=60)
        assert (done.returncode, done.stdout) == wanted


@needs_tools
def test_lines_as_lists(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'echo.chyp').write_text(ECHO)
    assert main(['compile', str(tmp_path / 'echo.chyp')]) == 0
    done = subprocess.run([tmp_path / 'build' / 'echo'], input=b'one\n\nthree 3', capture_output=True, timeout=60)
    assert (done.returncode, done.stdout) == (0, b'-one--three 3')


ENTERED = ((b'3\n2\n2\n0\n9\n', b'(enter . 1) (enter . 2) (enter . 3) (enter . 4) (sum . 7)\n'), (b'5\n', b'(enter . 1) (enter . 2) (sum . 5)\n'))


@pytest.fixture(scope='module')
def example(tmp_path_factory):
    folder = tmp_path_factory.mktemp('entered')
    shutil.copytree(PRELUDE, folder / 'lib')
    shutil.copy(EXAMPLE, folder)
    return folder / 'entered.chyp'


@needs_tools
def test_figure_7_1_on_linux(example):
    assert main(['compile', str(example)]) == 0
    for typed, wanted in ENTERED:
        done = subprocess.run([example.parent / 'build' / 'entered'], input=typed, capture_output=True, timeout=60)
        assert (done.returncode, done.stdout) == (0, wanted)


@needs_qemu
def test_figure_7_1_without_linux(example):
    assert main(['compile', str(example), '--for', 'qemu']) == 0
    for typed, wanted in ENTERED:
        done = subprocess.run([sys.executable, '-m', 'byssus', 'boot', str(example.parent / 'build' / 'entered.efi')], input=typed, capture_output=True, timeout=60)
        assert (done.returncode, done.stdout) == (0, wanted)
