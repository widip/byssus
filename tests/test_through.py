"""state.through: a process whose state is one part of a larger state, against the same steps written in Python."""
import random
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

USE = """import lib.run
import lib.process
import lib.through
import lib.array_part
import lib.memory_part
gen quote.counter : 0 -> 1
gen n.4096 : 0 -> 1
def counter = unpair ; add ; copy ; id * (id * n.2 ; mul) ; cons                    # (x . a) -> (x + a . 2 * (x + a))
def in.first = part.first * quote.counter * id * id ; state.through * id * id ; state.trace
def in.second = part.second * quote.counter * id * id ; state.through * id * id ; state.trace
def in.place = part.place * quote.counter * id * id ; state.through * id * id ; state.trace
def in.word = part.word * quote.counter * id * id ; state.through * id * id ; state.trace
# the second half of the first half: a part of a part
def in.both = part.first * (part.second * quote.counter ; state.through) * id * id ; state.through * id * id ; state.trace
def as.program = part.second * quote.counter * id ; state.through * id ; state.program
def as.program.all = as.program * id ; state.all ; snd
gen n.8 : 0 -> 1
def put.word = id * id * unpair ; ((id * n.8 ; cons) * id ; cons) * id * id ; poke * id ; cons
def get.word = read.word ; id * del
"""


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    folder = tmp_path_factory.mktemp('through')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'use.chyp').write_text(USE)
    return Runtime(load(str(folder / 'use.chyp')))


def chain(items):
    out = 0
    for x in reversed(items):
        out = (x, out)
    return out


def count(x, inputs):
    """The counter by itself: its last state and what it gave."""
    outputs = []
    for a in inputs:
        x += a
        outputs.append(2 * x)
    return x, chain(outputs)


def cases(name):
    rng = random.Random(name)
    for n in range(12):
        yield rng, [rng.randrange(-9, 10) for _ in range(n % 6)]


def test_the_proofs_hold(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    path = shutil.copy(tmp_path / 'lib' / 'through_laws.chyp', tmp_path / 'laws.chyp')
    report = check_file(str(path))
    assert report.ok, report.errors
    names = {p.name if hasattr(p, 'name') else str(p) for p in report.proofs}
    assert {'state.through.runs', 'state.through.first', 'state.through.second'} <= names


def test_the_halves_of_a_pair(rt):
    for rng, inputs in cases('pair'):
        x, other = rng.randrange(99), rng.randrange(99)
        end, outputs = count(x, inputs)
        assert rt.call('in.first', [(x, other), chain(inputs)]) == ((end, other), outputs)
        assert rt.call('in.second', [(other, x), chain(inputs)]) == ((other, end), outputs)
        assert rt.call('in.both', [((other, x), 7), chain(inputs)]) == (((other, end), 7), outputs)
        assert rt.call('as.program.all', [(other, x), chain(inputs)]) == outputs


def test_a_place_of_an_array(rt):
    for rng, inputs in cases('array'):
        items = [rng.randrange(1, 99) for _ in range(5)]
        i = rng.randrange(5)
        end, outputs = count(items[i], inputs)
        assert rt.call('in.place', [i, chain(items), chain(inputs)]) == (chain(items[:i] + [end] + items[i + 1:]), outputs)


def test_a_place_that_is_not_there(rt):
    """The process sees 0 at every step, and the array stays."""
    for i in (3, 10, -1):
        assert rt.call('in.place', [i, chain([5, 6, 7]), chain([1, 2, 3])]) == (chain([5, 6, 7]), chain([2, 4, 6]))


def test_a_word_of_memory(rt):
    for rng, inputs in cases('memory'):
        x = rng.randrange(1, 99)
        world = rt.call('put.word', [4096, x, (0, 0)])
        world = rt.call('put.word', [4104, 1234, world])
        end, outputs = count(x, [abs(a) for a in inputs])
        after, gave = rt.call('in.word', [4096, world, chain([abs(a) for a in inputs])])
        assert gave == outputs
        assert rt.call('get.word', [4096, after]) == end
        assert rt.call('get.word', [4104, after]) == 1234


def test_a_native_program(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    shutil.copy(Path(__file__).parent.parent / 'examples' / 'native' / 'parts.chyp', tmp_path)
    subprocess.run([sys.executable, '-m', 'byssus', 'compile', 'parts.chyp'], cwd=tmp_path, check=True, capture_output=True, timeout=300)
    done = subprocess.run([tmp_path / 'build' / 'parts'], capture_output=True, text=True, timeout=60)
    assert (done.returncode, done.stdout) == (0, '(1 . 14)\n22\n')
