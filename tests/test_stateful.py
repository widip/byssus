"""Chapter 7 of Programs as Diagrams: the boxes of stateful.chyp against the same steps written in Python."""
import random
import shutil
from pathlib import Path

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.values import Name

EXAMPLE = Path(__file__).parent.parent / 'examples' / 'native' / 'entered.chyp'
USE = """import lib.run
import lib.process
import lib.stateful
gen quote.sum : 0 -> 1
gen quote.keep : 0 -> 1
gen quote.put.number : 0 -> 1
def sum = unpair ; add ; copy ; cons                                                     # (x . a) -> (x + a . x + a)
def keep = unpair ; copy * copy ; id * sw * id ; (sw ; sub) * mul ; cons                 # (x . a) -> (a - x . x * a)
def put.number = unpair ; print                                                         # (number . world) -> (0 . world)
def the.sum = quote.sum
def the.keep = quote.keep
def the.show = quote.put.number
def of = state.step.of ; cons
def program = state.program
def out = state.program * id ; state.out
def next = state.program * id ; state.next
def two = state.program * id * id ; state.run * id ; sw * id ; id * state.run ; id * del * id ; cons
def imperative = state.imperative
def padded = state.imperative * id * id ; state.run.padded * id ; sw * id ; id * state.run.padded ; id * fst * id ; id * cons ; cons
def trace = state.trace
def all = state.program * id ; state.all
def fixed = (state.fixed * id ; state.program) * id * id ; state.run * id ; sw * id ; id * state.out ; cons
gen quote.keep.next : 0 -> 1
gen quote.keep.out : 0 -> 1
gen quote.tell : 0 -> 1
gen quote.tell.double : 0 -> 1
gen quote.double : 0 -> 1
gen quote.any.program : 0 -> 1
gen quote.forgets : 0 -> 1
gen quote.make.program : 0 -> 1
def keep.next = unpair ; sw ; sub
def keep.out = unpair ; mul
def paired = quote.keep.next * quote.keep.out * id ; state.pair * id ; run
def watched = (state.watch * id * id) ; state.trace
def tell = unpair ; id * copy ; add * id ; cons                                          # (x . a) -> (x + a . a)
def tell.double = unpair ; id * copy ; id * (id * n.2 ; mul) * id ; add * id ; cons      # (y . a) -> (y + 2 a . a)
def double = id * n.2 ; mul
def any.program = unpair ; run                                                              # (program . a) -> (next program . b)
def doubles = quote.tell * quote.tell.double * quote.double * id * id ; state.simulated
def doubles.wrongly = quote.tell * quote.tell * quote.double * id * id ; state.simulated
def make.program = unpair ; state.program
def universal = copy * id * id ; (id * quote.any.program * (quote.make.program * id ; pev)) * id * id ; state.simulated
gen quote.make.keep : 0 -> 1
def make.keep = quote.keep * id ; state.imperative
def back = quote.make.keep * id ; state.process * id ; run
# not imperative (7.5): states 1 and 3 give the same program
def forgets = id * n.2 ; mod ; quote.keep * id ; state.imperative
def back.forgets = quote.forgets * id ; state.process * id ; run
def world.trace = state.world * id * id ; state.trace
def world.all = state.world * id * id ; state.program * id ; state.all ; snd
"""


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    folder = tmp_path_factory.mktemp('state')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'use.chyp').write_text(USE)
    prog = load(str(folder / 'use.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog)


def steps(rt, process, state, inputs):
    """The execution trace, one run of the process after the other."""
    outputs = []
    for a in inputs:
        state, b = rt.run_code(process, (state, a))
        outputs.append(b)
    return state, outputs


def chain(items):
    out = 0
    for x in reversed(items):
        out = (x, out)
    return out


def test_the_proofs_hold(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    path = tmp_path / 'laws.chyp'
    shutil.copy(tmp_path / 'lib' / 'stateful_laws.chyp', path)
    report = check_file(str(path))
    assert report.ok, report.errors
    assert not report.assumed and len(report.proofs) == 14


@pytest.mark.parametrize('name', ['sum', 'keep'])
def test_a_process_and_its_programs_do_the_same(rt, name):
    rng = random.Random(name)
    process = rt.call('the.' + name, [])
    for _ in range(100):
        x, a, b = (rng.randrange(-9, 10) for _ in range(3))
        middle, (first,) = steps(rt, process, x, [a])
        end, (_, second) = steps(rt, process, x, [a, b])
        assert middle == (x + a if name == 'sum' else a - x)
        assert first == (x + a if name == 'sum' else x * a)
        assert rt.call('of', [process, x, a]) == (middle, first)
        assert rt.call('out', [process, x, a]) == first
        assert rt.call('next', [process, x, a]) == rt.call('program', [process, middle])
        assert rt.call('two', [process, x, a, b]) == (first, second)
        assert rt.call('padded', [process, x, a, b]) == (first, (end, second))
        assert rt.call('imperative', [process, x])[0] == x
        # a state that never changes: both steps see x
        assert rt.call('fixed', [process, x, a, b]) == (rt.run_code(process, (x, a)), rt.run_code(process, (x, b)))


def test_traces(rt):
    rng = random.Random(0)
    for name in ('sum', 'keep'):
        process = rt.call('the.' + name, [])
        for n in range(8):
            x, inputs = rng.randrange(-9, 10), [rng.randrange(-9, 10) for _ in range(n)]
            end, outputs = steps(rt, process, x, inputs)
            assert rt.call('trace', [process, x, chain(inputs)]) == (end, chain(outputs))
            assert rt.call('trace', [process, x, 5]) == (x, 0)                    # 5 is not a list, so there are no inputs
            assert rt.call('all', [process, x, 5]) == (rt.call('program', [process, x]), 0)
            assert rt.call('all', [process, x, chain(inputs)]) == (rt.call('program', [process, end]), chain(outputs))


def test_the_whole_trace(rt):
    """watch shows every state: x0 -a1/b1-> x1 -a2/b2-> x2 ..."""
    process, x, seen = rt.call('the.keep', []), 4, []
    for a in (3, -2, 5):
        x, b = rt.run_code(process, (x, a))
        seen.append((x, b))
    assert rt.call('watched', [process, 4, chain([3, -2, 5])]) == (x, chain(seen))


def test_halves_simulations_and_the_way_back(rt):
    rng = random.Random(1)
    keep = rt.call('the.keep', [])
    wrong = 0
    for _ in range(100):
        x, a = rng.randrange(-9, 10), rng.randrange(-9, 10)
        step = rt.run_code(keep, (x, a))
        assert rt.call('paired', [(x, a)]) == rt.call('back', [(x, a)]) == step
        assert rt.call('doubles', [x, a]) == 1                     # y = 2 x all the way
        assert rt.call('doubles.wrongly', [x, a]) == (a == 0)
        assert rt.call('universal', [keep, x, a]) == 1              # running programs simulates every process (7.4 a)
        wrong += rt.call('back.forgets', [(x, a)]) != step         # then the process cannot be read back
    assert wrong > 50


def test_the_world_is_a_state(rt):
    """print of process.chyp, as a process: its state is the memory and what was printed."""
    show, world, inputs = rt.call('the.show', []), (0, 0), [12, -3, 0]
    for x in inputs:
        answer, world = rt.run_code(show, (x, world))
        assert answer == 0
    assert world[1] != 0
    assert rt.call('world.trace', [show, (0, 0), chain(inputs)]) == (world, chain([0, 0, 0]))
    assert rt.call('world.all', [show, (0, 0), chain(inputs)]) == chain([0, 0, 0])


def test_figure_7_1():
    """One step for each line, for a list of inputs. The trace is (7.2) in the book, which leaves out the line with `break`."""
    prog = load(str(EXAMPLE))
    assert not prog.errors, prog.errors
    rt = Runtime(prog)
    asks = [('ask', ('enter', i)) for i in range(5)]
    for numbers in ([3, 2, 2, 0], [0], [-5, 5, 0]):
        inputs, outputs = [0, 0], [0, 0]
        for i, n in enumerate(numbers, 1):
            inputs += [0, 0, n, 0, 0]                       # lines 2, 3, 4, 5, and 7 or 6
            outputs += [0, asks[i], 0, 0, 0]
        want = chain([*outputs, ('print', ('sum', sum(numbers))), ('exit', 0)])
        assert rt.run_code(('call', Name('session')), chain([*inputs, 0, 0]))[1] == want
