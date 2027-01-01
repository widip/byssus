"""examples/from-python: a file in Python and its translation do the same, what is not translated is refused with its line and a reason,
and what the proof of the isomorphism takes on trust holds for made-up programs."""
import collections
import random
import subprocess
import sys
from pathlib import Path

import pytest
from python_programs import (FOLDER, INPUTS, REFUSED, T, answer, change, code, front, interpreted, letters, load, python, printing_program, shaped, small_program,
                             small_python, value)

import make
from byssus.loader import Translator
from byssus.runtime import Runtime, _eq, deeply
from byssus.x86.build import compile_program


@pytest.fixture(autouse=True)
def depth():
    before = sys.getrecursionlimit()
    sys.setrecursionlimit(2500)          # Python 3.10 crashes in deeper recursions without an error
    yield
    sys.setrecursionlimit(before)


@pytest.fixture(scope='module')
def rt():
    return Runtime(load(str(FOLDER / 'isomorphism.chyp')))


@pytest.fixture
def folder(tmp_path):
    (tmp_path / 'lib').symlink_to(front.PRELUDE)
    return tmp_path


# ------------------------------------------------------------ files as people write them
def test_examples(folder):
    """compiled, they print what Python prints. table.py has everything that is translated"""
    source = (FOLDER / 'examples' / 'table.py').read_text()
    (folder / 'table.chyp').write_text(front.translate(source, 'table.py'))
    compile_program(str(folder / 'table.chyp'))
    r = subprocess.run([folder / 'build' / 'table'], capture_output=True)
    want = subprocess.run([sys.executable, FOLDER / 'examples' / 'table.py'], capture_output=True)
    assert (r.returncode, r.stdout) == (0, want.stdout) and b'11 is a prime number' in want.stdout
    (folder / 'status.chyp').write_text(front.translate((FOLDER / 'examples' / 'status_print.py').read_text(), 'status_print.py'))
    compile_program(str(folder / 'status.chyp'))
    for given, status, line in (((), 0, b'ok\n'), (('a', 'b'), 1, b'no arguments, please: 2\n')):
        r = subprocess.run([folder / 'build' / 'status', *given], capture_output=True)
        assert (r.returncode, r.stdout) == (status, line)


def test_the_command():
    """translate.py itself, both ways, and what it says about a file that it refuses"""
    run = lambda *a: subprocess.run([sys.executable, str(FOLDER / 'translate.py'), *map(str, a)], capture_output=True, text=True)
    r = run(FOLDER / 'examples' / 'gcd.py')
    assert r.returncode == 0 and 'def gcd.loop = ' in r.stdout, r.stderr
    r = run(FOLDER.parent / 'basics' / 'power.chyp', 'power')
    scope = {}
    exec(r.stdout, scope)
    name = [n for n in scope if n != '__builtins__'][-1]
    assert scope[name]((5, 3)) == 243
    r = run(__file__)
    assert r.returncode == 1 and 'no modules are translated' in r.stderr and 'Nothing was translated' in r.stderr


def test_bits_without_a_program(folder):
    """a file with functions only imports what has & and <<"""
    (folder / 'bits.chyp').write_text(front.translate('def bits(a, b):\n    return (a & b) + (a | b) * 2 + ((a ^ b) << 1) + (b >> 1)\n', 'bits.py'))
    assert Runtime(load(str(folder / 'bits.chyp'))).call('bits', [12, 10]) == (12 & 10) + (12 | 10) * 2 + ((12 ^ 10) << 1) + (10 >> 1)


SIDES = '''def f(x, z):
    for z in range(6, 5, x):
        x = 4 + z * z - x if z or type(z) is int else z if type(z) is tuple else z
        if -1 <= x:
            return x + z * z - x
    z -= 7 - -1
    i = 3
    while i > 0:
        i = i - 1
        if type(z) is tuple or i < z:
            y = (2, 8) + (i ^ i)
            a = y + -1 * y - y % (z + y)
        else:
            x = i ^ (x - i)
            z *= x // x
        y, b = x, z & x
        if z < -1:
            return i
    return x % z * (-1 ^ x)


def main(argc, argv):
    print(f(argc, (argc, 1)))
'''


def test_a_side_that_never_runs(folder):
    """the last loop begins with i = 3, so its first test needs no jump to the end. The assembly has one, and reading it back takes that as it is.
    The program adds a pair to a number, so it stops, as Python does"""
    (folder / 'sides.chyp').write_text(front.translate(SIDES, 'sides.py'))
    compile_program(str(folder / 'sides.chyp'))
    assert subprocess.run([folder / 'build' / 'sides'], capture_output=True).returncode == 1


@pytest.mark.parametrize('source, line, words', REFUSED)
def test_refused(source, line, words):
    with pytest.raises(front.Refused) as e:
        front.translate(source, 'f.py')
    assert any(n == line and words in why for n, _, why in e.value.reasons), str(e.value)


def outcome(source, folder, native=False):
    """what happened: 'same', or why there was nothing to compare"""
    chyp = front.translate(source, 'p.py')
    if '\ndef main = ' not in chyp:
        return 'only functions'
    how, want = python(source)
    if how != 'answer':
        return 'Python ' + how
    if any(int(''.join(filter(str.isdigit, w)) or 0) >> 63 for w in want.decode().split()):
        return 'a number of more than 64 bits'
    (folder / 'p.chyp').write_text(chyp)
    if native:
        compile_program(str(folder / 'p.chyp'))
        r = subprocess.run([folder / 'build' / 'p'], capture_output=True, timeout=60)
        if r.returncode and b'64 bits' in r.stderr:
            return 'a number of more than 64 bits'
        got = 'answer', (r.returncode, r.stdout)
    else:
        got = answer(interpreted, str(folder / 'p.chyp'), seconds=60)      # Python has ended by now. Reading the library alone can take 2 seconds
    if got[0] in ('late', 'deep'):
        return 'Chyp ' + got[0]
    assert got == ('answer', (0, want)), source
    return 'same'


@pytest.mark.parametrize('seed', range(4))
def test_print(folder, seed):
    """made-up programs that print, with names that the library has"""
    R, count = random.Random(seed), collections.Counter()
    for _ in range(45):
        count[outcome(printing_program(R), folder)] += 1
    print(dict(count))
    assert count['same'] >= 10, count              # Python stops with an error in about half of them


@pytest.mark.parametrize('seed', range(4))
def test_print_compiled(folder, seed):
    R, count = random.Random(100 + seed), collections.Counter()
    while count['same'] < 3:
        count[outcome(printing_program(R), folder, native=True)] += 1
        assert sum(count.values()) < 100, count


def test_files_with_mistakes(folder):
    """what is refused has a line of the file and a reason, and what is not does the same as in Python"""
    R, count = random.Random(7), collections.Counter()
    for _ in range(400):
        source = change(R, printing_program(R))
        try:
            count[outcome(source, folder)] += 1
        except front.Refused as e:
            assert e.reasons and all(why and 1 <= n <= source.count('\n') + 1 for n, _, why in e.reasons), source
            count['refused'] += 1
    print(dict(count))
    assert count['same'] >= 10 and count['refused'] >= 150, count


# ------------------------------------------------------------ the isomorphism, and small Python against Python itself
def test_the_files_are_those_that_make_py_writes():
    made = make.sources()
    assert (FOLDER / 'python' / 'sources.py').read_text() == made['sources.py']
    assert Path(T.__file__).read_text() == make.packaged(made['translator.py'])
    for name, t in deeply(make.chyp_files).items():
        assert (FOLDER / name).read_text() == t, name


@pytest.mark.parametrize('seed', range(3))
def test_small_python(rt, seed):
    """a program in small Python is the same after chi and kappa, and gives the same answers as Python and as its translation"""
    R, count = random.Random(seed), collections.Counter()
    for _ in range(100):
        source, k = small_program(R)
        y = letters(source)
        x = rt.call('chi', [y])
        assert _eq(rt.call('kappa', [x]), y), source
        assert rt.call('py.to_chyp', [y]) == T.to_chyp(y) != 0, source       # the translator in Chyp and in Python
        f = small_python(y, True)
        for _ in range(3):
            a = shaped(R, k)
            r, chyp, own = answer(rt.call, 'run.python', [y, a]), answer(rt.run_code, x, a), answer(f, a)
            for other in (chyp, own):
                if r[0] == other[0] == 'answer':
                    assert _eq(r[1], other[1]), (source, a)
                    count['same'] += 1
                else:
                    assert {r[0], other[0]} & {'late', 'deep', 'stops'} and 'stops' not in (r[0], chyp[0]), (source, a)
                    count[other[0]] += 1
    print(dict(count))
    assert count['same'] >= 300, count


def test_chyp_programs(rt):
    """a Chyp program is the same after kappa and chi, and its Python gives the same answers, in Python too. Values that are no program as well"""
    R, count = random.Random(11), collections.Counter()
    for i in range(150):
        x = rt.call('py.closed', [code(R, R.randrange(5)) if i % 3 else value(R, R.randrange(7))])
        y = rt.call('kappa', [x])
        assert _eq(rt.call('chi', [y]), x), x
        own = small_python(rt.call('into.python', [x]))
        for a in R.sample(INPUTS, 3):
            r = answer(rt.run_code, x, a)
            for other in (answer(rt.call, 'run.python', [y, a]), answer(own, a)):
                if r[0] == other[0] == 'answer':
                    assert _eq(r[1], other[1]), (x, a)
                    count['same'] += 1
                else:
                    count[other[0]] += 1
    print(dict(count))
    assert count['same'] >= 800, count


def test_laws():
    """every rule of isomorphism_laws.chyp gives the same on both sides; a rule that erases a box: the box ends"""
    p = load(str(FOLDER / 'isomorphism_laws.chyp'))
    rt, tr = Runtime(p), Translator(p)
    tr.kinds()
    tr.comp_branch.setdefault('?', -1)
    R, tries = random.Random(5), collections.Counter()

    def sample():
        k = R.random()
        if k < .25:
            return code(R, R.randrange(4))
        if k < .4:
            return letters(small_program(R)[0])
        if k < .5:
            return rt.call(R.choice(['into.python', 'into.chyp']), [R.choice([code(R, 2), letters(small_program(R)[0]), 5])])
        return R.choice([0, 1, 2, 'seq']) if k < .8 else value(R, 3)
    mine = [n for n in p.state.stated if p.state.where[n][0].endswith('isomorphism_laws.chyp')]
    assert len(mine) == 46
    for n in mine:
        rule = p.state.rules[n]
        sides = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
        for _ in range(50):
            x = [sample() for _ in rule.lhs.inputs()]
            if not rule.lhs.outputs():
                if n[4:] in rt.codes:
                    assert answer(rt.call, n[4:], x)[0] == 'answer', (n, x)
                tries[n] += 1
                continue
            if len(x) > 1 and R.random() < .4:
                x[1] = x[0]
            v = x[-1] if x else 0
            for w in reversed(x[:-1]):
                v = (w, v)
            a, b = (answer(rt.run_code, s, v) for s in sides)
            if a[0] == b[0] == 'answer':
                assert _eq(a[1], b[1]), (n, x)
                tries[n] += 1
        assert tries[n] >= 25, (n, tries[n])


def test_the_proof_loads():
    """byssus's own reader has nothing to say about it. Chyp checks the steps: tools/upstream_check.py"""
    assert not load(str(FOLDER / 'isomorphism_proof.chyp')).errors
