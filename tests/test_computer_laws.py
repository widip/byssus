"""The equations about programs in computer_laws.chyp, on programs that byssus check does not try."""
import random
import shutil

import pytest

from byssus.check import check_file, within
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

USE = """import lib.run
import lib.computer_laws
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen quote.sum : 0 -> 1
def sum = copy ; fst * (snd ; copy ; fst * snd ; add) ; mul
def three        = quote.sum * id * id * id ; pev * id * id ; pev * id ; run
def three.twice  = quote.sum * id * id * id ; smix * id * id ; smix * id ; run
def three.mixed  = quote.sum * id * id * id ; smix * id * id ; pev * id ; run
def smixed = smix * id ; run
# (itself . n) -> n!, with no definition that names itself
gen quote.fact : 0 -> 1
gen quote.fact.on : 0 -> 1
gen quote.fact.end : 0 -> 1
def fact.on = copy ; (copy ; fst * (snd ; id * n.1 ; sub) ; run) * snd ; mul
def fact.end = del ; n.1
def fact = copy ; ((snd ; n.0 * id ; lt) * quote.fact.on * quote.fact.end ; ite) * id ; run
def factorial = quote.fact * id ; fixpoint * id ; run
"""
OPS = ['fst', 'snd', 'pairp', 'eq', 'lt', 'add', 'sub', 'mul', 'div', 'mod', 'assoc', 'run', 'pev', 'comp', 'dyn']


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    folder = tmp_path_factory.mktemp('laws')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'use.chyp').write_text(USE)
    prog = load(str(folder / 'use.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog)


def test_the_proofs_hold(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    path = tmp_path / 'laws.chyp'
    shutil.copy(tmp_path / 'lib' / 'computer_laws.chyp', path)
    report = check_file(str(path))
    assert report.ok, report.errors
    assert report.assumed == ['smix_run', 'smix_plain_run'] and len(report.proofs) == 9         # smix may never end, and the file says that they are not proved


def test_specializing_what_was_specialized(rt):
    """The first smix gives a program of the form (rec . ...). The second one used to take it for `id`."""
    for a, b, c in ((2, 3, 4), (-5, 0, 7)):
        assert rt.call('three', [a, b, c]) == rt.call('three.twice', [a, b, c]) == rt.call('three.mixed', [a, b, c]) == a * (b + c)


def test_a_program_that_gets_itself_by_a_fixpoint(rt):
    assert [rt.call('factorial', [n]) for n in range(6)] == [1, 1, 2, 6, 24, 120]


def value(rng, depth=2):
    if depth == 0 or rng.random() < .6:
        return rng.choice([0, 1, 2, 3, -1, 'a'])
    return value(rng, depth - 1), value(rng, depth - 1)


def program(rng, depth):
    kind = rng.random()
    if depth and kind < .35:
        return 'seq', (program(rng, depth - 1), program(rng, depth - 1))
    if depth and kind < .65:
        return 'fork', (program(rng, depth - 1), program(rng, depth - 1))
    if depth and kind < .8:
        return 'if', (program(rng, depth - 1), (program(rng, depth - 1), program(rng, depth - 1)))
    if depth and kind < .85:
        return 'const', program(rng, depth - 1)
    if kind < .88:
        return rng.choice([3, 'a', ('no.program', 1), ('seq', 2)])        # these give 0
    return rng.choice([('id', 0), ('const', value(rng)), ('op', rng.choice(OPS))])


@pytest.mark.parametrize('seed', range(2))
def test_smix_is_pev(rt, seed):
    rng = random.Random(seed)
    for _ in range(700):
        p, y, a, b = program(rng, rng.randrange(1, 5)), value(rng), value(rng), value(rng)
        want = within(5, lambda: rt.run_code(p, (y, (a, b))))
        once = rt.call('smix', [p, y])
        assert rt.run_code(once, (a, b)) == want, (p, y, a, b)
        assert rt.run_code(rt.call('smix', [once, a]), b) == want, (p, y, a, b)
