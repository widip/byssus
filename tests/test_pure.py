"""lib/pure/ against lib/machine/: the same yes and no, the same choice, and the same numbers."""
import glob
import re
import shutil

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

FILE = """import lib.machine.meaning
gen quote.half.asks : 0 -> 1
gen quote.above : 0 -> 1
gen quote.lower : 0 -> 1
def one.more = pure.next
def there = to.machine
def back = to.pure
def pick.run = truth * id * id ; pure.ite
def pick.box = ite
def both.add = pure.add ; to.machine
def both.mul = pure.mul ; to.machine
def type.of = pure.type.number
def half.asks = unpair ; to.machine * to.machine ; copy * id ; add * id ; lt ; truth ; id * (pure.zero ; pure.next) * pure.zero ; pure.ite
def half = quote.half.asks * id ; pure.search ; to.machine       # the first n with n + n >= x
def above = unpair ; to.machine * to.machine ; sw ; lt ; truth
def lower = fst ; pure.before
def least = quote.above * quote.lower * id * id ; pure.while ; to.machine
"""


@pytest.fixture(scope='module')
def call(tmp_path_factory):
    d = tmp_path_factory.mktemp('pure')
    (d / 'lib').symlink_to(PRELUDE)
    (d / 'a.chyp').write_text(FILE)
    prog = load(str(d / 'a.chyp'))
    assert not prog.errors
    return Runtime(prog).call


def test_ite(call):
    for c in (0, 1, 2, -1, 10**9):
        assert call('pick.run', [c, 'a', 'b']) == call('pick.box', [c, 'a', 'b']) == ('a' if c else 'b')


def test_there_and_back(call):
    n = call('back', [0])
    for i in range(30):
        assert call('there', [n]) == i
        assert call('back', [i]) == n
        assert call('type.of', [n]) == n
        n = call('one.more', [n])


def test_both_sides_add_and_multiply_alike(call):
    pure = [call('back', [i]) for i in range(9)]
    for i, x in enumerate(pure):
        for j, y in enumerate(pure):
            assert call('both.add', [x, y]) == i + j
            assert call('both.mul', [x, y]) == i * j


def test_search_and_while(call):
    pure = [call('back', [i]) for i in range(9)]
    for i, x in enumerate(pure):
        assert call('half', [x]) == (i + 1) // 2
        assert [call('least', [x, y]) for y in pure[:4]] == [min(i, j) for j in range(4)]


@pytest.mark.parametrize('name, proved', [
    ('pure/texts', 14), ('pure/fixpoint', 3), ('pure/choice', 8), ('pure/numbers', 7), ('pure/again', 5), ('pure/type_number', 6), ('pure/induction', 7),
    ('pure/recursion', 6), ('pure/arithmetic', 4), ('pure/search', 7), ('pure/loops', 7), ('machine/laws', 0), ('machine/meaning', 5)])
def test_the_laws(name, proved, tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    r = check_file(str(shutil.copy(f'{PRELUDE}/{name}.chyp', tmp_path)))
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert len({p.name for p in r.proofs}) == proved


def test_pure_knows_no_machine():
    """Nothing in lib/pure/ uses a box of lib/machine/, but `n.0`, which fills a place in a program."""
    gens = lambda f: set(re.findall(r'^gen (\S+)', open(f).read(), re.M))
    machine = gens(f'{PRELUDE}/machine/boxes.chyp') - {'n.0'}
    for f in glob.glob(f'{PRELUDE}/pure/*.chyp'):
        code = re.sub(r'#.*', '', open(f).read())
        assert not machine & set(re.findall(r'[A-Za-z_][\w.]*', code)), f
        assert 'lib.machine' not in code


def test_a_proof_for_a_program_that_only_knows_pure(tmp_path):
    """`specialize` writes a proof that also needs `ite` and the numbers of the machine."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'a.chyp').write_text('import lib.run\nimport lib.pure.choice\ndef f = pure.and ; n.1 * id * n.1 ; ite\n')
    assert main(['specialize', str(tmp_path / 'a.chyp'), 'f', 'quote.pure.yes', '--as', 'out']) in (0, None)
    assert check_file(str(tmp_path / 'out_proof.chyp')).ok
