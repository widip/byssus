"""What nobody reads is left out: unread.py, needed.py, and `specialize --runs`."""
import pytest

from byssus.files import add_prelude
from byssus.export import exported
from byssus.needed import worked_out
from byssus.runtime import deeply
from byssus.specialize import export, specialize, with_supercompiler
from byssus.loader import load
from byssus.unread import without_unread

HEAD = 'import lib.run\ngen n.0 : 0 -> 1\ngen n.1 : 0 -> 1\ngen n.2 : 0 -> 1\n'
# a state (count . (sum . (never read . only passed on))), and a program that counts down on it
LOOP = HEAD + '''gen go : 1 -> 1
gen quote.go.end : 0 -> 1
gen quote.go.more : 0 -> 1
let un = copy ; fst * snd
def go.end = snd ; fst
def go.more = un ; copy * un ; id * add * id ; (id * n.1 ; sub) * cons ; cons ; go
def go = copy ; (fst * quote.go.more * quote.go.end ; ite) * id ; run
def main = copy ; id * n.0 * (copy ; cons) ; id * cons ; cons ; go
def known = id * main ; add
'''


@pytest.fixture
def rt(tmp_path):
    add_prelude(str(tmp_path), 'run')
    path = tmp_path / 'loop.chyp'
    path.write_text(LOOP)
    prog = load(str(path))
    assert not prog.errors
    return with_supercompiler(prog)


def test_a_loop_keeps_only_what_it_reads(rt):
    """The state has four parts. Two of them are read."""
    def go():
        value = specialize(rt, 'known', [5], runs=True)
        small = without_unread(value)
        for x in (0, 1, 7):
            assert rt.run_code(value, x) == rt.run_code(small, x) == x * (x + 1) // 2 + 5
        return [exported(value, 'k', ('call', 'known', ('D', 0)), drop) for drop in (False, True)]
    before, after = deeply(go)
    assert max(f.inputs for f in after.functions) < max(f.inputs for f in before.functions)
    assert after.boxes() < before.boxes()


def test_without_the_option_nothing_is_dropped(rt):
    """The proof goes step by step along the program that smix made."""
    plain = deeply(lambda: export(rt, 'known', [5], 'k'))
    assert all(f.origin for f in plain.functions)


D0, ZERO = ('D', 0), ('S', 0)


def test_a_call_that_may_not_end_stays():
    """(rec . (functions . entry)): the entry calls function 0 and doesn't use the answer."""
    call = (1, ('call', (('f', 0), D0)))
    prog = ('rec', (((('f', 0), (D0, (0, D0))), 0), (D0, ((call, 0), ZERO))))
    assert without_unread(prog)[1][1][1][0] != 0
    assert without_unread(prog, {0: 1})[1] == (0, (D0, (0, ZERO)))


def test_a_result_that_is_read_in_part():
    pair = (2, ('op', ('add', ('P', (D0, D0)))))
    f = (('f', 0), (D0, ((pair, 0), ('P', (D0, ('D', 2))))))
    entry = (('D', 3), (((5, ('op', ('fst', ('D', 4)))), ((4, ('call', (('f', 0), ('D', 3)))), 0)), ('D', 5)))
    small = without_unread(('rec', ((f, 0), entry)))
    assert small[1][0][0][1][1] == (0, ('P', (D0, ZERO)))


def test_what_a_block_needs_from_outside():
    yes = (((3, ('op', ('add', ('P', (('D', 1), ('D', 2)))))), 0), ('D', 3))
    choice = (4, ('if', (D0, (yes, ((0, ('D', 5)), 0)))))
    dead = (6, ('op', ('fst', ('D', 7))))
    steps, outside = worked_out(((choice, (dead, 0)), ('D', 4)))
    assert [k for k, _, _ in steps] == [4] and outside == [0, 1, 2, 5]
