"""`compile` reads its assembly back: programs agree, and assembly that was changed by hand does not."""
import os
import shutil
from functools import partial

import pytest

from byssus.cli import main
from byssus.runtime import deeply
from byssus.specialize import PRELUDE
from byssus.x86 import build
from byssus.x86.readback import Differs, Terms, read_back
from test_must_equal import without_rules

EXAMPLES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'examples', 'native')


@pytest.fixture
def compiled(tmp_path, monkeypatch):
    got = []
    real = build.translated
    monkeypatch.setattr(build, 'translated', lambda *a, **k: got.append(real(*a, **k)) or got[-1])
    monkeypatch.setattr(build, 'check_picked', lambda *a, **k: 0)          # the kernel's check has its own tests
    monkeypatch.setattr(build, 'assemble', lambda *a, **k: None)

    def compiled(name):
        shutil.copy(os.path.join(EXAMPLES, name + '.chyp'), tmp_path)
        assert main(['compile', str(tmp_path / (name + '.chyp'))]) == 0
        return got[-1]
    return compiled


def read(c, text):
    return deeply(partial(read_back, c, text))


@pytest.mark.parametrize('name', ['power', 'fib', 'reverse', 'lists', 'entered', 'query'])
def test_every_function_is_read(compiled, name):
    r = read(c := compiled(name), c.text_out)
    assert not r.unread and len(r.read) == len(c.functions)


@pytest.mark.parametrize('name, right, wrong', [
    ('power', '\timulq\t', '\taddq\t'),
    ('power', '\tjo\t', '\tje\t'),
    ('fib', '\tpopq\t%rbx\n', '\tpopq\t%rbp\n'),
    ('lists', '\tcall\theap.keep\n', ''),
    ('reverse', '\tcall\theap.drop.pair\n', ''),
    ('reverse', '\tcall\theap.pair\n', '\tcall\theap.nil\n'),
])
def test_changed_assembly_is_refused(compiled, name, right, wrong):
    c = compiled(name)
    assert right in c.text_out
    with pytest.raises(Differs):
        read(c, c.text_out.replace(right, wrong, 1))


def test_no_program_if_the_assembly_is_wrong(compiled, tmp_path, monkeypatch, capfd):
    def broken(*a, **k):
        c = real(*a, **k)
        c.text_out = c.text_out.replace('\timulq\t', '\taddq\t', 1)
        return c
    real = build.translated
    monkeypatch.setattr(build, 'translated', broken)
    with pytest.raises(AssertionError):
        compiled('power')
    assert 'does not do what its diagrams say' in ''.join(capfd.readouterr())
    assert not (tmp_path / 'build' / 'power.s').exists()


TREE = '''import lib.run
import lib.process
gen grow : 1 -> 1
gen quote.grow.more : 0 -> 1
gen quote.grow.end : 0 -> 1
def grow.more = copy ; (id * n.1 ; sub ; grow) * (id * n.1 ; sub ; grow) ; cons
def grow.end = id
def grow = copy ; (n.0 * id ; lt) * id ; (id * quote.grow.more * quote.grow.end ; ite) * id ; run
def main = one.argument ; (grow ; fst ; fst) * id ; print
'''


def test_a_function_that_cannot_be_followed_is_named_and_not_refused(compiled, tmp_path, monkeypatch, capfd):
    """The processors share the calls, and what the answers are is only known when they are there. The function that takes them looks at the stack first."""
    (tmp_path / 'tree.chyp').write_text(TREE)
    got = []
    real = build.translated
    monkeypatch.setattr(build, 'translated', lambda *a, **k: got.append(real(*a, **k)) or got[-1])
    assert main(['compile', str(tmp_path / 'tree.chyp')]) == 0
    r = read(got[-1], got[-1].text_out)
    assert [n for n, _ in r.unread] == ['tree_parts_grow.top']
    # without its look at the stack it is refused, read or not
    text = got[-1].text_out
    start = text.index('\ntree_parts_grow.top:\n')
    look = '\tcmpq\t$stack.floor, %rsp\n\tjb\t.Ltree_parts_grow.top.too.deep\n'
    at = text.index(look, start)
    with pytest.raises(Differs):
        read(got[-1], text[:at] + text[at + len(look):])


def test_a_sum_that_has_to_be_equal_to_a_part_of_it(compiled, tmp_path, capfd):
    """After the checks many names stand for one number. Without the rules for repeated checks, the reader once refused this program, which is right."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    without_rules(tmp_path)
    (tmp_path / 'equal.chyp').write_text("""import lib.process
def f = copy ; fst * snd ; id * copy ; sw[2, 0, 1] ; lt * id ; copy * id ; sw[0, 1, 2] ; add * id ; copy * id ; sw[1, 0, 2] ; must.equal * id ; copy * id ; sw[1, 0, 2] ; must.equal * id ; copy * id ; sw[0, 2, 1] ; must.equal * id ; id * copy ; sw[2, 0, 1] ; must.equal * id ; id * copy ; sw[0, 2, 1] ; mul * id ; sw[0, 1] ; cons
def main = two.arguments ; (cons ; f) * id ; print.value
""")
    assert main(['compile', str(tmp_path / 'equal.chyp')]) == 0
    assert 'NOT read' not in capfd.readouterr().out


def test_the_side_of_a_test_that_can_never_run(compiled, tmp_path, capfd):
    """`f.lone` goes on in `f` with a number, so there `1 = 0` is asked. The reader once followed the side where it holds, and refused this program, which is right."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'lone.chyp').write_text("""import lib.process
gen quote.f.pair : 0 -> 1
gen quote.f.number : 0 -> 1
gen quote.f.end : 0 -> 1
gen quote.f.lone : 0 -> 1
gen quote.grow.more : 0 -> 1
gen quote.grow.end : 0 -> 1
def grow = copy ; (n.0 * id ; lt) * id ; (id * quote.grow.more * quote.grow.end ; ite) * id ; run
def grow.end = id
def grow.more = copy ; (id * n.1 ; sub ; grow) * (id * n.2 ; sub ; grow) ; cons
def f = copy ; ((fst ; pairp) * quote.f.pair * quote.f.number ; ite) * id ; run
def f.pair = unpair ; unpair * id ; id * cons ; cons ; f
def f.number = copy ; ((snd ; pairp) * quote.f.lone * quote.f.end ; ite) * id ; run
def f.end = fst
def f.lone = snd ; unpair ; pairp * id ; cons ; f
def main = one.argument ; (grow ; copy ; cons ; f) * id ; print.value
""")
    assert main(['compile', str(tmp_path / 'lone.chyp')]) == 0
    out = capfd.readouterr().out
    assert 'do what their diagrams say' in out and not [n for l in out.splitlines() if 'NOT read' in l for n in l.split(': ')[-1].split(', ') if n == 'f']


def test_the_factors_of_a_whole_product_may_change_places():
    """`mulq` gives both halves of a product. Loading one factor or the other into rax first gives the same. What was in rdx before is no factor."""
    t = Terms()
    a, b, before = t.unknown(), t.unknown(), t.unknown()
    assert t.box('x86.mulq.1', [a, b, before], 3) == t.box('x86.mulq.1', [b, a, before], 3)
    assert t.box('x86.mulq.1', [a, b, before], 3) != t.box('x86.mulq.1', [a, before, b], 3)
    assert t.box('x86.subq', [a, b], 2) != t.box('x86.subq', [b, a], 2)
