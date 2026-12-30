"""`compile` reads its assembly back: programs agree, and assembly that was changed by hand does not."""
import os
import shutil
from functools import partial

import pytest

from byssus.cli import main
from byssus.runtime import deeply
from byssus.x86 import build
from byssus.specialize import PRELUDE
from byssus.x86.readback import Differs, NotRead, Reader, read_back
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


def test_a_function_that_does_not_look_at_the_stack_is_refused(compiled, tmp_path, monkeypatch):
    """`grow` calls itself, so it has to stop before the stack is full."""
    (tmp_path / 'tree.chyp').write_text(TREE)
    got = []
    real = build.translated
    monkeypatch.setattr(build, 'translated', lambda *a, **k: got.append(real(*a, **k)) or got[-1])
    assert main(['compile', str(tmp_path / 'tree.chyp')]) == 0
    text = got[-1].text_out
    assert not read(got[-1], text).unread
    look = '\tcmpq\t$stack.floor, %rsp\n\tjb\t.Lgrow.too.deep\n'
    assert look in text
    with pytest.raises(Differs):
        read(got[-1], text.replace(look, ''))


def test_what_cannot_be_read_is_named_and_not_refused(compiled, monkeypatch):
    c = compiled('power')
    one = min(f.name for f in c.functions.values())

    def run(self):
        if self.f.name == one:
            raise NotRead('it is not known')
        return real(self)
    real = Reader.run
    monkeypatch.setattr(Reader, 'run', run)
    lines = read(c, c.text_out).lines()
    assert f'{len(c.functions) - 1} of {len(c.functions)}' in lines[0] and f'  NOT read back, it is not known: {one}' in lines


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
