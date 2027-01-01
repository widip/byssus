"""`compile` compares its diagrams with the chyp source: programs agree, and a diagram that was changed does not."""
import copy
import os
import shutil
from functools import partial

import pytest

from byssus.cli import main
from byssus.runtime import deeply
from byssus.x86 import build, meaning
from byssus.x86.native import Compiler

EXAMPLES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'examples', 'native')


@pytest.fixture
def compiled(tmp_path, monkeypatch):
    got = []
    real = build.translated
    monkeypatch.setattr(build, 'translated', lambda *a, **k: got.append(real(*a, **k)) or got[-1])
    monkeypatch.setattr(build, 'check_picked', lambda *a, **k: 0)          # the kernel's check has its own tests
    monkeypatch.setattr(build, 'assemble', lambda *a, **k: None)

    def compiled(name, text=None):
        path = tmp_path / (name + '.chyp')
        if text is None:
            shutil.copy(os.path.join(EXAMPLES, name + '.chyp'), path)
        else:
            path.write_text(text)
        assert main(['compile', str(path)]) == 0
        return got[-1]
    return compiled


def compared(c, *names):
    return deeply(partial(meaning.compare, c, names))


@pytest.mark.parametrize('name', ['power', 'fib', 'reverse', 'lists', 'entered', 'query'])
def test_every_piece_is_compared(compiled, name):
    r = compared(compiled(name))
    assert r.same and not r.unread and not r.differ


def test_what_is_not_followed_is_named(compiled):
    r = compared(compiled('add'))
    assert r.unread and not r.differ
    assert any('NOT compared, it works on arrays' in l for l in r.lines())


@pytest.mark.parametrize('text', [
    'copy ; fst * snd ; must.equal ; copy ; (id * n.1 ; lt) * id ; must.equal',          # a stop inside a test
    'copy ; (fst ; id * n.0 ; mod) * snd ; div',
    'copy ; fst * (copy ; fst * snd ; sub) ; copy * id ; id * eq ; sub',                  # x is x - y
    'copy ; (fst ; n.8 * id ; div) * snd ; add',                                         # a test picks the program that is called
    'fst ; copy ; cons ; s.x * id ; cons ; copy ; (snd ; quote.g * id ; run) * (fst ; pairp) ; cons',
])
def test_small_programs(compiled, text):
    c = compiled('small', f'import lib.process\ngen quote.g : 0 -> 1\ngen s.x : 0 -> 1\ndef g = pairp\ndef f = {text}\n'
                          + 'def main = two.arguments ; (cons ; f) * id ; print.value\n')
    r = compared(c)
    assert not r.unread and not r.differ


UNUSED = """import lib.process
gen f : 1 -> 1
gen quote.on : 0 -> 1
gen quote.end : 0 -> 1
gen n.m9223372036854775808 : 0 -> 1
gen s.nil : 0 -> 1
def on = copy ; (del ; n.m9223372036854775808 ; id * n.1 ; sub) * (del ; s.nil) ; cons
def end = id
def f = copy ; (fst * quote.on * quote.end ; ite) * id ; run
def main = two.arguments ; (cons ; f) * id ; print.value
"""
WAITING = """import lib.process
gen f0 : 1 -> 1
gen f1 : 1 -> 1
gen f2 : 1 -> 1
gen n.7 : 0 -> 1
gen quote.fourth : 0 -> 1
gen quote.either : 0 -> 1
gen quote.all : 0 -> 1
gen quote.second : 0 -> 1
gen quote.joined : 0 -> 1
gen quote.f0.on : 0 -> 1
gen quote.f0.end : 0 -> 1
gen quote.f1.on : 0 -> 1
gen quote.f1.end : 0 -> 1
gen quote.f2.on : 0 -> 1
gen quote.f2.end : 0 -> 1
def fourth = snd ; snd ; snd ; fst
def all = id
def second = snd
def joined = copy ; (copy ; (snd ; snd ; snd ; fst) * (del ; n.1) ; mul) * (copy ; (snd ; fst) * (copy ; (snd ; fst) * (copy ; ((copy ; (snd ; fst) * (snd ; snd ; snd ; fst) ; eq) * quote.fourth * quote.all ; ite) * id ; run) ; bor) ; cons) ; cons ; f2
def either = copy ; ((snd ; fst) * quote.second * quote.joined ; ite) * id ; run
def f0.on = f2
def f0.end = snd
def f0 = copy ; ((fst ; n.0 * id ; lt) * quote.f0.on * quote.f0.end ; ite) * id ; run
def f1.on = copy ; (fst * quote.either * quote.all ; ite) * id ; run
def f1.end = fst
def f1 = copy ; ((fst ; n.0 * id ; lt) * quote.f1.on * quote.f1.end ; ite) * id ; run
def f2.on = copy ; snd * (copy ; snd * id ; cons) ; cons ; f1
def f2.end = id
def f2 = copy ; ((fst ; n.0 * id ; lt) * quote.f2.on * quote.f2.end ; ite) * id ; run
def main = two.arguments ; (cons ; copy ; (snd ; id * n.7 ; mod) * snd ; cons ; f0) * id ; print.value
"""

NO_PAIR = """import lib.process
gen quote.either : 0 -> 1
gen quote.equal : 0 -> 1
gen quote.f0.end : 0 -> 1
gen quote.f0.on : 0 -> 1
gen quote.f1.end : 0 -> 1
gen quote.f1.on : 0 -> 1
gen quote.longer : 0 -> 1
gen quote.one : 0 -> 1
gen quote.the.same : 0 -> 1
gen quote.second : 0 -> 1
gen s.tree : 0 -> 1
gen f0 : 1 -> 1
gen f1 : 1 -> 1
def second = (snd ; fst)
def longer = (copy ; ((copy ; (fst ; id * n.1 ; sub) * ((copy ; (snd ; fst) * (copy ; ((snd)) * (copy ; (copy ; (snd ; snd ; snd ; fst) * (fst) ; cons) * ((copy ; (copy ; copy * id ; (copy ; (del ; s.tree) * (snd ; snd ; snd ; fst) ; eq) * (fst) * (snd ; snd ; snd ; snd ; snd) ; ite) * (snd ; fst) ; mul)) ; cons) ; cons) ; cons)) ; cons) ; f1) * (((snd ; snd ; snd ; fst) ; pairp)) ; cons)
def one = (del ; n.1)
def either = (copy ; ((snd ; fst) * quote.second * quote.longer ; ite) * id ; run)
def the.same = id
def equal = (((snd) ; f0))
def f0.on = (copy ; (((del ; s.tree) ; pairp) * quote.one * quote.either ; ite) * id ; run)
def f0.end = id
def f0 = copy ; ((fst ; n.0 * id ; lt) * quote.f0.on * quote.f0.end ; ite) * id ; run
def f1.on = (copy ; (((del ; n.1) ; pairp) * quote.the.same * quote.equal ; ite) * id ; run)
def f1.end = (snd)
def f1 = copy ; ((fst ; n.0 * id ; lt) * quote.f1.on * quote.f1.end ; ite) * id ; run
def f = cons ; id ; f0
def main = two.arguments ; f * id ; print.value
"""


@pytest.mark.parametrize('text, on', [
    (UNUSED, 'sub'),           # the sum never fits, so the program doesn't need nil, and its diagram still has it
    (WAITING, 'bor'),          # which of two functions is called waits for a test, and one of them gives no number
    (NO_PAIR, 'mul')],         # a value is a pair, so it isn't a symbol
    ids=['unused', 'waiting', 'no pair'])
def test_right_programs_that_were_refused(compiled, monkeypatch, text, on):
    c = compiled('small', text)
    r = compared(c)
    assert r.same and not r.differ
    real = meaning.Same.box                      # and with a mistake in the diagrams it is still refused
    monkeypatch.setattr(meaning.Same, 'box', lambda self, name, a, outs: real(self, 'add' if name == on else name, a, outs))
    assert compared(c).differ


# --- diagrams with a mistake

def changed(c, name, change):
    """How many pieces of this function could be changed so, and for how many of them it was seen, each changed alone."""
    f = next(f for f in c.functions.values() if f.label == name)
    found = tried = 0
    for key, p in list(f.pieces.items()):
        q = copy.copy(p)
        q.drawn = p.drawn.copy()
        if not change(q):
            continue
        tried += 1
        f.pieces[key] = q
        found += bool(compared(c, name).differ)
        f.pieces[key] = p
    return tried, found


def box(old, new):
    def change(p):
        for e in p.drawn.edges():
            if str(p.drawn.edge_data(e).value) == old:
                p.drawn.edge_data(e).value = new
                return True
        return False
    return change


def other_side(p):
    if len(p.to) == 2 and p.to[0][1] == p.to[1][1]:
        p.to = p.to[::-1]
        return True
    return False


def outputs(p):
    if p.outputs > 1:
        g = p.drawn
        g.set_outputs([g.outputs()[1], g.outputs()[0], *g.outputs()[2:]])
        return True
    return False


@pytest.mark.parametrize('name, function, change, harmless', [
    ('fib', 'fib', box('n.2', 'n.3'), 1),                   # one of them asks for less than 2 to split a sum, which both do
    ('fib', 'fib', box('add', 'sub'), 0),
    ('power', 'power', other_side, 0),
    ('reverse', 'range', outputs, 1),                       # two outputs that are the same
    ('lists', 'once', box('n.0', 'n.1'), 0),
])
def test_a_wrong_diagram_is_found(compiled, name, function, change, harmless):
    tried, found = changed(compiled(name), function, change)
    assert found and found >= tried - harmless


CUTS = """import lib.process
def f = %s
def main = two.arguments ; (cons ; f) * id ; print
"""


@pytest.mark.parametrize('text', [
    'copy ; (snd ; n.64 * id ; wrap) * ((fst ; id * n.62 ; shl) ; n.64 * id ; wrap) ; sub',          # it stops at a sum that is only cut in the source
    'copy ; (copy ; fst * snd ; mul) * snd ; add ; n.64 * id ; wrap',
    'copy ; (copy ; fst * snd ; sub ; n.32 * id ; wrap) * snd ; shr',
])
def test_sums_that_are_cut(compiled, text):
    r = compared(compiled('cuts', CUTS % text))
    assert not r.unread and not r.differ


def test_what_shifts_is_refused_with_inputs(compiled, monkeypatch):
    real = Compiler.simple
    monkeypatch.setattr(Compiler, 'simple', lambda self, name: name != 'f' and real(self, name))          # a function of its own, although it is short
    c = compiled('cuts', CUTS % 'copy ; (fst ; n.64 * id ; wrap ; n.32 * id ; wrap) * (snd ; n.8 * id ; wrap) ; add')
    f = next(f for f in c.functions.values() if f.label == 'f')
    assert [box('n.32', 'n.16')(p) for p in f.pieces.values()] == [True]
    r = compared(c, 'f')
    assert [w.startswith('if the inputs are (') for _, w in r.differ] == [True]


def test_no_program_if_a_diagram_is_wrong(compiled, tmp_path, monkeypatch, capfd):
    real = meaning.Same.box
    monkeypatch.setattr(meaning.Same, 'box', lambda self, name, a, outs: real(self, 'sub' if name == 'add' else name, a, outs))
    shutil.copy(os.path.join(EXAMPLES, 'fib.chyp'), tmp_path)
    assert main(['compile', str(tmp_path / 'fib.chyp')]) == 1
    assert 'do not do what its chyp source says' in ''.join(capfd.readouterr())
    assert not (tmp_path / 'build' / 'fib.s').exists()
