"""Pairs in memory: a native program gives them back when nothing uses them, and not before."""
import os
import random
import re

import pytest

from byssus.x86 import build, program as native_module
from byssus.cli import main
from test_native import EXAMPLES, HIGH, TOO_BIG, folder, native, needs_tools, random_list_program, reference  # noqa: F401

ROUNDS = 3000


def strict(folder):  # noqa: F811
    """Spoil the kinds in a pair that is given back, so that looking at it later gives something wrong, and end the
    process if a pair is counted that was given back already."""
    path = folder / 'lib' / 'heap.chyp'
    text = path.read_text()

    def change(old, new):
        nonlocal text
        assert text.count(old) == 1, old
        text = text.replace(old, new)

    def more(n):                                 # address, memory -> memory, where the 4 bytes there are n more
        return f'(copy * copy ; id * heap.short * id ; id * (n.64 * id * n.{n} ; id * add ; wrap) * id ; heap.store.short)'

    def both(n):
        return f'(copy * id ; id * {more(n)} ; (n.64 * id * n.16 ; id * add ; wrap) * id ; {more(n)})'
    change('def heap.drop.free = snd ; unpair ; ', f"""gen n.1000 : 0 -> 1
gen n.m1000 : 0 -> 1
def heap.drop.free = snd ; unpair ; copy * id ; id * {both('1000')} ; copy * id ; id * ((id * n.4 ; add) * n.m1 * id ; heap.store.short) ; """)
    change('def heap.again = ', f'def heap.again = heap.unpack ; copy * id * id * id * id * id ; sw[0, 2, 3, 4, 5, 1, 6] ; id * id * id * id * id * {both("m1000")} ; heap.pack ; ')
    for name in ('keep', 'drop'):                # with a count below 0 the address becomes 0, and there is nothing
        change(f'def heap.{name}.pair = ', f'def heap.{name}.pair = unpair ; copy * copy ; sw[0, 2, 1, 3] ; (heap.count ; id * n.0 ; lt) * n.0 * id * id ; ite * id ; cons ; ')
    path.write_text(text)


@needs_tools
@pytest.mark.parametrize('seed', range(4))
def test_random_programs_with_little_memory(folder, monkeypatch, seed):  # noqa: F811
    """Values of any form are made ROUNDS times, in memory for a few rounds: nothing may be left over."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    rng = random.Random(seed)
    strict(folder)
    monkeypatch.setattr(native_module, 'HEAP', 32 * 1000)
    for _ in range(6):
        text = random_list_program(rng, programs=seed % 2).replace('NAT_', '')
        text = text.replace('def main = two.arguments ; f * id ; print.value', """
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
gen rounds : 1 -> 1
gen n.count : 0 -> 1
# (rounds . (input . the last value))
def rounds.end = snd ; snd
def rounds.more = copy ; (fst ; id * n.1 ; sub) * (snd ; fst ; copy ; id * (unpair ; f) ; cons) ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
def main = two.arguments ; (cons ; n.count * (id * n.0 ; cons) ; cons ; rounds) * id ; print.value""")
        many, one = folder / 'many.chyp', folder / 'one.chyp'
        many.write_text(text.replace('n.count', f'n.{ROUNDS}'))
        one.write_text(text.replace('n.count', 'n.1').replace('gen n.1 : 0 -> 1\n', '', 1))
        assert main(['compile', str(many)]) == 0
        for _ in range(4):
            args = str(rng.randrange(-9, 10)), str(rng.randrange(-20, 30))
            want = reference(one, *args)
            got = native(many, *args)
            assert got == want or got == TOO_BIG and any(abs(int(n)) > HIGH for n in re.findall(rb'\d+', want[1])), (text, args)


@needs_tools
def test_a_part_that_is_used_after_a_new_pair(folder, monkeypatch):  # noqa: F811
    """What was found in a pair is still needed when that pair is not, and new pairs are made in between."""
    strict(folder)
    monkeypatch.setattr(native_module, 'HEAP', 32 * 100)
    path = folder / 'part.chyp'
    path.write_text("""
import lib.run
import lib.process
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
gen quote.some : 0 -> 1
gen quote.other : 0 -> 1
gen rounds : 1 -> 1
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.2 : 0 -> 1
gen n.5 : 0 -> 1
gen deep : 1 -> 1
gen quote.deep.more : 0 -> 1
gen quote.deep.end : 0 -> 1
# x -> (its first part . (the first part of that . 5)), and the same with one of two pairs
def some  = fst ; copy ; id * (fst ; id * n.5 ; cons) ; cons
def other = copy ; copy * id ; (fst ; pairp) * snd * fst ; ite ; copy ; id * (fst ; id * n.5 ; cons) ; cons
def rounds.end = snd
# (n . v) -> ((v . k) . k-1) ...
def deep.end = snd
def deep.more = copy ; (fst ; id * n.1 ; sub) * (copy ; snd * fst ; cons) ; cons ; deep
def deep = copy ; (fst * quote.deep.more * quote.deep.end ; ite) * id ; run
def use = copy ; ((fst ; fst ; pairp) * quote.some * quote.other ; ite) * id ; run
def rounds.more = copy ; (fst ; id * n.1 ; sub) * (fst ; copy ; (id * n.2 ; mod ; id * n.2 ; add) * id ; cons ; deep ; use) ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
def main = two.arguments ; (cons ; rounds) * id ; print.value
""")
    assert main(['compile', str(path)]) == 0
    for args in (('5', '2'), ('4', '2'), ('0', '7')):
        assert native(path, *args) == reference(path, *args)
    assert native(path, '3000', '0')[1] == native(path, '2', '0')[1]


@needs_tools
@pytest.mark.parametrize('use', [
    'copy ; (id * n.5 ; cons) * snd ; cons',                       # the pair is handed on, and then a part of it
    'copy ; snd * (id * n.5 ; cons) ; cons',
    '(fst ; fst) * n.5 ; cons',                                    # a part of a pair that belongs to another one
    'copy ; (fst ; fst) * (fst ; snd) ; cons',
    'copy ; ((fst ; fst) * n.5 ; cons) * id ; cons',
    'copy ; (fst ; copy ; fst * snd ; cons) * (snd ; n.5 * id ; cons) ; cons',
    'copy ; snd * fst ; cons', 'fst ; id * n.5 ; cons', 'snd ; id * n.5 ; cons'])      # both parts, or one
@pytest.mark.parametrize('shared', [False, True, 'in the file'])
def test_parts_and_the_pair_itself(folder, monkeypatch, use, shared):  # noqa: F811
    """Parts may only move out of a pair that ends there."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    strict(folder)
    monkeypatch.setattr(native_module, 'HEAP', 32 * 100)
    path = folder / 'parts.chyp'
    path.write_text("""
import lib.run
import lib.process
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
gen quote.keep : 0 -> 1
gen quote.use : 0 -> 1
gen quote.inner : 0 -> 1
gen quote.other : 0 -> 1
gen rounds : 1 -> 1
gen make : 1 -> 1
gen quote.make.more : 0 -> 1
gen quote.make.end : 0 -> 1
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.3 : 0 -> 1
gen n.5 : 0 -> 1
# (n . v) -> n times over, ((v . 5) . (v . 1)). The compiler does not know the form of that, so it is all in memory
def make.end = snd
def make.more = copy ; (fst ; id * n.1 ; sub) * (snd ; copy ; (id * n.5 ; cons) * (id * n.1 ; cons) ; cons) ; cons ; make
def make = copy ; (fst * quote.make.more * quote.make.end ; ite) * id ; run
def use = USE
def other = del ; n.0
# two tests, so that the compiler knows that this is a pair, and its first part too
def inner = copy ; ((fst ; pairp) * quote.use * quote.other ; ite) * id ; run
def try = copy ; (pairp * quote.inner * quote.other ; ite) * id ; run
# (v . 5) -> (what try gives . (v . 5)): here v is still used by that pair
def keep = copy ; (fst ; try) * id ; cons
def rounds.end = snd
def rounds.more = copy ; (fst ; id * n.1 ; sub) * (fst ; n.3 * id ; cons ; make ; TRY) ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
def main = two.arguments ; (cons ; rounds) * id ; print.value
""".replace('USE', use).replace('TRY', {True: 'id * n.5 ; cons ; keep', False: 'try', 'in the file': 'del ; n.0 * (quote.keep ; snd ; body ; snd) ; cons ; make ; try'}[shared]))
    assert main(['compile', str(path)]) == 0
    assert native(path, '2', '0') == reference(path, '2', '0')
    assert native(path, '3000', '0') == native(path, '2', '0')


@needs_tools
def test_lists(folder, monkeypatch):  # noqa: F811
    """A list needs memory for itself only, however often it is made."""
    path = folder / 'lists.chyp'
    monkeypatch.setattr(native_module, 'HEAP', 32 * 2100)
    assert main(['compile', str(path)]) == 0
    assert native(path, '7', '5') == reference(path, '7', '5')
    assert native(path, '1000', '20000') == (0, b'10010000000\n', b'')
    assert b'no memory left' in native(path, '3000', '1')[2]


@needs_tools
def test_programs_made_again_and_again(folder, monkeypatch):  # noqa: F811
    """The supercompiler as native code, 300 times, and the interpreter on what it makes."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    strict(folder)
    monkeypatch.setattr(native_module, 'HEAP', 32 * 5000)
    text = open(os.path.join(EXAMPLES, 'special.chyp')).read().split('# n -> a program')[0]
    path = folder / 'again.chyp'
    path.write_text(text + """
gen rounds : 1 -> 1
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
gen n.3 : 0 -> 1
# (rounds . (n . last)): each round makes the program for n, and runs it on 3
def rounds.end = snd ; snd
def rounds.more = copy ; (fst ; id * n.1 ; sub) * (snd ; fst ; copy ; id * (quote.power * id ; smix.plain ; id * n.3 ; run) ; cons) ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
def main = two.arguments ; (id * (id * n.0 ; cons) ; cons ; rounds) * id ; print
""")
    assert main(['compile', str(path)]) == 0
    for n in (0, 1, 13, 38):
        assert native(path, '300', str(n)) == (0, b'%d\n' % 3**n, b'')
