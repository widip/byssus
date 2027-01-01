"""The order of bytes: machine/bytes.chyp (any order) and x86/memory/order.chyp (little-endian), against Python's own numbers."""
import os
import random

import pytest

from byssus.check import Translator, check_file, outcome
from byssus.loader import load
from byssus.runtime import MORE, Runtime
from byssus.specialize import PRELUDE

HAVE = {'category/numbers/parts': 0, 'machine/bytes': 1, 'machine/derived/bytes': 16, 'x86/memory/order': 4, 'x86/memory/derived/order': 3}     # laws that are assumed
BYTES, ORDER = 'machine/bytes', 'x86/memory/order'
SIZES = [2, 4, 8]


def path(name):
    return f'{PRELUDE}/{name}.chyp'


@pytest.mark.parametrize('name', HAVE)
def test_the_proofs(name):
    r = check_file(path(name))
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    with open(path(name)) as f:
        assert sum(line.startswith('rule ') for line in f) == HAVE[name]


@pytest.fixture(scope='module')
def call():
    return Runtime(load(path(ORDER))).call


def memory(rng):
    m = 0
    for _ in range(rng.randrange(5)):
        m = MORE['poke'](((rng.randrange(-12, 12), rng.choice([1, 2, 4, 8])), rng.randrange(-2 ** 63, 2 ** 63)), m)
    return m


@pytest.mark.parametrize('size', SIZES)
@pytest.mark.parametrize('order,name', [(0, 'little'), (1, 'big')])
def test_words_are_the_numbers_of_python(call, size, order, name):
    rng = random.Random(size)
    for _ in range(300):
        m, a, v = memory(rng), rng.randrange(-12, 12), rng.randrange(-2 ** 70, 2 ** 70)
        there = bytes(call('byte.get', [a + i, m]) for i in range(size))
        assert call(f'word.get{size}', [order, a, m]) == int.from_bytes(there, name)
        after = call(f'word.put{size}', [order, a, v, m])
        assert bytes(call('byte.get', [a + i, after]) for i in range(size)) == (v % 256 ** size).to_bytes(size, name)
        assert call(f'word.swap{size}', [v]) == int.from_bytes((v % 256 ** size).to_bytes(size, 'little'), 'big')


def tried(prog, name, inputs, times=1500):
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rule = prog.state.rules[name]
    left, right = tr.translate('?', rule.lhs), tr.translate('?', rule.rhs)
    for _ in range(times):
        args = inputs()
        x = args[-1]
        for a in reversed(args[:-1]):
            x = a, x
        if outcome(rt, left, x) != outcome(rt, right, x):
            return args


def anything(rng):
    return rng.choice([0, 1, 2, 3, 4, 5, -1, rng.randrange(-12, 12), rng.randrange(-2 ** 70, 2 ** 70), (1, 2), memory(rng),
                       (((rng.randrange(-3, 6), rng.choice([1, 2, 4, 9])), rng.randrange(2 ** 70)), memory(rng))])


@pytest.mark.parametrize('file,name', [(BYTES, 'byte.map'), (ORDER, 'x86.peek_halves'), (ORDER, 'x86.poke_halves'), (ORDER, 'x86.swapped4'), (ORDER, 'x86.swapped8')])
def test_the_assumed_laws_hold_for_any_input(file, name):
    prog, rng = load(path(file)), random.Random(4)
    wires = len(prog.state.rules[name].lhs.inputs())
    assert tried(prog, name, lambda: [anything(rng) for _ in range(wires)]) is None


def test_the_other_order_is_found_out(tmp_path):
    """With big-endian in the one place that chooses, the laws about loads and stores are false."""
    (tmp_path / 'lib').symlink_to(PRELUDE)
    with open(path(ORDER)) as f:
        text = f.read()
    assert text.count('def x86.order = n.0') == 1
    (tmp_path / 'big.chyp').write_text(text.replace('def x86.order = n.0', 'def x86.order = n.1').replace('copy_n0', 'copy_n1').replace('del_n0', 'del_n1'))
    prog, rng = load(str(tmp_path / 'big.chyp')), random.Random(5)
    for name in ('x86.peek_halves', 'x86.poke_halves'):
        wires = len(prog.state.rules[name].lhs.inputs())
        assert tried(prog, name, lambda: [rng.randrange(-3, 6), rng.choice([1, 2, 4]), *[rng.randrange(2 ** 63)] * (wires - 3), memory(rng)]) is not None


def test_packed_text_is_a_word_in_the_order_of_x86(call):
    """python/exporter.py packs up to 8 letters into a number."""
    from byssus.python.exporter import spelled
    text = 'byte'
    letters = 0
    for c in reversed(text):
        letters = ord(c), letters
    m = 0
    for i, c in enumerate(text):
        m = MORE['poke'](((i, 1), ord(c)), m)
    assert spelled(letters) == call('word.get4', [call('x86.order', []), 0, m])


@pytest.mark.parametrize('file,only', [(BYTES, 'byte.map'), (ORDER, 'x86.swapped'), ('x86/memory/derived/order', 'x86.')])
def test_for_all_numbers_of_64_bits(file, only):
    """z3 has a model of memory of its own. The two laws about halves have the size on a wire, so it proves what follows from them for 2, 4 and 8 bytes."""
    pytest.importorskip('z3')
    from z3_laws import File, prove
    f = File(os.path.join(PRELUDE, file + '.chyp'))
    names = [n for n in f.rules if n.startswith(only)]
    assert names
    assert {n: prove(f, n, 64, timeout=20_000)[0] for n in names} == dict.fromkeys(names, 'proved')
