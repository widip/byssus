"""The general laws about numbers (machine/sizes.chyp, machine/cuts.chyp, category/numbers/whole.chyp) and places in memory (x86/memory/places.chyp),
which the proofs of the library rest on. Where a size is a wire, z3 gets the law with each size that registers and memory have."""
import itertools
import os
import random
import re

import pytest

pytest.importorskip('z3')
from byssus.diagram import term  # noqa: E402
from byssus.loader import load  # noqa: E402
from test_memory_laws import memory, number, place  # noqa: E402
from z3_laws import PRELUDE, File, Unsup, prove  # noqa: E402

CUTS, PLACES, SIZES = (load(os.path.join(PRELUDE, f)).state for f in ('machine/cuts.chyp', 'x86/memory/places.chyp', 'machine/sizes.chyp'))
SIZED = {n: 0 for n in ('cut_sub', 'cut_and', 'cut_or', 'cut_xor', 'cut_xor_cut', 'cut_sub_r')}


# what machine/sizes.chyp calls the inputs of its laws, and the sizes that z3 gets: a register, a shift, what is left after one, and a divisor
INPUTS = {m[1]: m[2].split('.')[0].split(', ') for m in re.finditer(r'^rule (\S+) :.*?# (.+)$', open(os.path.join(PRELUDE, 'machine/sizes.chyp')).read(), re.M)}         # those on trust
TRIED = {'n': (8, 16, 32, 64), 'm': (8, 16, 32, 64), 'k': (0, 1, 7, 31, 32, 63), 'j': (1, 8, 32), 'b': (4, 256, 2**32), 'a': (1, 4, 2**16)}


def owned(st, path):
    """The laws of a file, also those that it proves"""
    return [n for n in st.rules if not n.startswith('-') and not n.endswith('_def') and st.where.get(n, ('',))[0].endswith(path)]


def with_sizes(st, name, sizes):
    """The two sides with numbers in place of some inputs"""
    r = st.rules[name]
    row = ' * '.join(f'n.{sizes[i]}' if i in sizes else 'id' for i in range(len(r.lhs.inputs())))
    return f"rule {'_'.join(['at', name, *map(str, sizes.values())])} : {row} ; {term(r.lhs)} = {row} ; {term(r.rhs)}\n"


def with_size(st, name, at, size):
    return with_sizes(st, name, {at: size})


def file(tmp_path, imports, rules, numbers):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'sized.chyp').write_text(f'import lib.{imports}\n' + ''.join(f'gen n.{n} : 0 -> 1\n' for n in numbers) + ''.join(rules))
    f = File(str(tmp_path / 'sized.chyp'))
    assert not f.prog.errors and len(f.rules) == len(rules)
    return f


def test_every_law_is_here():
    """A new law with a size needs a line above"""
    here = owned(CUTS, 'machine/cuts.chyp')
    f = File(os.path.join(PRELUDE, 'machine', 'cuts.chyp'))
    assert set(SIZED) < set(here)
    for n in sorted(set(here) - set(SIZED)):
        try:
            assert prove(f, n, 100, timeout=20_000)[0] == 'proved', n
        except Unsup:                      # a size is a wire: it has to be proved here from the laws of machine/sizes.chyp
            assert n not in CUTS.stated, n


def test_cuts(tmp_path):
    f = file(tmp_path, 'machine.cuts', [with_size(CUTS, n, at, k) for n, at in SIZED.items() for k in (8, 16, 32, 64)], (8, 16, 32, 64))
    for n in f.rules:
        assert prove(f, n, 100, timeout=20_000)[0] == 'proved', n


@pytest.mark.parametrize('part', range(4))
def test_sizes(tmp_path, part):
    """Every law of machine/sizes.chyp, with numbers of 100 bits"""
    text = open(os.path.join(PRELUDE, 'machine/sizes.chyp')).read()
    assert set(INPUTS) == {n for n in re.findall(r'(?m)^rule (\S+) :', text) if not re.match('(run|copy)_chosen|pow_0', n)}        # not the laws of a box as a program: they have no size
    rules, numbers = [], set()
    for name in sorted(INPUTS)[part::4]:
        inputs = INPUTS[name]
        assert len(inputs) == len(SIZES.rules[name].lhs.inputs()), name
        at = [i for i, x in enumerate(inputs) if x in TRIED and not (x in 'ab' and 'c' in inputs)]    # in a choice, a and b are what it chooses from
        for sizes in itertools.product(*(TRIED[inputs[i]] for i in at)):
            rules.append(with_sizes(SIZES, name, dict(zip(at, sizes))))
            numbers.update(sizes)
    f = file(tmp_path, 'machine.sizes', rules, sorted(numbers))
    for n in f.rules:
        assert prove(f, n, 100, timeout=20_000)[0] == 'proved', n


@pytest.mark.parametrize('name', sorted(INPUTS))
def test_sizes_of_any_kind(name):
    """Also sizes that no register has, sizes under 0, and sizes above 65,536, where `wrap` gives 0"""
    rng = random.Random(name)
    f = File(os.path.join(PRELUDE, 'machine', 'sizes.chyp'))
    small = [-1, 0, 1, 2, 3, 8, 31, 32, 63, 64, 65]
    for _ in range(1500):
        args = [rng.choice([*small, 32768, 65536, 65537]) if x in 'nm' else rng.choice(small) if x in 'kj' else number(rng) if rng.random() < .8 else rng.choice(small) for x in INPUTS[name]]
        left, right = f.both(name, args)
        assert left == right, args


def test_whole_numbers():
    """The laws of sums, products and order, which hold for every whole number, with inputs of 20 bits"""
    f = File(os.path.join(PRELUDE, 'category', 'numbers', 'whole.chyp'))
    assert len(f.rules) > 10
    for n in f.rules:
        if n == 'mul_over_add':            # z3 is slow at sums of products, but both sides are of degree 1 in each input, so two numbers for each would do
            assert all(len({str(x) for x in f.both(n, args)}) == 1 for args in itertools.product(range(-3, 4), repeat=3))
        else:
            assert prove(f, n, 20, timeout=20_000)[0] == 'proved', n


def test_places(tmp_path):
    f = file(tmp_path, 'x86.memory.places', [with_size(PLACES, n, 1, k) for n in ('place_read', 'place_written', 'place_back') for k in (1, 2, 4, 8)], (1, 2, 4, 8))
    for n in f.rules:
        assert prove(f, n, 64, timeout=20_000)[0] == 'proved', n


@pytest.mark.parametrize('name', ['place_read', 'place_last', 'place_same', 'place_written', 'place_back'])
def test_places_of_any_size(name):
    """Also 0, 3, 9 and -1 bytes, on many memories"""
    rng = random.Random(name)
    where = {'place_last': lambda: [place(rng), number(rng), number(rng), memory(rng)], 'place_same': lambda: [place(rng), memory(rng)],
             'place_back': lambda: [*place(rng), memory(rng)]}.get(name, lambda: [*place(rng), number(rng), memory(rng)])
    f = File(os.path.join(PRELUDE, 'x86', 'memory', 'places.chyp'))
    for _ in range(4000):
        args = where()
        left, right = f.both(name, args)
        assert left == right, args
