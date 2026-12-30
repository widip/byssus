"""The general laws about cut numbers (machine/cuts.chyp) and places in memory (x86/memory/places.chyp), which many proofs of the library rest on.
Where a size is a wire, z3 gets the law with each size that registers and memory have."""
import os
import random

import pytest

pytest.importorskip('z3')
from byssus.diagram import term  # noqa: E402
from byssus.loader import load  # noqa: E402
from test_memory_laws import memory, number, place  # noqa: E402
from z3_laws import PRELUDE, File, prove  # noqa: E402

CUTS, PLACES = (load(os.path.join(PRELUDE, f)).state for f in ('machine/cuts.chyp', 'x86/memory/places.chyp'))
SIZED = {n: 0 for n in ('cut_add', 'cut_sub', 'cut_mul', 'cut_and', 'cut_or', 'cut_xor', 'cut_xor_cut', 'cut_sub_r', 'cut_number', 'wrap_number')}


def with_size(st, name, at, size):
    """The two sides with a number in place of input `at`"""
    r = st.rules[name]
    row = ' * '.join(f'n.{size}' if i == at else 'id' for i in range(len(r.lhs.inputs())))
    return f'rule {name}_{size} : {row} ; {term(r.lhs)} = {row} ; {term(r.rhs)}\n'


def file(tmp_path, imports, rules, numbers):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'sized.chyp').write_text(f'import lib.{imports}\n' + ''.join(f'gen n.{n} : 0 -> 1\n' for n in numbers) + ''.join(rules))
    f = File(str(tmp_path / 'sized.chyp'))
    assert not f.prog.errors and len(f.rules) == len(rules)
    return f


def test_every_law_is_here():
    """A new law with a size needs a line above"""
    here = [n for n in CUTS.stated if CUTS.where[n][0].endswith('machine/cuts.chyp')]
    f = File(os.path.join(PRELUDE, 'machine', 'cuts.chyp'))
    assert set(SIZED) < set(here)
    for n in set(here) - set(SIZED):
        assert prove(f, n, 100, timeout=20_000)[0] == 'proved', n


def test_cuts(tmp_path):
    f = file(tmp_path, 'machine.cuts', [with_size(CUTS, n, at, k) for n, at in SIZED.items() for k in (8, 16, 32, 64)], (8, 16, 32, 64))
    for n in f.rules:
        assert prove(f, n, 100, timeout=20_000)[0] == 'proved', n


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
