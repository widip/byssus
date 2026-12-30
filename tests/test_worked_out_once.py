"""The supercompiler is read once and kept, and the Python that the runtime writes works out each part of a value once."""
import os

import pytest

from byssus import specialize as S
from byssus.loader import load
from byssus.runtime import Emitter, Runtime
from byssus.values import Name


def test_the_kept_supercompiler_is_the_one_that_was_read(tmp_path, monkeypatch):
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path))
    read = S.programs('supercompiler.chyp')
    folder = tmp_path / 'byssus' / 'programs-of-the-library'
    kept, = folder.iterdir()
    monkeypatch.setattr(S, 'load', None)            # from here on it can't be read
    again = S.programs('supercompiler.chyp')
    assert again == read and repr(again) == repr(read)
    monkeypatch.undo()
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path))
    kept.write_text('{"half of')
    assert S.programs('supercompiler.chyp') == read


def test_a_folder_that_cannot_be_written(tmp_path, monkeypatch):
    (tmp_path / 'file').write_text('')
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'file'))
    assert 'supercompiler.smix' in S.programs('supercompiler.chyp')
    assert os.listdir(tmp_path) == ['file']


FILE = """import lib.run
gen n.5 : 0 -> 1
gen quote.one : 0 -> 1
gen quote.two : 0 -> 1
def part = snd ; fst
def one = copy ; part * part ; add
def two = copy ; (part ; n.5 * id ; add) * (copy ; part * part ; add) ; mul
def both = copy ; ((fst ; pairp) * quote.one * quote.two ; ite) * id ; run
def after = copy ; both * two ; cons
"""


@pytest.fixture
def rt(tmp_path):
    (tmp_path / 'lib').symlink_to(S.PRELUDE)
    (tmp_path / 'a.chyp').write_text(FILE)
    prog = load(str(tmp_path / 'a.chyp'))
    assert not prog.errors
    return Runtime(prog)


def python(rt, name):
    em = Emitter(rt, Name(name))
    em.code(rt.codes[name], ('v', 'x'), True)
    return '\n'.join(em.lines)


def test_each_part_is_worked_out_once(rt):
    assert python(rt, 'one').count('x[1]') == 1


def test_a_part_from_one_side_of_a_test_is_not_used_after_it(rt):
    text = python(rt, 'after')
    assert text.count('x[1]') == 3                  # in `one`, in `two`, and after the test
    for x, y in ((((1, 2), (3, 4)), ((6, (8 * 6)))), ((0, (3, 4)), (8 * 6, 8 * 6)), ((0, 7), (0, 0)), (5, (0, 0)), (((0, 0), ('red', 0)), (0, 0))):
        assert rt.call('after', [x]) == y
