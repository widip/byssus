"""`optimize` and `compile` keep which proofs of the library held, and do not check them again. `byssus check` always does."""
import glob
import json
import os
import shutil

import pytest

from byssus import check, proved
from byssus.check import check_file
from byssus.cli import main
from byssus.files import add_prelude
from byssus.loader import load
from byssus.specialize import PRELUDE

# dup_x86_add64 is proved in x86/copying.chyp, from laws about sums and cuts
USES = '''import lib.x86.copying
rewrite mine : x86_add64 ; copy = copy * copy ; id * sw * id ; x86_add64 * x86_add64 by dup_x86_add64
rewrite twice : x86_low32 ; x86_low32 = x86_low32 by step_low_twice
'''


@pytest.fixture
def program(tmp_path, monkeypatch):
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'cache'))
    add_prelude(str(tmp_path), 'x86.copying')
    (tmp_path / 'p.chyp').write_text(USES)
    check.TRIED.clear()
    return str(tmp_path / 'p.chyp')


def kept(program):
    files = glob.glob(os.path.join(os.path.dirname(program), 'cache', 'byssus', 'proofs-of-the-library', '*'))
    return json.load(open(files[0])) if files else None


def checked(monkeypatch):
    """The theorems of imported files whose steps are run from now on"""
    seen = []
    old = proved.check_imported
    monkeypatch.setattr(proved, 'check_imported', lambda st, names: seen.extend(names) or old(st, names))
    return seen


def test_the_second_time_nothing_is_checked(program, monkeypatch):
    seen = checked(monkeypatch)
    first = check_file(program, again=False)
    assert first.ok and 'dup_x86_add64' in seen
    rests, held = kept(program)
    assert 'dup_x86_add64' in rests and set(rests['dup_x86_add64']) and held
    seen.clear()
    check.TRIED.clear()
    second = check_file(program, again=False)
    prog = load(program)
    assert not [n for n in seen if check.ordinary(prog, n)] and second.ok          # a theorem about running programs is checked each time
    assert (second.assumed, second.trusted, second.tested, second.errors) == (first.assumed, first.trusted, first.tested, first.errors)
    whole = check_file(program)
    assert (whole.assumed, whole.trusted, whole.tested, whole.errors) == (first.assumed, first.trusted, first.tested, first.errors)


def test_check_does_not_look(program):
    assert check_file(program).ok and kept(program) is None


@pytest.mark.parametrize('before', [False, True])
def test_a_changed_library_is_checked(program, before):
    """A program with a wrong proof in its own copy of the library is refused, also after the library as it ships was found right."""
    if before:
        assert check_file(program, again=False).ok
    path = os.path.join(os.path.dirname(program), 'lib', 'x86', 'copying.chyp')
    text = open(path).read()
    at = text.index('rewrite dup_x86_add64 ')
    end = text.index('\nrewrite ', at)
    proof = text[at:end]
    last = proof.rindex(' by ')
    open(path, 'w').write(text[:at] + proof[:last] + ' by turn_mul' + text[end:])
    r = check_file(program, again=False)
    assert not r.ok and 'dup_x86_add64, which this file uses, is not proved' in str(r.errors)
    assert before or kept(program) is None


def test_any_change_forgets(tmp_path, monkeypatch):
    from byssus import saved
    here = tmp_path / 'byssus'
    shutil.copytree(PRELUDE, here / 'prelude')
    (here / 'check.py').write_text('1')
    monkeypatch.setattr(saved, 'HERE', str(here))
    places = [proved.place()]
    for f in ('check.py', 'prelude/machine/laws.chyp'):
        with open(here / f, 'a') as out:
            out.write('\n')
        places.append(proved.place())
    assert len(set(places)) == 3


@pytest.mark.skipif(os.uname().machine != 'x86_64' or not shutil.which('ld'), reason='needs as and ld on x86-64')
def test_compile_keeps_them_and_checks_a_changed_library(tmp_path, monkeypatch, capsys):
    """How `compile` picked an addition rests on a theorem of the library: a wrong proof of it is refused, also after the right one was kept."""
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'cache'))
    path = tmp_path / 'twice.chyp'
    path.write_text('import lib.process\ndef main = one.argument ; (copy ; add) * id ; print\n')
    assert main(['compile', str(path)]) == 0
    rests, held = kept(str(path))
    assert 'pick_add' in rests and held
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'other'))        # the rules are not tried again in this process, and are kept all the same
    assert main(['compile', str(path)]) == 0 and kept(str(path))[1] == held
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'cache'))
    law = tmp_path / 'lib' / 'x86' / 'arithmetic' / 'pick_checked.chyp'
    text = law.read_text()
    at = text.index('rewrite pick_add ')
    law.write_text(text[:at] + text[at:].replace(' by fits_def', ' by truth_def', 1))
    (tmp_path / 'cache' / 'byssus' / 'checked').unlink(missing_ok=True)
    check.TRIED.clear()
    capsys.readouterr()
    assert main(['compile', str(path)]) != 0
    assert 'pick_add' in ''.join(capsys.readouterr()) and not (tmp_path / 'build' / 'twice').exists()
