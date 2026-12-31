"""Byssus specialized to its own files: they are read once, kept, and taken only while they are the same."""
import os
import random
import shutil

import pytest

from byssus import link, loader, ready
from byssus.check import check_file, quick
from byssus.link import OWN
from byssus.loader import load
from byssus.runtime import Runtime, _eq
from byssus.specialize import PRELUDE
from byssus.values import Name

PROGRAM = """import lib.list
import lib.run          # the first one has imported this already
import lib.laws
gen n.7 : 0 -> 1
def seven = del ; n.7
rewrite open :
  seven
  = del ; n.7 by seven_def
"""


@pytest.fixture
def folder(tmp_path, monkeypatch):
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path / 'cache'))
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'a.chyp').write_text(PROGRAM)
    forget()
    yield tmp_path
    forget()


def forget():
    """As in a new process."""
    for known in (loader.befores, loader.beginnings, loader.trees, loader.proofs_of, loader.kparser.parse_cache):
        known.clear()


def kept(folder):
    place = folder / 'cache' / 'byssus' / 'ready'
    return sorted(p.name for p in place.iterdir() if p.name.startswith('library-')) if place.exists() else []


def seen(prog):
    st = prog.state
    return (prog.errors, prog.codes, prog.stays, [(type(p).__name__, p.start, p.end, p.line, p.name) for p in st.parts],
            [(n, loader.boxes(r.lhs, ()), loader.boxes(r.rhs, ())) for n, r in st.rules.items()], list(st.defs), list(st.graphs), st.rule_sequence,
            st.sequence, st.stated, st.where, st.first, st.imported, st.left_out, list(st.theorems), list(st.imported_proofs))


def test_the_same_as_reading(folder, monkeypatch):
    path = str(folder / 'a.chyp')
    with ready.nothing_kept():
        read = seen(load(path))
    assert not read[0] and not kept(folder)
    forget()
    assert seen(load(path)) == read
    assert len(kept(folder)) == 1
    forget()
    monkeypatch.setattr(loader.kparser, 'parse', None)              # the library can't be read from here on
    assert seen(load(path)) == read
    assert seen(load(path)) == read                                 # and again in the same process
    report = quick(lambda: check_file(path))
    assert report.ok and len(report.proofs) == 1


def test_another_folder_with_the_same_library(folder, monkeypatch):
    load(str(folder / 'a.chyp'))
    other = folder / 'other'
    shutil.copytree(PRELUDE, other / 'lib')
    shutil.copy(folder / 'a.chyp', other)
    forget()
    monkeypatch.setattr(loader.kparser, 'parse', None)
    prog = load(str(other / 'a.chyp'))
    assert not prog.errors
    assert {os.path.dirname(f) for f, _ in prog.state.where.values()} >= {str(other), str(other / 'lib')}
    assert all(f.startswith(str(other)) for f, _ in prog.state.where.values())


@pytest.mark.parametrize('changed', ['list.chyp', 'pure/wires.chyp'])          # imported by the program, and by the library
def test_a_changed_library_is_read(folder, changed):
    path = str(folder / 'a.chyp')
    assert 'mine' not in load(path).defs
    with open(folder / 'lib' / changed, 'a') as f:
        f.write('\ndef mine = id\n')
    forget()
    assert 'mine' in load(path).defs
    forget()
    assert 'mine' in load(path).defs


def test_spoiled_or_no_place(folder, monkeypatch):
    path = str(folder / 'a.chyp')
    good = load(path).codes
    for name in kept(folder):
        (folder / 'cache' / 'byssus' / 'ready' / name).write_bytes(b'\x80\x05half')
    forget()
    assert load(path).codes == good
    (folder / 'file').write_text('')
    monkeypatch.setenv('XDG_CACHE_HOME', str(folder / 'file'))
    forget()
    assert load(path).codes == good


def test_check_reads_every_file(folder, monkeypatch, capsys):
    from byssus.cli import main
    load(str(folder / 'a.chyp'))
    forget()
    monkeypatch.setattr(ready, 'get', lambda path: pytest.fail('asked for what was kept') if 'library-' in path else None)
    assert main(['check', str(folder / 'a.chyp')]) == 0


def test_only_so_many(tmp_path, monkeypatch):
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path))
    monkeypatch.setattr(ready, 'KEPT', 3)
    for i in range(5):
        ready.put(ready.place('n', i), i)
        os.utime(ready.place('n', i), (i, i))
    assert [ready.get(ready.place('n', i)) for i in range(5)] == [None, None, 2, 3, 4]


@pytest.mark.parametrize('name', ['table.chyp', 'numbers.chyp', 'unread.chyp'])
def test_the_compilers_own_files(tmp_path, monkeypatch, name):
    monkeypatch.setenv('XDG_CACHE_HOME', str(tmp_path))
    path = os.path.join(OWN, name)
    prog = load(path)
    first = link._own(path)
    monkeypatch.setattr(link, 'load', None)
    again = link._own(path)
    for own in (first, again):
        assert own.codes == prog.codes and own.quotes == Runtime(prog).quotes
        assert {n: len(g.inputs()) for n, g in own.defs.items()} == {n: len(g.inputs()) for n, g in prog.defs.items()}


# --- the Python that the runtime writes leaves out the questions whose answer is known
BOXES = """import lib.run
gen n.2 : 0 -> 1
gen n.0 : 0 -> 1
gen quote.pair.yes : 0 -> 1
gen quote.pair.no : 0 -> 1
gen quote.many : 0 -> 1
gen quote.few : 0 -> 1
gen many : 1 -> 1
def pair.yes = copy ; (fst ; copy ; pairp * fst ; add) * snd ; cons
def pair.no = copy ; (fst ; n.2 * id ; add) * (copy ; pairp * id ; add) ; cons
def ask = copy ; ((fst ; pairp) * quote.pair.yes * quote.pair.no ; ite) * fst ; run
def parts = copy ; (copy ; (pairp * quote.pair.yes * quote.pair.no ; ite) * id ; run) * (copy ; fst * snd ; add) ; cons
def digits = copy ; (id * n.2 ; mod) * (copy ; (id * n.2 ; div) * (id * n.0 ; div) ; cons) ; cons
def few = snd
def step = copy ; (fst ; id * n.2 ; div) * (copy ; (fst ; id * n.2 ; mod) * (snd ; copy ; fst * id ; cons) ; cons) ; cons
def many = copy ; ((n.0 * fst ; lt) * quote.many * quote.few ; ite) * step ; run
"""


def some(rng, depth=3):
    return rng.choice([0, 1, 2, 5, -7, 1 << 70, 'a', Name('few')]) if not depth or rng.random() < 0.4 else (some(rng, depth - 1), some(rng, depth - 1))


@pytest.mark.parametrize('name', ['ask', 'parts', 'digits', 'many'])
def test_what_is_known_is_not_asked_again(tmp_path, name):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'b.chyp').write_text(BOXES)
    from byssus.specialize import with_supercompiler
    prog = load(str(tmp_path / 'b.chyp'))
    assert not prog.errors
    rt = with_supercompiler(prog)
    made = {w: rt.run_code(('call', Name('supercompiler.' + w)), (('seq', (('op', 'snd'), rt.quotes[name])), 0)) for w in ('smix', 'smix.runs')}
    # the body itself is followed step by step by walk.py, without any Python being written
    from byssus.runtime import Plain
    from byssus.walk import drive

    class Slow(Plain):
        def enter(self, tag, n, v, ctx):
            return drive(self, rt.codes[n.name], v) if isinstance(n, Name) and n.name in rt.codes else 0
    rng = random.Random(name)
    for _ in range(400):
        v = some(rng)
        want = drive(Slow(rt), rt.codes[name], v)
        assert _eq(rt.call(name, [v]), want), v
        for w, p in made.items():
            assert _eq(rt.run_code(p, v), want), (w, v)


def program(*steps, end):
    """A made program with input 0, a pair. A step is (variable, operation, input shape), or (variable, 'if', test, one side, the other)."""
    out = 0
    for k, op, s, *sides in steps:                  # the latest is the first of the list
        out = ((k, ('if', (s, (sides[0], (sides[1], 0)))) if sides else ('op', (op, s))), out)
    return out, end


def D(n):
    return 'D', n


def S(v):
    return 'S', v


def P(*items):
    return ('P', (items[0], P(*items[1:]))) if len(items) > 1 else items[0]


def test_a_variable_with_another_meaning_on_the_other_way(rt_of):
    """The two sides of a test may use the same number for different variables, and so may what comes after."""
    first = program((2, 'pairp', D(1)), (3, 'add', P(D(1), S(1))), end=P(D(2), D(3)))
    second = program((2, 'snd', D(0)), (3, 'fst', D(2)), (4, 'pairp', D(2)), (5, 'add', P(D(2), S(1))), end=P(D(3), D(4), D(5)))
    third = program((3, 'pairp', D(2)), (4, 'if', D(3), program((5, 'fst', D(2)), end=D(5)), program(end=S('no'))), end=D(4))
    for sides in ((first, second), (second, first)):
        body = program((1, 'fst', D(0)), (6, 'pairp', D(1)), (7, 'if', D(6), *sides), (2, 'snd', D(0)), (8, 'if', S(1), third, third), end=P(D(7), D(8)))
        p = 'rec', (0, (D(0), body))
        for v in [((1, 2), (3, 4)), (1, (3, 4)), ((1, 2), 5), (1, 5), (1, ((6, 7), 8))]:
            a, b = v
            pair = type(b) is tuple
            one = int(type(a) is tuple), (a if type(a) is int else 0) + 1
            two = b[0] if pair else 0, (int(pair), 1 if pair else b + 1)
            want = one if (type(a) is tuple) == (sides[0] is first) else two
            assert rt_of.run_code(p, v) == (want, b[0] if pair else 'no'), v


def test_a_variable_that_gets_another_value(rt_of):
    """What was known of the old value is not said of the new one."""
    yes = program((2, 'fst', D(2)), (5, 'snd', D(2)), (6, 'pairp', D(2)), end=P(D(5), D(6)))
    again = program((5, 'snd', D(2)), end=D(5))
    no = program((3, 'sub', P(S(9), D(2))), (4, 'if', D(3), again, program(end=S('nine'))), end=D(4))
    p = 'rec', (0, (D(2), program((3, 'pairp', D(2)), (7, 'if', D(3), yes, no), end=D(7))))
    for v, want in [((1, 2), (0, 0)), (((1, 2), 3), (2, 1)), (5, 0), (9, 'nine')]:
        assert rt_of.run_code(p, v) == want


@pytest.fixture
def rt_of(tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'c.chyp').write_text('import lib.run\n')
    return Runtime(load(str(tmp_path / 'c.chyp')))


def test_another_byssus_starts_again(tmp_path, monkeypatch):
    (tmp_path / 'prelude').mkdir()
    (tmp_path / 'a.py').write_text('1')
    (tmp_path / 'prelude' / 'a.chyp').write_text('def f = id')
    monkeypatch.setattr(ready, 'HERE', str(tmp_path))
    marks = []
    for path, text in [('a.py', '1'), ('a.py', '2'), ('prelude/a.chyp', 'def f = id ; id')]:
        (tmp_path / path).write_text(text)
        ready.byssus_itself.cache_clear()
        marks.append((ready.byssus_itself(), ready.byssus_itself(True)))
    ready.byssus_itself.cache_clear()
    assert marks[0][0] != marks[1][0] == marks[2][0] and len({m for _, m in marks}) == 3
