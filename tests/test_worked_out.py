"""What is worked out while compiling: `worked.out` in lib/constant.chyp, and the library that examples/shell carries, already read."""
import importlib.util
import random
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, at_length, deeply
from byssus.x86 import native
from test_native import needs_tools

ROOT = Path(__file__).parent.parent
SHELL = ROOT / 'examples' / 'shell'
PRELUDE = ROOT / 'byssus' / 'prelude'
START = """import lib.list
import lib.process
import lib.constant
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.7 : 0 -> 1
gen n.50 : 0 -> 1
gen n.3000000000 : 0 -> 1
gen s.hello : 0 -> 1
gen quote.f : 0 -> 1
gen quote.f.next : 0 -> 1
def f.next = unpair ; sw ; (copy ; mul) * id ; cons
"""
MAIN = 'def main = del * del * id ; id * (quote.f ; worked.out) ; sw ; write.value ; exit.zero\n'


@needs_tools
@pytest.mark.parametrize('f, says', [
    ('del ; n.7', '7'),
    ('id * n.1 ; sub', '-1'),
    ('del ; quote.f.next * n.0 * (n.1 * (n.7 * (n.50 * n.0 ; cons) ; cons) ; cons) ; list.fold ; copy ; cons ; s.hello * id ; cons', '(hello (2500 49 1) 2500 49 1)'),
])
def test_a_value_is_in_the_file(tmp_path, monkeypatch, capsys, f, says):
    (tmp_path / 'one.chyp').write_text(START + f'def f = {f}\n' + MAIN)
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    monkeypatch.chdir(tmp_path)
    assert main(['compile', 'one.chyp']) == 0, capsys.readouterr()
    out = subprocess.run([str(tmp_path / 'build' / 'one')], capture_output=True, text=True, timeout=10)
    assert out.returncode == 0 and out.stdout.startswith(says)
    # each pair is there once, also the list that is used twice
    assert (tmp_path / 'build' / 'one.s').read_text().count('\n.Ldata') == (5 if says[0] == '(' else 0)


@needs_tools
@pytest.mark.parametrize('body, says', [
    ('def f = id * n.3000000000 ; add ; copy ; mul ; copy ; mul\n' + MAIN, 'does not fit in 64 bits'),
    ('def f = del ; s.hello\n' + MAIN, 'gives a symbol or a name'),
    ('def f = id\ndef main = id * del * id ; (quote.f * id ; cons ; worked.out) * id ; sw ; write.value ; exit.zero\n', 'a definition that is known while compiling'),
])
def test_what_it_refuses(tmp_path, monkeypatch, capsys, body, says):
    (tmp_path / 'one.chyp').write_text(START + body)
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    monkeypatch.chdir(tmp_path)
    assert main(['compile', 'one.chyp']) != 0
    out = capsys.readouterr()
    assert says in out.out + out.err


# ------------------------------------------------------------ the library of examples/shell
def value(text):
    v = 0
    for c in reversed(text):
        v = (ord(c), v)
    return v


def items(v):
    out = []
    while type(v) is tuple:
        out.append(v[0])
        v = v[1]
    return out


def said(v):
    return ''.join(map(chr, items(v)))


def names(table):
    """name -> what the table says about it"""
    out, todo = {}, [table]
    while todo:
        t = todo.pop()
        if type(t) is tuple:
            for name, what in items(t[0]):
                out.setdefault(said(name), what)
            todo += items(t[1])[:1] + [t[1][1]] if type(t[1]) is tuple else []
    return {n: w for n, w in out.items() if w != 0}


class Library:
    """load.chyp with these files of the library and all that they import, in the Python runtime"""
    def __init__(self, folder, wanted, more=None):
        spec = importlib.util.spec_from_file_location('shell_prelude', SHELL / 'prelude.py')
        self.prelude = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.prelude)
        some = folder / 'some'
        todo = list(wanted)
        while todo:
            name = todo.pop()
            if not (some / name).exists():
                (some / name).parent.mkdir(parents=True, exist_ok=True)
                (some / name).write_text((more or {}).get(name) or (PRELUDE / name).read_text())
                todo += [m.replace('.', '/') + '.chyp' for m in re.findall(r'(?m)^import lib\.(\S+)', (some / name).read_text())]
        self.texts = {f'lib/{p.relative_to(some).as_posix()}': self.prelude.plain(p.read_text()) for p in some.rglob('*.chyp')}
        home = folder / 'shell'
        shutil.copytree(SHELL, home, ignore=shutil.ignore_patterns('*.py', 'build', '__pycache__', 'lib'))
        (home / 'lib').symlink_to(PRELUDE)
        self.prelude.PRELUDE = some
        self.prelude.write(home)
        self.program = load(str(home / 'load.chyp'))
        assert not self.program.errors
        self.rt = Runtime(self.program)
        made = at_length(self.program, 'ready.all', 0)
        self.library = self.at('##ready', made)
        assert self.library[0] == 0                      # it is only used where the text would have been
        self.empty = self.rt.call('table.full', [])
        self.ready = self.rt.call('dict.put', [value('##ready'), (1, self.library[1]), self.empty])

    def at(self, name, table):
        return self.rt.call('dict.get', [value(name), table])

    def read(self, text, file, known):
        words = deeply(lambda: self.rt.call('words', [value(text)]))
        return self.rt.call('load.from', [((words, ((value(file), (0, 0)), known)), (0, 0))])[0]

    def by_import(self, files, text=''):
        return self.read(''.join(f'import {f[:-5].replace("/", ".")}\n' for f in files) + text, 'main', (self.ready, (0, (0, 0))))

    def by_text(self, files, text=''):
        known, seen = (self.empty, (0, (0, 0))), []

        def go(f, known):
            if f in seen:
                return known
            seen.append(f)
            for m in re.findall(r'(?m)^import (\S+)', self.texts[f]):
                known = go(m.replace('.', '/') + '.chyp', known)
            for part in re.split(r'(?m)^(?=def |let )', re.sub(r'(?m)^import .*\n', '', self.texts[f])):
                known = self.read(part, f, known)
            return known
        for f in files:
            known = go(f, known)
        return self.read(text, 'main', known), seen


@pytest.fixture(scope='module')
def library(tmp_path_factory):
    return Library(tmp_path_factory.mktemp('library'), ['string.chyp', 'mix.chyp', 'laws.chyp', 'machine/places.chyp', 'machine/unique.chyp', 'x86/registers/parts.chyp'])


def test_an_import_is_the_same_as_reading_the_text(library):
    pick = random.Random(7)
    files = sorted(library.texts)
    choices = [['lib/machine/unique.chyp', 'lib/machine/places.chyp'], ['lib/machine/places.chyp', 'lib/machine/unique.chyp']]      # a gen in one, a def in the other
    for wanted in choices + [pick.sample(files, k) for k in (1, 2, 2, 3, 3, 4)]:
        a = library.by_import(wanted, 'def own.one = id\nrule own_two : id ; id = id\n')
        b, seen = library.by_text(wanted, 'def own.one = id\nrule own_two : id ; id = id\n')
        assert a[1][0] == b[1][0] == 0                                       # no mistakes
        assert [said(n) for n in items(a[1][1][0])] == [said(n) for n in items(b[1][1][0])]
        x, y = names(a[0]), names(b[0])
        assert x.pop('##ready') and [said(n) for n in items(x.pop(' '))] == [said(n) for n in items(y.pop(' '))]      # the rules, in the same order
        assert x == y
        assert sorted(said(f[0][0]) for f in items(a[1][1][1])) == sorted(seen)


def test_two_names_with_the_same_key(library):
    one = [n for n in names(library.by_text(sorted(library.texts))[0][0]) if n[0] not in '# ']
    keys = {}
    for n in one:
        keys.setdefault(library.rt.call('key', [value(n)]), []).append(n)
    both = next(v for v in keys.values() if len(v) > 1)
    tables = [library.rt.call('dict.put', [value(n), ('def', (1, (1, i))), 0]) for i, n in enumerate(both[:2])]
    assert names(library.rt.call('both', [tuple(tables)])) == names(library.rt.call('both', [tuple(tables[::-1])])) == {
        both[0]: ('def', (1, (1, 0))), both[1]: ('def', (1, (1, 1)))}


def test_a_file_with_a_mistake_is_left_out(tmp_path):
    got = Library(tmp_path, ['wrong.chyp', 'run.chyp'], {'wrong.chyp': 'import lib.run\ndef x.y = nobody\n'})
    assert got.at('lib/run.chyp', got.library[1]) and not got.at('lib/wrong.chyp', got.library[1])


def test_the_order_of_the_files(library):
    order = [f'lib/{n}' for n, _ in library.prelude.in_order({f[4:]: t for f, t in library.texts.items()})]
    assert sorted(order) == sorted(library.texts)
    for i, f in enumerate(order):
        for m in re.findall(r'(?m)^import (\S+)', library.texts[f]):
            assert m.replace('.', '/') + '.chyp' in order[:i]


@needs_tools
def test_another_value_than_the_source_says(tmp_path, monkeypatch, capsys):
    """`compile` compares its diagrams with the source, and there the value is asked for again."""
    monkeypatch.chdir(tmp_path)
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'two.chyp').write_text('import lib.process\nimport lib.constant\ngen n.1 : 0 -> 1\ngen n.2 : 0 -> 1\ngen quote.one : 0 -> 1\ngen quote.two : 0 -> 1\n'
                                       'def one = del ; n.1 * n.2 ; cons\ndef two = del ; n.2 * n.2 ; cons\n'
                                       'def main = del * del * id ; id * (quote.one ; worked.out) ; sw ; write.value ; exit.zero\n')
    right = native.Drawing.worked_out
    assert main(['compile', 'two.chyp']) == 0
    assert 'NOT compared' not in capsys.readouterr().out
    monkeypatch.setattr(native.Drawing, 'worked_out', lambda self, f: right(self, ('quote', 'two')))
    assert main(['compile', 'two.chyp']) != 0
    shown = capsys.readouterr()
    assert 'do not do what its chyp source says' in shown.out + shown.err
