"""What somebody meets who only has the guide: its example, `check` in a new directory, and messages for the usual mistakes."""
import os
import re
import subprocess

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

GUIDE = os.path.join(os.path.dirname(PRELUDE), 'template', 'AGENTS.md')


@pytest.fixture(scope='module')
def new(tmp_path_factory):
    folder = tmp_path_factory.mktemp('new')
    assert main(['new', str(folder)]) == 0
    return folder


def errors(folder, text):
    (folder / 'x.chyp').write_text(text)
    return [f'{line}: {msg}' for _, line, msg in check_file(str(folder / 'x.chyp')).errors]


def test_the_example_of_the_guide(new, capsys):
    with open(GUIDE) as f:
        code = f.read().split('prints how many words a file has:\n')[1].split('    byssus compile')[0]
    (new / 'count.chyp').write_text(re.sub('^    ', '', code, flags=re.M))
    (new / 'some.txt').write_text('one two\nthree\n')
    assert main(['compile', str(new / 'count.chyp')]) == 0
    assert subprocess.run([new / 'build' / 'count', new / 'some.txt'], capture_output=True, text=True).stdout == '3 words\n'


def test_what_the_guide_says_about_inputs(new):
    (new / 'y.chyp').write_text('import lib.run\ngen quote.two : 0 -> 1\ngen quote.three : 0 -> 1\ndef two = sub\ndef three = id * sub ; sub\n'
                                'def f = quote.two * id ; run\ndef g = quote.three * id ; run\ndef plus = add\n')
    rt = Runtime(load(str(new / 'y.chyp')))
    assert rt.call('f', [(7, 2)]) == 5 and rt.call('g', [(10, (7, 2))]) == 5
    assert rt.call('plus', [(1, 2), 5]) == 5


def test_check_leaves_out_an_unchanged_library(tmp_path, capsys):
    main(['new', str(tmp_path)])
    capsys.readouterr()
    assert main(['check', str(tmp_path)]) == 0
    out = capsys.readouterr().out
    assert 'hello.chyp' in out and '/lib/' not in out and 'left out: ' in out
    (tmp_path / 'mine').mkdir()
    (tmp_path / 'mine' / 'bad.chyp').write_text('def f = nothing\n')
    assert main(['check', str(tmp_path)]) == 1            # files in other folders are checked


@pytest.fixture
def small(tmp_path):
    """A directory with a small library, so that all of it is checked quickly."""
    for name in 'run', 'list', 'pure/boxes', 'pure/wires', 'machine/boxes', 'machine/common':
        (tmp_path / 'lib' / f'{name}.chyp').parent.mkdir(parents=True, exist_ok=True)
        with open(os.path.join(PRELUDE, f'{name}.chyp')) as f:
            (tmp_path / 'lib' / f'{name}.chyp').write_text(f.read())
    (tmp_path / 'a.chyp').write_text('import lib.run\ndef f = copy ; add\n')
    return tmp_path


def test_check_takes_a_changed_library(small, capsys):
    def checked(*args):
        code = main(['check', *map(str, args)])
        out = capsys.readouterr().out
        return code, [n for n in ('a', 'run', 'list', 'own') if f'{os.sep}{n}.chyp' in out]
    assert checked(small) == (0, ['a'])
    assert checked(small, '--lib') == (0, ['a', 'run', 'list'])
    assert checked(small / 'lib') == (0, ['run', 'list'])
    (small / 'lib' / 'own.chyp').write_text('import lib.run\n')
    assert checked(small) == (0, ['a', 'own'])            # not one of byssus's
    with open(small / 'lib' / 'list.chyp', 'a') as f:
        f.write('\nrule wrong : n.1 = n.2\n')
    assert checked(small) == (1, ['a', 'run', 'list', 'own'])


@pytest.mark.parametrize('code, message', [
    ('def f = copy ; add * id ; mul', '3: 2 wires come out of `copy`, and `add * id` takes 3'),
    ('def f = copy ; (id * n.1) ;   # one more\n  id * n.2 ; ite', '4: 2 wires come out of `id * n.2`, and `ite` takes 3'),
    ('def f = fst ; (copy ; copy) * id', '3: 2 wires come out of `copy`, and `copy` takes 1'),
    ('def f = del ; id', '3: 0 wires come out of `del`, and `id` takes 1'),
    ('def f = id ; cons', '3: 1 wire comes out of `id`, and `cons` takes 2'),
])
def test_wires_that_do_not_fit(new, code, message):
    assert errors(new, f'import lib.run\n\n{code}\n')[0] == message


def test_a_long_step_is_shortened(new):
    row = ' * '.join(['id'] * 40)
    first = errors(new, f'import lib.run\ndef f = copy ; {row}\n')[0]
    assert first.startswith('2: 2 wires come out of `copy`, and `id * id') and first.endswith('id` takes 40') and len(first) < 130


@pytest.mark.parametrize('code, where', [
    ('def read.one = id', 'system.chyp'), ('def print = id', 'process.chyp'), ('let unpair = id', 'pure/wires.chyp'), ('gen fst : 2 -> 1', 'pure/boxes.chyp')])
def test_names_that_are_taken(new, code, where):
    name = code.split()[1]
    message = errors(new, f'import lib.app\n{code}\n')[0]
    found = re.search(r'already defined.*, in (\S+):(\d+)\. ', message)
    assert found[1].endswith('lib/' + where)
    with open(found[1]) as f:
        assert re.match(rf'(def|let|gen) {re.escape(name)}\b', f.read().split('\n')[int(found[2]) - 1])


@pytest.mark.parametrize('end', ['app.print', 'app.print ; id * n.0 ; cons'])
def test_main_without_an_exit_status(new, end, capsys):
    (new / 'm.chyp').write_text(f'import lib.app\ngen s.hi : 0 -> 1\ndef main = del * del * id ; (s.hi ; string.of) * id ; {end}\n')
    assert main(['compile', str(new / 'm.chyp')]) == 1
    assert 'm.chyp:3: main has to give (status . world)' in capsys.readouterr().err


def test_main_that_does_not_take_the_arguments(new, capsys):
    (new / 'm.chyp').write_text('import lib.io\ngen s.hi : 0 -> 1\ndef main = s.hi * id ; put.text ; exit.zero\n')
    assert main(['compile', str(new / 'm.chyp')]) == 1
    err = capsys.readouterr().err
    assert 'm.chyp:3: ' in err and 'main takes argc, argv, world, and here it has 1 input: start it with `no.arguments`' in err


def test_branches_that_end_differently(new, capsys):
    (new / 'b.chyp').write_text('import lib.app\ngen quote.b.one : 0 -> 1\ngen quote.b.two : 0 -> 1\ndef b.one = unpair ; print\ndef b.two = unpair ; del * id\n'
                                'gen b : 1 -> 1\ndef b = copy ; (fst * quote.b.one * quote.b.two ; ite) * id ; run\n'
                                'def main = one.argument ; cons ; b\n')
    assert main(['compile', str(new / 'b.chyp')]) == 1
    assert 'b.chyp:8: main gives a program or the world in one case and something else in another. ' in capsys.readouterr().err
