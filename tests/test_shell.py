"""byssus, the live shell of examples/shell: one line, a pipe, a terminal, and files that change. It is compiled once, which takes about two and a half minutes.
With BYSSUS_SHELL=path the tests use that one instead."""
import fcntl
import hashlib
import os
import pty
import random
import re
import select
import shutil
import subprocess
import sys
import tempfile
import time
from importlib import import_module
from pathlib import Path
from runpy import run_path

import pytest

from byssus.cli import main
from byssus.inputs import read_inputs
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.values import show_value
from byssus.x86 import build
from test_native import needs_tools

HOME = Path(__file__).parent.parent / 'examples' / 'shell'
pytestmark = needs_tools
FACT = """gen fact : 1 -> 1
gen n.1 : 0 -> 1
gen n.10 : 0 -> 1
gen n.99999999999999999999 : 0 -> 1
gen quote.fact.more : 0 -> 1
gen quote.fact.end : 0 -> 1
gen quote.nobody : 0 -> 1
gen add : 2 -> 1
gen mul : 2 -> 1
gen sub : 2 -> 1
gen copy : 1 -> 2
gen ite : 3 -> 1
gen run : 2 -> 1
gen del : 1 -> 0
def fact.end = del ; n.1
def fact.more = copy ; id * (id * n.1 ; sub ; fact) ; mul
def fact = copy ; (id * quote.fact.more * quote.fact.end ; ite) * id ; run
rule fact_end : n.1 ; fact = n.1
theorem same : n.1 ; fact = n.1 by rule(fact_end)
"""


@pytest.fixture(scope='session')
def shell():
    if 'BYSSUS_SHELL' in os.environ:                  # one that is compiled already
        return Path(os.environ['BYSSUS_SHELL'])
    # The tests may run in several processes: the first one compiles it, and the others wait. The next run with the same files takes it too
    files = sorted(p for d in (HOME, HOME.parent.parent / 'byssus') for e in ('*.py', '*.chyp') for p in d.rglob(e) if 'build' not in p.relative_to(d).parts)
    mark = hashlib.sha256(b''.join(str(p).encode() + p.read_bytes() for p in files)).hexdigest()[:16]
    folder = Path(tempfile.gettempdir()) / f'byssus-{mark}'
    folder.mkdir(exist_ok=True)
    made = folder / 'm' / 'build' / 'byssus'
    with open(folder / 'lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not made.exists():
            shutil.copytree(HOME, folder / 'm', ignore=shutil.ignore_patterns('build'), dirs_exist_ok=True)
            with pytest.MonkeyPatch.context() as m:
                # 90 MB of proofs, about how instructions are picked: `byssus compile` checks them, and here is no time for it
                m.setattr(build, 'check_picked', lambda *a: 0)
                m.syspath_prepend(str(HOME))
                import_module('prelude').write(folder / 'm')
                assert main(['compile', str(folder / 'm' / 'byssus.chyp')]) == 0
    return made


@pytest.fixture
def ask(shell, tmp_path):
    (tmp_path / 'fact.chyp').write_text(FACT)

    def ask(*args, text=''):
        r = subprocess.run([shell, *args], input=text, capture_output=True, text=True, cwd=tmp_path, timeout=60)
        return r.returncode, r.stdout, r.stderr
    return ask


@pytest.mark.parametrize('line, answer', [
    ('n.2 * n.3 ; add', 'n.5'), ('n.2 * n.3 ; sub', 'n.m1'), ('n.2 * n.3 ; sw', 'n.3 * n.2'), ('n.2 * n.3 ; sw ; sub', 'n.1'),
    ('n.1 * n.2 * n.3 ; sw[2, 0, 1]', 'n.3 * n.1 * n.2'), ('s.red * quote.fact ; cons', 's.red * quote.fact ; cons'),
    ('n.4 ; copy ; cons', 'n.4 * n.4 ; cons'), ('quote.fact * n.5 ; run', 'n.120'), ('n.10 ; fact', 'n.3628800'),
    ('n.72 * (n.105 * n.0 ; cons) ; cons', 'n.72 * (n.105 * n.0 ; cons) ; cons # Hi'), ('copy ; add', '1 -> 1'), ('n.3 ; del', 'id0'), ('n.7 ; id ; id * id0', 'n.7'), ('n.7 * n.0 ; div', 'n.0'), ('n.9223372036854775807', 'n.9223372036854775807')])
def test_one_line(ask, line, answer):
    status, out, err = ask('fact.chyp', '-c', line)
    assert (status, err) == (0, '')
    assert out.split('\n')[0] == answer


@pytest.mark.parametrize('line, message', [
    ('n.2 ; add', 'gives 1'), ('nothing', 'nothing is not defined'), ('(n.1', '( is not closed'), ('n.1 ; ; n.2', '; is where a box should be'),
    ('n.1 n.2', 'n.2 is left over at the end'), ('n.9223372036854775807 * n.1 ; add', 'does not fit in 64 bits'),
    ('n.99999999999999999999', 'does not fit in 64 bits'), ('n.3 ; stop', 'stopped with n.3'), ('quote.nobody * n.1 ; run', 'has no def'),
    ('def fact = copy', 'is there already or has other wires'), ('gen f : 1 ->', 'gen needs'), (':nothing', 'no such command')])
def test_mistakes(ask, line, message):
    status, out, err = ask('fact.chyp', '-c', line)
    assert (status, out) == (1, '')
    assert message in err and err.count('\n') == 1


def test_the_same_answers_as_the_runtime(ask, tmp_path):
    """Random diagrams, all in one pipe."""
    dice = random.Random(4)

    def term(size):
        if size == 0:
            return dice.choice([f'n.{dice.randrange(99)}', f'n.m{dice.randrange(1, 99)}', 's.red', 's.blue'])
        a = term(dice.randrange(size))
        if dice.random() < .4:
            return f'({a} ; {dice.choice(["copy ; cons", "copy ; id * snd ; eq", "fst", "snd", "pairp", "id * n.3 ; cons", "copy ; sw ; id * fst ; cons"])})'
        return f'({a} * {term(dice.randrange(size))} ; {dice.choice(["cons", "eq", "lt", "sw ; cons", "id * n.5 * id ; sw[2, 0, 1] ; ite", "id * copy ; ite"])})'
    terms = [term(dice.randrange(1, 9)) for _ in range(300)]
    names = {n for t in terms for n in re.findall(r'[ns]\.\w+', t)}
    boxes = 'gen copy : 1 -> 2\ngen ite : 3 -> 1\n' + ''.join(f'gen {b} : 1 -> 1\n' for b in ('fst', 'snd', 'pairp')) + ''.join(f'gen {b} : 2 -> 1\n' for b in ('cons', 'eq', 'lt'))
    source = boxes + ''.join(f'gen {n} : 0 -> 1\n' for n in sorted(names)) + ''.join(f'def t{i} = {t}\n' for i, t in enumerate(terms))
    (tmp_path / 'terms.chyp').write_text(source)
    program = load(str(tmp_path / 'terms.chyp'))
    assert not program.errors
    runtime = Runtime(program)
    status, out, err = ask('terms.chyp', text=''.join(f't{i}\n' for i in range(len(terms))))
    said = out.splitlines()
    assert (status, err, len(said)) == (0, '', len(terms))

    def shown(v):
        if isinstance(v, tuple):
            a, b = shown(v[0]), shown(v[1])
            return f'{a if " " not in a else f"({a})"} * {b if " " not in b else f"({b})"} ; cons'
        return f'n.{v}'.replace('-', 'm') if isinstance(v, int) else f's.{v}'
    for i, line in enumerate(said):
        assert line == shown(runtime.call(f't{i}', [])), terms[i]


def test_a_drawing(ask):
    assert ask('-c', ':w n.7 * n.2 ; sw ; sub') == (0, '╷     n.7\n│ ╷   n.2\n2─1   n.2 * n.7 ; sub = n.m5\n╵     n.m5\n', '')


def test_statements_from_a_pipe(ask):
    text = 'def f = copy ;\n  mul\nn.5 ; f\n# nothing\n\ndef f = copy ; add\nn.5 ; f\nn.1 ; g\nn.8 ; f'
    status, out, err = ask(text=text)
    assert (status, out, err) == (0, 'f : 1 -> 1\nn.25\nf : 1 -> 1\nn.10\nn.16\n', 'g is not defined\n')
    assert ask(text='n.1 ; g\n')[0] == 1
    assert ask(text=':quit\nn.1\n') == (0, '', '')


def test_mistakes_in_a_file(ask, tmp_path):
    (tmp_path / 'bad.chyp').write_text('import fact\ngen n.3 : 0 -> 1\ndef f = nope\ndef g = n.3 ; fact\nimport missing\n')
    status, out, err = ask('bad.chyp', '-c', 'g')
    assert out == 'n.6\n' and 'bad.chyp:3: nope is not defined\n' in err and 'missing' in err
    assert ask('none.chyp', '-c', 'n.1')[2] == 'none.chyp cannot be read\n'
    assert ask('fact.chyp', 'more')[0] == 2


def test_import_as(ask, tmp_path):
    """As in Chyp: what x defines gets a name that starts with a dot, so it does not clash, and nobody else can write it."""
    (tmp_path / 'middle.chyp').write_text('import fact as deep\ngen n.4 : 0 -> 1\ngen add : 2 -> 1\ngen snd : 1 -> 1\ndef fact.end = snd ; n.4 * id ; add\n')
    (tmp_path / 'user.chyp').write_text('import fact as r\nimport middle as m\ngen n.3 : 0 -> 1\ngen add : 2 -> 1\ndef fact = n.3 * id ; add\n')
    assert ask('user.chyp', '-c', 'n.5 ; fact') == (0, 'n.8\n', '')
    for name in ('r.fact', 'm.fact.end', 'm.deep.fact', 'deep.fact', 'fact.more'):
        status, out, err = ask('user.chyp', '-c', 'n.5 ; ' + name)
        assert (status, out) == (1, '') and f'{name} is not defined' in err
        (tmp_path / 'bad.chyp').write_text((tmp_path / 'user.chyp').read_text() + f'def g = {name}\n')
        assert f'Undefined term: {name}' in [e[2] for e in load(str(tmp_path / 'bad.chyp')).errors]
        assert ask('bad.chyp', '-c', 'n.1')[2] == f'bad.chyp:6: {name} is not defined\n'


def test_names(ask):
    assert ask('fact.chyp', '-c', ':names fact')[1] == 'fact : 1 -> 1\nfact.end : 1 -> 1\nfact.more : 1 -> 1\n'


def test_check_without_python(ask, monkeypatch):
    monkeypatch.setenv('PATH', '/nowhere')
    status, out, err = ask('fact.chyp', '-c', ':check')
    assert status == 127 and err.endswith('python3 is not installed\n')


def test_its_own_source(ask):
    """byssus reads its own files, and its parser runs in it."""
    status, out, err = ask(str(HOME / 'read.chyp'), '-c', '((n.110 * (n.46 * (n.53 * n.0 ; cons) ; cons) ; cons) ; string.number)')
    assert (status, out, err) == (0, 'n.0\n', '')
    assert ask(str(HOME / 'byssus.chyp'), '-c', 'n.12 ; string.show ; string.number')[1] == 'n.1 * n.12 ; cons\n'


class Terminal:
    def __init__(self, folder, shell, *args):
        self.rest = b''                          # what it wrote after the last text that a test waited for
        self.pid, self.file = pty.fork()
        if self.pid == 0:
            os.chdir(folder)
            os.execv(shell, [str(shell), *args])

    def until(self, text, seconds=15):
        """What it writes until this comes."""
        seen, end = self.rest, time.time() + seconds
        while text.encode() not in seen:
            assert time.time() < end, (text, seen.decode(errors='replace'))
            if select.select([self.file], [], [], 0.1)[0]:
                seen += os.read(self.file, 65536)
        at = seen.index(text.encode()) + len(text.encode())
        seen, self.rest = seen[:at], seen[at:]
        return seen.decode(errors='replace')

    def type(self, keys, until):
        os.write(self.file, keys.encode())
        return self.until(until)


@pytest.fixture
def terminal(shell, tmp_path):
    (tmp_path / 'fact.chyp').write_text(FACT)
    t = Terminal(tmp_path, shell, 'fact.chyp')
    t.until('⌁ ')
    yield t
    os.close(t.file)
    os.waitpid(t.pid, 0)


def test_keys(terminal):
    terminal.type('n.4 ; fact\r', 'n.24\r\n')
    terminal.type('\x1b[A\x01\x1b[C\x1b[C\x1b[3~5\r', '⌁ n.5 ; fact\r\nn.120\r\n')            # up, start, right, right, Delete
    terminal.type('n.9\x15n.3 ; fac\t\r', '⌁ n.3 ; fact\r\nn.6\r\n')                          # Ctrl-U, Tab
    terminal.type('fact.\t\t', 'fact.end  fact.more\r\n')
    terminal.type('\x15n.1 * n.2\x17\x17\x17n.8\r', 'n.8\r\nn.8\r\n\r\x1b[K⌁ ')                         # Ctrl-W
    terminal.type('\x04', '\r\n')


def test_ctrl_c(terminal):
    terminal.type('gen on : 1 -> 1\rdef on = copy ; add ; on\r', 'on : 1 -> 1\r\n')
    terminal.type('n.0 ; on\r', 'n.0 ; on\r\n')
    time.sleep(0.3)
    terminal.type('\x03', '⌁ ')
    terminal.type('n.2 ; fact\r', 'n.2\r\n\r\x1b[K⌁ ')
    terminal.type('\x04', '\r\n')


def test_a_file_that_changes(terminal, tmp_path):
    path = tmp_path / 'fact.chyp'
    terminal.type('def twice = copy ; add\r', 'twice : 1 -> 1')
    terminal.type('n.4 ; fact ; twice\r', 'n.48\r\n')
    path.write_text(FACT.replace('fact ; mul', 'fact ; add').replace('; fact) ; mul', '; fact) ; add'))
    assert 'fact.chyp has changed' in terminal.until('n.22\r\n')
    path.write_text(FACT.replace('def fact.end = del', 'def fact.end = dell'))
    terminal.until('fact.chyp:15: dell is not defined')
    terminal.until('⌁ ')
    other = tmp_path / 'other'
    other.write_text(FACT)
    os.replace(other, path)                      # as editors do
    terminal.until('n.48\r\n')
    path.unlink()
    time.sleep(0.8)
    path.write_text(FACT)
    terminal.until('n.48\r\n\r\x1b[K⌁ ')
    terminal.type('\x04', '\r\n')


# --- the prelude that the program carries
PRELUDE = HOME.parent.parent / 'byssus' / 'prelude'


def test_the_whole_prelude_is_there_without_files(ask, tmp_path):
    files = sorted(p for p in PRELUDE.rglob('*.chyp') if 'derived' not in p.parts)
    assert len(files) > 100
    for path in files:
        name = '.'.join(path.relative_to(PRELUDE).with_suffix('').parts)
        (tmp_path / 'one.chyp').write_text(f'import lib.{name}\n')
        assert (name, *ask('one.chyp', '-c', 'n.1')) == (name, 0, 'n.1\n', '')
    assert ask(text='import lib.string\ns.one_two_three ; string.text ; string.words ; list.size\n')[1].endswith('n.3\n')


def test_the_prelude_is_the_same_as_the_files(ask, tmp_path):
    (tmp_path / 'one.chyp').write_text('import lib.app\n')
    carried = ask('one.chyp', '-c', ':names')
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    assert ask('one.chyp', '-c', ':names') == carried and 'app.read' in carried[1]


def test_files_on_the_disk_go_first(ask, tmp_path):
    (tmp_path / 'one.chyp').write_text('import lib.list\n')
    (tmp_path / 'lib').mkdir()
    (tmp_path / 'lib' / 'list.chyp').write_text('gen n.7 : 0 -> 1\ndef mine = n.7\n')
    assert ask('one.chyp', '-c', 'mine') == (0, 'n.7\n', '')
    (tmp_path / 'one.chyp').write_text('import lib.nothing\n')
    code, out, err = ask('one.chyp', '-c', 'n.1')
    assert 'lib/nothing.chyp cannot be read' in out + err


def test_an_import_after_something_else(ask, tmp_path):
    """The library is read already, but not if the file has names of its own before the import: one may be taken."""
    (tmp_path / 'one.chyp').write_text('import lib.run\ndef list.fold = id\nimport lib.list\n')
    code, out, err = ask('one.chyp', '-c', 'n.1')
    assert 'list.fold is there already' in out + err
    (tmp_path / 'one.chyp').write_text('import lib.run\ndef mine = id\nimport lib.list\nimport lib.string\n')
    assert ask('one.chyp', '-c', 's.a_b ; string.of ; list.size ; mine') == (0, 'n.3\n', '')


def test_a_library_next_to_the_file(ask, tmp_path):
    """The same files as those inside, then one of them changed, which a file between them imports, then one taken away."""
    (tmp_path / 'one.chyp').write_text('import lib.string\n')
    alone = ask('one.chyp', '-c', ':names')
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    assert ask('one.chyp', '-c', ':names') == alone
    lists = tmp_path / 'lib' / 'list.chyp'
    lists.write_text(lists.read_text().replace('def list.fold =', 'def list.mine = id\ndef list.fold ='))
    changed = ask('one.chyp', '-c', ':names')
    assert 'list.mine' in changed[1] and changed[1].replace('list.mine : 1 -> 1\n', '') == alone[1]
    assert ask('one.chyp', '-c', 'n.3 ; list.mine')[1] == 'n.3\n'
    lists.unlink()
    assert ask('one.chyp', '-c', ':names') == alone


def test_an_import_takes_what_was_read_while_compiling(shell, tmp_path):
    """The answers are the same if it reads the text, so this looks at the time: about a twentieth of what the text takes."""
    (tmp_path / 'one.chyp').write_text('import lib.app\nimport lib.supercompiler\n')
    (tmp_path / 'text.chyp').write_text('gen n.1 : 0 -> 1\nimport lib.app\nimport lib.supercompiler\n')

    def quickest(name):
        times = []
        for _ in range(9):
            start = time.perf_counter()
            assert subprocess.run([shell, name, '-c', 'n.1 * n.2 ; add'], cwd=tmp_path, capture_output=True, text=True).stdout == 'n.3\n'
            times.append(time.perf_counter() - start)
        return min(times)
    assert quickest('one.chyp') < quickest('text.chyp') / 2
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    assert quickest('one.chyp') < quickest('text.chyp') / 2
    plain = run_path(str(HOME / 'prelude.py'))['plain']
    for file in (tmp_path / 'lib').rglob('*.chyp'):          # as `specialize` writes them, without comments and proofs
        file.write_text(plain(file.read_text()))
    assert quickest('one.chyp') < quickest('text.chyp') / 2


def test_import_as_after_import(ask, tmp_path):
    (tmp_path / 'one.chyp').write_text('import lib.list as l\nimport lib.list\n')
    assert ask('one.chyp', '-c', 'n.1 * (n.2 * n.0 ; cons) ; cons ; list.size') == (0, 'n.2\n', '')


# --- byssus run, and the other commands
MORE = """import lib.list
gen n.5 : 0 -> 1
gen stop : 1 -> 1
def both = copy * id ; id * add
def none = del
def five = n.5
def pack = cons
def boom = stop
def size = list.size
"""


@pytest.mark.parametrize('words', [
    ['fact.chyp', 'fact', 'n.5'], ['more.chyp', 'both', 'n.1', 'n.2'], ['more.chyp', 'both', 'n.1 * n.2'], ['more.chyp', 'none', 'n.1'], ['more.chyp', 'five'],
    ['more.chyp', 'pack', 's.red', 'quote.size'], ['more.chyp', 'pack', 'n.72 ; id', 'n.105 * n.0 ; cons'], ['more.chyp', 'boom', 'n.7'],
    ['more.chyp', 'size', '5'], ['more.chyp', 'size', 'id'], ['more.chyp', 'size'], ['more.chyp', 'size', 'n.1', 'n.2'], ['more.chyp', 'nobody', 'n.1'],
    ['nothing.chyp', 'size', 'n.1']], ids=' '.join)
def test_run_is_the_same_as_in_python(ask, tmp_path, capsys, monkeypatch, words):
    (tmp_path / 'more.chyp').write_text(MORE)
    (tmp_path / 'fact.chyp').write_text(FACT[:FACT.index('theorem')])       # Python also refuses the short proof there
    status, out, err = ask('run', *words)
    monkeypatch.chdir(tmp_path)
    assert main(['run', *words]) == status
    assert capsys.readouterr().out == out and bool(err) == (status != 0)


def test_other_commands_go_to_python(ask, tmp_path, monkeypatch):
    says = tmp_path / 'python'
    says.write_text('#!/bin/sh\nfor word; do echo "($word)"; done\nexit 7\n')
    says.chmod(0o755)
    monkeypatch.setenv('BYSSUS_PYTHON', str(says))
    for words in (['check', 'a b.chyp', ''], ['run', 'fact.chyp', '--', 'fact'], ['run', '--release', 'fact.chyp', 'x'], ['run', '.', 'x'], ['--help']):
        assert ask(*words)[:2] == (7, ''.join(f'({w})\n' for w in ['-m', 'byssus', *words]))


def test_a_box_may_get_its_def_later(ask, tmp_path):
    """`gen x.run` is the box `run`, until the file has a def for it."""
    (tmp_path / 'later.chyp').write_text('gen x.add : 2 -> 1\ndef before = x.add\ngen mul : 2 -> 1\ndef x.add = mul\n')
    assert ask('later.chyp', '-c', 'n.3 * n.4 ; before') == (0, 'n.12\n', '')


def test_work_is_done_once_and_always(ask):
    """Copying what a program gives does not run it again, and leaving it out still runs it."""
    line = 'def double = copy ; add\n' + 'n.1 ; ' + ' ; '.join(['double'] * 60) + '\n'
    assert ask(text=line)[1].endswith(f'n.{2 ** 60}\n')
    assert ask(text='n.3 ; stop ; del\n')[0] == 1
    assert ask(text='n.1 * (n.3 ; stop) ; id * del\n')[0] == 1


POWER = """import lib.supercompiler
gen n.1 : 0 -> 1
gen quote.pow.more : 0 -> 1
gen quote.pow.end : 0 -> 1
gen pow : 2 -> 1
def pow.end = del ; n.1
def pow.more = unpair ; copy * copy ; sw[0, 2, 1, 3] ; id * id * ((id * n.1 ; sub) * id ; pow) ; del * mul
def pow = cons ; copy ; (fst * quote.pow.more * quote.pow.end ; ite) * id ; run
"""


def test_the_supercompiler_runs_there(ask, tmp_path):
    """It asks for the programs of definitions with the box `body`, and gives a program of the kind `rec`."""
    (tmp_path / 'power.chyp').write_text(POWER)
    assert ask('power.chyp', '-c', '(quote.pow * n.3 ; smix) * n.5 ; run') == (0, 'n.125\n', '')
    assert 's.rec' in ask('run', 'power.chyp', 'smix', 'quote.pow', 'n.3')[1]


def test_no_process_goes_on_when_the_program_is_stopped(shell, tmp_path):
    """The answer is worked out in a process of its own, and `kill` or a time limit in another program only stop the one that waits for it."""
    (tmp_path / 'ever.chyp').write_text('gen run : 2 -> 1\ngen quote.on : 0 -> 1\ngen on : 1 -> 1\ndef on = quote.on * id ; run\n')
    for words in (['run', 'ever.chyp', 'on', 'n.1'], ['ever.chyp', '-c', 'n.1 ; on']):
        waits = subprocess.Popen([shell, *words], cwd=tmp_path, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        children = Path(f'/proc/{waits.pid}/task/{waits.pid}/children')
        end = time.time() + 20
        while not (found := children.read_text().split()) and time.time() < end:
            time.sleep(0.01)
        assert found and waits.poll() is None
        time.sleep(0.2)
        waits.kill()
        waits.wait()
        while any(state(p) not in ('gone', 'Z', 'X') for p in found) and time.time() < end:
            time.sleep(0.01)
        left = [p for p in found if state(p) not in ('gone', 'Z', 'X')]
        for p in left:
            os.kill(int(p), 9)
        assert not left


def state(process):
    """The letter that Linux has for what a process does now: Z has ended, and X is about to go."""
    try:
        return Path(f'/proc/{process}/stat').read_text().rsplit(')', 1)[1].split()[0]
    except (FileNotFoundError, ProcessLookupError):
        return 'gone'


PARTS = """gen n.0 : 0 -> 1
gen n.7 : 0 -> 1
gen copy : 1 -> 2
gen fst : 1 -> 1
gen snd : 1 -> 1
gen cons : 2 -> 1
gen two : 1 -> 2
def again = copy ; fst * snd ; cons
def two = copy ; fst * snd
def called = two ; cons
def inner = copy ; (fst ; again) * snd ; cons
let shared = copy ; fst * snd
gen run : 2 -> 1
gen quote.join : 0 -> 1
def join = cons
def one.for.two = quote.join * id ; run
def by.let = shared ; cons
"""


def test_the_parts_of_what_is_no_pair(ask, tmp_path):
    """fst and snd of a number or a symbol give 0, so the pair of both is a pair of zeros, and not what went in.
    A program with two inputs that gets a number takes them the same way."""
    (tmp_path / 'parts.chyp').write_text(PARTS)
    rt = Runtime(load(str(tmp_path / 'parts.chyp')))
    for name in ('again', 'called', 'inner', 'by.let', 'one.for.two'):
        for x, value in (('n.7', 7), ('n.0', 0), ('n.7 * n.0 ; cons', (7, 0)), ('n.0 * (n.7 * n.0 ; cons) ; cons', (0, (7, 0)))):
            assert ask('run', 'parts.chyp', name, x) == (0, show_value(rt.call(name, [value]), 10 ** 9) + '\n', '')
        assert ask('run', 'parts.chyp', name, 's.red')[1] == ask('run', 'parts.chyp', name, 'n.7')[1]


BITS = """gen wrap : 2 -> 1
gen shl : 2 -> 1
gen shr : 2 -> 1
gen peek : 2 -> 1
gen poke : 2 -> 1
gen stop : 1 -> 1
gen checked : 3 -> 1
gen copy : 1 -> 2
gen fst : 1 -> 1
gen snd : 1 -> 1
gen pairp : 1 -> 1
gen cons : 2 -> 1
gen ite : 3 -> 1
gen run : 2 -> 1
gen quote.halt : 0 -> 1
gen quote.go : 0 -> 1
gen quote.risky : 0 -> 1
gen quote.twice : 0 -> 1
def bits.wrap = wrap
def bits.shl = shl
def bits.shr = shr
def bits.peek = peek
def bits.poke = poke
def halt = stop
def go = snd
def risky = copy ; (fst ; copy ; (pairp * quote.go * quote.halt ; ite) * id ; run) * snd ; cons
def twice = quote.risky * (copy ; fst * snd) ; checked
def once.checked = quote.risky * id * id ; checked
def twice.checked = quote.twice * id * id ; checked
"""


def test_bits_and_memory_and_checked(ask, tmp_path):
    """The boxes that the interpreter of the library does not have. They are definitions in examples/shell/memory.chyp and machine.chyp."""
    (tmp_path / 'bits.chyp').write_text(BITS)
    rt = Runtime(load(str(tmp_path / 'bits.chyp')))
    pick = random.Random(5)

    def number():
        return pick.choice([0, 1, -1, 255, pick.randrange(-300, 300), pick.randrange(-2 ** 63, 2 ** 63), -2 ** pick.randrange(64)])

    def place():
        return pick.choice([(pick.randrange(-9, 30), pick.randrange(-1, 10)), (8 * pick.randrange(-1, 4), 8), 0])

    def memory():
        m = 0
        for _ in range(pick.randrange(6)):
            m = ((place(), number()), m)
        return m
    inputs = {'bits.wrap': lambda: (pick.choice([pick.randrange(-2, 70), 63, 64, 65536, 65537]), number()), 'bits.shl': lambda: (number(), pick.randrange(-3, 70)),
              'bits.shr': lambda: (number(), pick.randrange(-3, 70)), 'bits.peek': lambda: (place(), memory()), 'bits.poke': lambda: ((place(), number()), memory()),
              'once.checked': lambda: (pick.choice([number() // 4, (3, 4)]), (1, 2)), 'twice.checked': lambda: (pick.choice([number() // 4, (3, 4)]), 5)}
    for name, given in inputs.items():
        for _ in range(40):
            xs = given()
            want = rt.call(name, list(xs))
            code, out, err = ask('run', 'bits.chyp', name, *(show_value(x, 10 ** 9) for x in xs))
            if type(want) is int and not -2 ** 63 <= want < 2 ** 63:
                assert (code, err) == (1, 'a number does not fit in 64 bits\n')
            else:
                assert (code, out) == (0, show_value(want, 10 ** 9) + '\n'), (name, xs)


def test_checked_catches_only_stop(ask, tmp_path):
    (tmp_path / 'bits.chyp').write_text(BITS + 'gen mul : 2 -> 1\ngen quote.large : 0 -> 1\ndef large = copy ; fst * fst ; mul\n')
    assert ask('bits.chyp', '-c', 'quote.large * n.4294967296 * n.0 ; checked') == (1, '', 'a number does not fit in 64 bits\n')
    assert ask('bits.chyp', '-c', 'n.m123456789 ; halt') == (1, '', 'the program stopped with n.m123456789\n')


LONE = """gen run : 2 -> 1
gen copy : 1 -> 2
def go = run
def one = copy ; run
"""


def test_a_symbol_has_no_parts_in_a_program_from_data(ask, tmp_path):
    """A symbol is a pair inside the shell. An operation that gets one where it wants two inputs must not see that."""
    (tmp_path / 'lone.chyp').write_text(LONE)
    rt = Runtime(load(str(tmp_path / 'lone.chyp')))
    names = ['eq', 'lt', 'add', 'sub', 'mul', 'div', 'mod', 'ite', 'assoc', 'pev', 'comp', 'band', 'bor', 'bxor', 'wrap', 'shl', 'shr', 'peek', 'poke', 'dyn',
             'fst', 'snd', 'pairp']
    given = ['s.red', 's.op', 'quote.one ; snd', 'n.1 * s.red ; cons', 's.red * n.1 ; cons', 'n.0 * (s.red * s.red ; cons) ; cons', 's.red * s.red ; cons']
    for name in names:
        for x in given:
            program = f's.op * s.{name} ; cons'
            want = rt.call('go', [read_inputs(rt, w)[0] for w in (program, x)])
            assert ask('run', 'lone.chyp', 'go', program, x) == (0, show_value(want, 10 ** 9) + '\n', ''), (name, x)


def test_a_symbol_has_no_parts_for_a_program_of_the_supercompiler(ask, tmp_path):
    """The variables of such a program are at places in its input. A symbol has no such places, so they are 0."""
    (tmp_path / 'lone.chyp').write_text(LONE)
    rt = Runtime(load(str(tmp_path / 'lone.chyp')))
    pair = lambda a, b: f'({a} * {b} ; cons)'
    var = lambda k: pair('s.D', f'n.{k}')
    form = pair('s.P', pair(var(1), pair('s.P', pair(var(2), var(3)))))
    parts = pair(form, pair('n.0', form))                                             # it gives its three parts
    call = pair(pair('n.5', pair('s.call', pair('n.7', var(4)))), 'n.0')
    program = pair('s.rec', pair(pair(pair('n.7', parts), 'n.0'), pair(var(4), pair(call, var(5)))))
    for x in ['s.red', 'quote.one ; snd', 'n.1 * s.red ; cons', 's.red * n.1 ; cons', 'n.1 * (n.2 * s.red ; cons) ; cons', 'n.7']:
        want = rt.call('go', [read_inputs(rt, w)[0] for w in (program, x)])
        assert ask('run', 'lone.chyp', 'go', program, x) == (0, show_value(want, 10 ** 9) + '\n', ''), x


def test_a_call_of_something_that_is_no_name_gives_0(ask, tmp_path):
    (tmp_path / 'lone.chyp').write_text(LONE)
    for called in 's.call', 'n.3', 's.red', 'n.1 * n.2 ; cons':
        assert ask('run', 'lone.chyp', 'go', f's.call * ({called}) ; cons', 'n.5') == (0, 'n.0\n', ''), called


# ------------------------------------------------------------ byssus specialize, without Python
BASICS = HOME.parent / 'basics'
KNOWN = [('power.chyp', 'power', 'n.5'), ('power.chyp', 'power', 'n.13', '--runs'), ('power.chyp', 'power', 's.word', '--whole'),
         ('match.chyp', 'match', 's.a * (s.b * n.0 ; cons) ; cons'), ('match.chyp', 'match', 's.a * (s.a * (s.b * n.0 ; cons) ; cons) ; cons', '--whole'),
         ('match.chyp', 'match', 'n.1 * (s.add * n.0 ; cons) ; cons', '--runs'), ('ackermann.chyp', 'ack', 'n.2'), ('ackermann.chyp', 'ack', 'quote.ack', '--whole'),
         ('kept.chyp', 't', 'quote.sq'), ('kept.chyp', 'u', 'n.3')]                       # a program of the file stays in the result
KEPT = 'import lib.run\ngen quote.sq : 0 -> 1\ngen n.3 : 0 -> 1\ndef sq = copy ; mul\ndef t = eq\ndef u = add * quote.sq ; sw ; eq\n'


@pytest.fixture
def two(tmp_path):
    """The same program directory twice: one for Python, one for the native program."""
    for side in 'python', 'native':
        shutil.copytree(BASICS, tmp_path / side, ignore=shutil.ignore_patterns('build', '*.py'))
        for extra in 'bits.chyp', 'laws.chyp':                                    # `specialize` copies them if they are not there
            (tmp_path / side / 'lib' / extra).unlink(missing_ok=True)
        (tmp_path / side / 'kept.chyp').write_text(KEPT)
    return tmp_path / 'python', tmp_path / 'native'


def native(shell, folder, *words):
    """The program as somebody without Python has it."""
    r = subprocess.run([shell, 'specialize', *words], cwd=folder, capture_output=True, text=True, timeout=100, env={'PATH': '/nowhere', 'BYSSUS_PYTHON': '/nowhere/python'})
    return r.returncode, r.stdout, r.stderr


@pytest.mark.parametrize('words', KNOWN, ids=' '.join)
def test_specialize_writes_the_same_file_as_python(shell, two, monkeypatch, words):
    here, there = two
    monkeypatch.chdir(here)
    assert main(['specialize', *words, '--as', 'made', '--no-proof']) == 0
    (there / 'made_proof.chyp').write_text('# Made by byssus specialize.\n')                # it was about the version before
    code, out, err = native(shell, there, *words, '--as', 'made', '--no-proof')
    assert (code, err) == (0, '') and out.startswith('wrote made.chyp: ')
    assert (there / 'made.chyp').read_text() == (here / 'made.chyp').read_text()
    assert not (there / 'made_proof.chyp').exists()
    assert (there / 'lib' / 'bits.chyp').exists() and (there / 'lib' / 'laws.chyp').exists()


REFUSED = [('power.chyp', 'nope', 'n.5', '--as', 'made'), ('power.chyp', 'power', 'n.5', '--as', 'q-r'), ('power.chyp', 'power', 'n.5', '--as', '2q'),
           ('power.chyp', 'power', 'n.5', '--as', 'match'), ('ackermann.chyp', 'ack', 'n.5', '--as', 'ack'), ('match.chyp', 'match', 'n.5', '--as', 'here')]


@pytest.mark.parametrize('words', REFUSED, ids=' '.join)
def test_specialize_refuses_what_python_refuses(shell, two, monkeypatch, capfd, words):
    here, there = two
    monkeypatch.chdir(here)
    before = {p: p.read_bytes() for p in there.rglob('*.chyp')}
    assert main(['specialize', *words, '--no-proof']) == 1
    want = capfd.readouterr().err.replace(f'{here}/', '')                         # Python writes the whole path of the new file
    assert native(shell, there, *words, '--no-proof') == (1, '', want)
    assert {p: p.read_bytes() for p in there.rglob('*.chyp')} == before


@pytest.mark.parametrize('words', [('power', 'id'), ('power', '5'), ('power', '(n.1'), ('power', 'n.1', 'n.2', 'n.3'), ('power', 'quote.nobody'), ('power', 'fst')], ids=' '.join)
def test_specialize_refuses_inputs_that_are_none(shell, two, words):
    there = two[1]
    code, out, err = native(shell, there, 'power.chyp', *words, '--as', 'made', '--no-proof')
    assert (code, out) == (1, '') and err and not (there / 'made.chyp').exists()


@pytest.mark.parametrize('words', KNOWN, ids=' '.join)
def test_specialize_writes_the_same_proof_as_python(shell, two, monkeypatch, capfd, words):
    here, there = two
    monkeypatch.chdir(here)
    main(['specialize', *words, '--as', 'made', '--no-check'])
    said = [line for line in capfd.readouterr().out.split('\n') if line.startswith('NOT PROVED')]
    want = 2 if said else 0                                                        # Python also runs the program then, and that may go wrong
    code, out, err = native(shell, there, *words, '--as', 'made', '--no-check')
    assert (code, err) == (want, '') and out.startswith('wrote made.chyp: ') and [line for line in out.split('\n') if line.startswith('NOT PROVED')] == said
    assert (there / 'made.chyp').read_text() == (here / 'made.chyp').read_text()
    assert (there / 'made_proof.chyp').exists() == (want == 0)
    if want == 0:
        assert (there / 'made_proof.chyp').read_text() == (here / 'made_proof.chyp').read_text()


def test_specialize_says_why_there_is_no_proof(shell, two):
    there = two[1]
    (there / 'made_proof.chyp').write_text('# Made by byssus specialize.\n')                # it was about the version before
    code, out, err = native(shell, there, 'power.chyp', 'power', 'n.13', '--whole', '--as', 'made', '--no-check')
    assert (code, err) == (2, '') and 'NOT PROVED: the two sides end up different\n' in out
    assert (there / 'made.chyp').exists() and not (there / 'made_proof.chyp').exists()


def test_specialize_checks_the_proof_if_python_is_there(shell, two, tmp_path):
    there = two[1]
    words = ('power.chyp', 'power', 'n.5', '--as', 'made')
    code, out, err = native(shell, there, *words, '--no-check')
    assert (code, err) == (0, '') and 'nobody checked them yet. byssus check made_proof.chyp' in out
    code, out, err = native(shell, there, *words)                                  # without Python it checks the proof itself
    assert (code, err) == (0, '') and 'every step holds in 6 proofs' in out and 'nobody' not in out
    proof = (there / 'made_proof.chyp').read_text()
    python = tmp_path / 'started.sh'
    python.write_text(f'#!/bin/sh\nexec {sys.executable} "$@"\n')
    python.chmod(0o755)
    r = subprocess.run([shell, 'specialize', *words], cwd=there, capture_output=True, text=True, timeout=100,
                       env={**os.environ, 'BYSSUS_PYTHON': str(python), 'PYTHONPATH': str(Path(__file__).parents[1])})
    assert r.returncode == 0 and 'checked: ' in r.stdout and (there / 'made_proof.chyp').read_text() == proof, r.stderr


# ---------------------------------------------------------------- `check` without Python

@pytest.fixture(scope='module')
def proof(shell, tmp_path_factory):
    folder = tmp_path_factory.mktemp('check')
    shutil.copytree(BASICS, folder / 'basics', ignore=shutil.ignore_patterns('build', '*.py'))
    code, out, err = native(shell, folder / 'basics', 'power.chyp', 'power', 'n.5', '--as', 'made', '--no-check')
    assert (code, err) == (0, ''), out
    return folder / 'basics', (folder / 'basics/made_proof.chyp').read_text()


def native_check(shell, folder, name):
    r = subprocess.run([shell, 'check', name], cwd=folder, capture_output=True, text=True, timeout=100, env={'PATH': '/nowhere', 'BYSSUS_PYTHON': '/nowhere/python'})
    return r.returncode, r.stdout, r.stderr


def broken(proof, change):
    folder, text = proof
    new = change(text)
    assert new != text
    (folder / 'broken_proof.chyp').write_text(new)
    (folder / 'broken.chyp').write_text((folder / 'made.chyp').read_text())
    return folder


HOLDS = 'every definition in made.chyp has its theorem\nchecked: every step holds in 6 proofs and the rules that this file only states passed their tests\n'
ONLY_IF = 'only if these rules hold which were tried on examples and are not proved:'


def test_check_needs_no_python(shell, proof):
    assert native_check(shell, proof[0], 'made_proof.chyp') == (0, HOLDS, '')


def test_check_finds_a_step_that_is_left_out(shell, proof):
    folder = broken(proof, lambda t: t.replace('  = power.step by run_quote_power.step\n', '', 1))
    code, out, err = native_check(shell, folder, 'broken_proof.chyp')
    assert code == 1 and 'does not hold' in out + err


def test_check_finds_a_name_that_is_not_there(shell, proof):
    folder = broken(proof, lambda t: t.replace(' ; mul by', ' ; mull by', 1))
    code, out, err = native_check(shell, folder, 'broken_proof.chyp')
    assert code == 1 and 'broken_proof.chyp:' in out + err


@pytest.mark.parametrize('rule, says', [
    ('n.5 * n.2 ; add = n.6', 'is false'),
    ('n.5 = n.6', 'has a meaning already'),
    ('endless ; del = del', 'not known to end'),
    ('sub = sw ; sub', 'is false'),
    ('nothing ; nothing = nothing', 'could not be tried')], ids=['a sum', 'a constant', 'an endless program', 'an order', 'a box without a meaning'])
def test_check_finds_a_rule_that_is_wrong(shell, proof, rule, says):
    boxes = 'gen n.6 : 0 -> 1\ngen nothing : 1 -> 1\ngen endless : 1 -> 1\ndef endless = copy ; add ; endless\n'
    folder = broken(proof, lambda t: t.replace('\nrule ', f'\n{boxes}rule wrong : {rule}\nrule ', 1))
    code, out, err = native_check(shell, folder, 'broken_proof.chyp')
    assert code == 1 and says in out + err


@pytest.mark.parametrize('file', sorted((Path(__file__).parent / 'zero_is_one').glob('*.chyp')), ids=lambda f: f.stem)
def test_check_refuses_what_the_part_in_python_refuses(shell, tmp_path, file):
    """The files of test_trust.py that prove 0 = 1, or state a rule from which that follows. As there, a rule that no trial can show to be wrong is named."""
    shutil.copy(file, tmp_path)
    code, out, err = native_check(shell, tmp_path, file.name)
    if int(file.stem.split('-')[0]) in range(37, 41):
        assert code == 0 and re.search(ONLY_IF + r'.* r\b', out), out + err
    else:
        assert code == 1 and ('the rule ' in out + err or 'a proof uses ' in out + err)


def test_check_names_the_rules_that_were_only_tried(shell, tmp_path):
    """Those that a proof rests on, as Python does. What an `ite` takes is known by its form, and a rule without inputs was tried on all there is."""
    (tmp_path / 'a.chyp').write_text("""import lib.laws
gen n.7 : 0 -> 1
gen n.14 : 0 -> 1
rule unused : add = sw ; add
rule turned : mul = sw ; mul
rule yes : n.7 * id * id ; ite = id * del
rule twice : n.7 * n.7 ; add = n.14
rewrite one : mul = sw ; mul by turned
rewrite two : n.7 * n.7 * id ; id * id * copy ; id * mul * id ; ite = n.7 * id ; mul by simp(+nodefs, yes, copy_del_r)
rewrite three : n.7 * n.7 ; add = n.14 by twice
""")
    code, out, err = native_check(shell, tmp_path, 'a.chyp')
    assert code == 0 and ONLY_IF + ' turned\n' in out, out + err


def test_check_takes_no_law_of_the_library_about_other_definitions(shell, tmp_path):
    from test_trust import other_library
    file = other_library(tmp_path / 'program')
    code, out, err = native_check(shell, file.parent, file.name)
    assert code == 1 and 'another' in out + err


@pytest.mark.parametrize('rule, says', [
    ('id * n.123456789 ; eq ; copy ; add = del ; n.0', 'is false'),                         # the number in the rule
    ('is.big = del ; n.0', 'is false'),                                                     # and the one in a definition
    ('ite * id ; run = id * id * id * copy ; id * id * sw * id ; id * run * run ; ite', 'on one side only'),
    ('copy ; (endless ; del) * id = id', 'not known to end')])
def test_check_finds_what_only_some_inputs_show(shell, tmp_path, rule, says):
    boxes = ('gen n.123456789 : 0 -> 1\ngen endless : 1 -> 1\ndef endless = copy ; add ; endless\n'
             'def is.big = id * n.123456789 ; eq ; copy ; add\n')
    (tmp_path / 'a.chyp').write_text(f'import lib.laws\n{boxes}rule wrong : {rule}\n')
    code, out, err = native_check(shell, tmp_path, 'a.chyp')
    assert code == 1 and says in out + err


def test_check_takes_a_rule_that_both_sides_run(shell, tmp_path):
    (tmp_path / 'a.chyp').write_text('import lib.laws\nrule late : copy * id ; id * sw ; run * id ; cons = copy * id ; id * sw ; run * id ; copy * id ; id * del * id ; cons\n'
                                     'rule order : run * run ; sw = sw[2, 3, 0, 1] ; run * run\n')
    code, out, err = native_check(shell, tmp_path, 'a.chyp')
    assert code == 0, out + err


def test_check_knows_a_file_of_byssus_by_what_it_says(shell, proof, tmp_path):
    """The program carries what a proof says, without its steps. So steps may differ, and what is proved may not."""
    folder, _ = proof
    shutil.copytree(folder, tmp_path / 'm')
    file = tmp_path / 'm/lib/category/products/comonoid.chyp'
    text = file.read_text()
    step = '  = copy ; copy * id by -copy_assoc\n'
    assert step in text
    file.write_text(text.replace(step, f'# a remark\n\n{step}  = copy ; copy * id ; id * id * id by copy_assoc\n'))
    assert native_check(shell, tmp_path / 'm', 'made_proof.chyp') == (0, HOLDS, '')
    file.write_text(text + '\nrule one_more : copy = copy\n')
    code, out, err = native_check(shell, tmp_path / 'm', 'made_proof.chyp')
    assert code == 1 and 'of another file' in out + err


def test_check_only_believes_rules_that_come_with_byssus(shell, proof):
    theorem = 'theorem wrong : n.5 * n.2 ; add = n.6\nproof\n  rewrite LHS\n    = n.6 by five_and_two\nqed\n'
    folder = broken(proof, lambda t: t.replace('import lib.laws', 'import lib.laws\nimport mine', 1) + theorem)
    (folder / 'mine.chyp').write_text('gen n.5 : 0 -> 1\ngen n.2 : 0 -> 1\ngen n.6 : 0 -> 1\ngen add : 2 -> 1\nrule five_and_two : n.5 * n.2 ; add = n.6\n')
    code, out, err = native_check(shell, folder, 'broken_proof.chyp')
    assert code == 1 and 'of another file' in out + err
