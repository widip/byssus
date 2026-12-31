"""Programs whose result is erased still run, unless they are known to end."""
import shutil
import sys
import subprocess

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import RunError, Runtime, deeply
from byssus.specialize import PRELUDE

# `hits` counts down to 0, so below 0 it never ends. Nothing here knows that `hits` ends for some numbers.
TEXT = """import lib.run
import lib.process
gen hits : 1 -> 1
gen quote.hits : 0 -> 1
gen quote.hits.on : 0 -> 1
gen quote.hits.end : 0 -> 1
def hits.on = id * n.1 ; sub ; hits
def hits.end = id
def hits = copy ; (id * quote.hits.on * quote.hits.end ; ite) * id ; run
gen ends : 1 -> 1
gen quote.ends.on : 0 -> 1
def ends.on = id * n.1 ; sub ; ends
def ends = copy ; ((n.1 * id ; lt) * quote.ends.on * quote.hits.end ; ite) * id ; run
gen itself : 1 -> 1
def itself = id * n.1 ; add ; itself
"""
ERASED = {
    'del': 'copy ; id * hits ; id * del',
    'fst': 'copy ; id * hits ; cons ; fst',
    'run': 'copy ; id * (quote.hits * id ; run) ; id * del',
    'chosen': 'copy ; id * (copy ; (id * quote.hits * quote.hits.end ; ite) * id ; run) ; id * del',
    'last': 'copy ; hits * hits.end ; del * id',
    'inside': 'copy ; id * (hits ; id * n.1 ; add) ; id * del',
}


@pytest.fixture
def write(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')

    def put(text):
        (tmp_path / 'prog.chyp').write_text(TEXT + text)
        return tmp_path / 'prog.chyp'
    return put


@pytest.mark.parametrize('body', ERASED.values(), ids=ERASED)
def test_run(write, body):
    p = load(str(write(f'def f = {body}\n')))
    assert not p.errors
    runs = set()

    def look(frame, event, arg):                            # the values of the variables while the program runs, line by line
        if frame.f_code.co_filename.startswith('<chyp ') and frame.f_code.co_name == '_f':
            for v in frame.f_locals.values():
                while type(v) is tuple:
                    runs.add(v[0])
                    v = v[1]
                runs.add(v)
            return look
    rt = Runtime(p)
    old = sys.gettrace()
    sys.settrace(look)
    try:
        assert rt.call('f', [5]) == 5
    finally:
        sys.settrace(old)
    assert set(range(1, 6)) <= {v for v in runs if type(v) is int}


def test_what_is_known_to_end_does_not_run(write):
    p = load(str(write('def f = copy ; id * ends ; id * del\n')))
    assert p.stays == {} and p.codes['f'] == ('id', 0)


def test_it_never_ends(write):
    """A recursion that is not the last step uses the stack, so it stops there."""
    p = load(str(write('gen deep : 1 -> 1\ndef deep = deep ; id * n.1 ; add\ndef f = copy ; id * deep ; id * del\n')))
    with pytest.raises(RunError):
        deeply(lambda: Runtime(p).call('f', [5]), depth=3000)


@pytest.mark.parametrize('body', ERASED.values(), ids=ERASED)
def test_compile(write, body):
    path = write(f'def main = one.argument ; ({body}) * id ; print\n')
    assert main(['compile', str(path)]) in (0, None)
    program = str(path.parent / 'build' / 'prog')
    assert subprocess.run([program, '5'], capture_output=True, timeout=10).stdout == b'5\n'
    with pytest.raises(subprocess.TimeoutExpired) as late:
        subprocess.run([program, '-5'], capture_output=True, timeout=1)
    assert not late.value.stdout


@pytest.mark.parametrize('body, stays', [
    ('add ; copy ; id * hits ; id * del', True),
    ('copy * id ; id * add ; id * hits ; cons ; fst', True),
    ('id * (copy ; copy * copy) ; id * id * (id * n.2 ; mul ; hits) * hits * (copy ; hits * id ; add ; hits) ; id * id * del * del * del ; add', True),
    ('copy * (copy ; id * copy) ; id * (add ; id * quote.hits * quote.ends ; ite) * id * id ; id * run * del ; id * del', True),
    ('copy * id ; id * add ; id * ends ; cons ; fst', False),
])
def test_specialize(write, body, stays, monkeypatch):
    """The proof does not say that erasing it is the same as leaving it out."""
    path = write(f'gen quote.ends : 0 -> 1\ndef f = {body}\n')
    monkeypatch.chdir(path.parent)
    assert main(['specialize', str(path), 'f', 'n.3', '--as', 'made']) in (0, None)
    made = load(str(path.parent / 'made.chyp'))
    assert bool(made.stays) is stays
    assert check_file(str(path.parent / 'made_proof.chyp')).ok
    assert Runtime(made).call('made', [4]) == Runtime(load(str(path))).call('f', [3, 4])


def test_a_loop_that_would_leave_a_program_out(tmp_path, capsys, monkeypatch):
    """The choice inside is known to be the second one, and the first runs a program. A loop would erase it, so `compile` keeps the recursion."""
    (tmp_path / 'f.chyp').write_text('''import lib.process
gen quote.one : 0 -> 1
gen quote.two : 0 -> 1
gen quote.f.end : 0 -> 1
gen quote.f.on : 0 -> 1
gen f : 1 -> 1
def one = del ; n.1
def two = del ; n.2
def f.end = snd
def f.on = copy ; ((copy ; (fst ; id * n.1 ; sub) * (copy ; copy * id ; (del ; n.3 * n.2 ; eq) * (copy ; (fst * quote.one * quote.two ; ite) * id ; run) * snd ; ite) ; cons) ; f) * fst ; mul
def f = copy ; ((fst ; n.0 * id ; lt) * quote.f.on * quote.f.end ; ite) * id ; run
def main = two.arguments ; cons * id ; f * id ; print
''')
    (tmp_path / 'lib').symlink_to(PRELUDE)
    monkeypatch.chdir(tmp_path)
    assert main(['compile', 'f.chyp']) == 0, capsys.readouterr().out
    assert 'cannot be made a loop' in capsys.readouterr().out
    assert subprocess.run(['build/f', '4', '10'], capture_output=True, text=True).stdout == '240\n'
