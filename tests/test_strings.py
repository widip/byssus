"""Lists and strings, list.chyp and string.chyp: the same answers as Python's own strings, in the runtime and in a native program."""
import random
import shutil
import subprocess

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from test_native import needs_tools

BOXES = {                                        # name -> chyp, and Python, for the strings a, b and c
    'join': ('id * id * del ; list.join', lambda a, b, c: a + b),
    'same': ('id * id * del ; eq', lambda a, b, c: int(a == b)),
    'before': ('id * id * del ; string.before', lambda a, b, c: int(a < b)),
    'size': ('id * del * del ; list.size', lambda a, b, c: len(a)),
    'turned': ('id * del * del ; list.turn', lambda a, b, c: a[::-1]),
    'starts': ('id * id * del ; string.starts', lambda a, b, c: int(a.startswith(b))),
    'ends': ('id * id * del ; string.ends', lambda a, b, c: int(a.endswith(b))),
    'find': ('id * id * del ; string.find', lambda a, b, c: a.find(b)),
    'has': ('id * id * del ; string.has', lambda a, b, c: int(b in a)),
    'split': ('id * id * del ; string.split', lambda a, b, c: a.split(b) if b else [a]),
    'replace': ('string.replace', lambda a, b, c: a.replace(b, c) if b else a),
    'merge': ('id * copy * id ; sw[0, 1, 3, 2] ; (id * (id * (id * n.0 ; cons) ; cons) ; cons ; list.turn) * id ; string.merge',
              lambda a, b, c: b.join([c, b, a])),
    'lines': ('id * del * del ; string.lines', lambda a, b, c: a.removesuffix(b'\n').split(b'\n') if a else []),
    'words': ('id * del * del ; string.words', lambda a, b, c: bytes(32 if x < 33 else x for x in a).split()),
    'trim': ('id * del * del ; string.trim', lambda a, b, c: a.strip(bytes(range(33)))),
    'upper': ('id * del * del ; string.upper', lambda a, b, c: a.upper()),
    'lower': ('id * del * del ; string.lower', lambda a, b, c: a.lower()),
    'part': ('id * list.size * list.size ; string.part', lambda a, b, c: a[len(b):][:len(c)]),
    'sort': ('id * (id * (id * n.0 ; cons) ; cons) ; cons ; string.sort', lambda a, b, c: sorted([a, b, c])),
    'at': ('id * list.size * del ; list.at', lambda a, b, c: a[len(b)] if len(b) < len(a) else 0),
    'number': ('id * del * del ; string.number', lambda a, b, c: number(a)),
    'shown': ('list.size * list.size * del ; (id * n.7 ; mul) * id ; sub ; string.show', lambda a, b, c: b'%d' % (7 * len(a) - len(b))),
    'kept': ('id * list.size * del ; sw ; (quote.above * id ; pev) * id ; list.keep', lambda a, b, c: [x for x in a if x > len(b)]),
    'sum': ('id * list.size * del ; quote.plus * sw ; list.fold', lambda a, b, c: len(b) + sum(a)),
}


def number(a):
    digits = a.removeprefix(b'-')
    return (1, int(a)) if digits and all(48 <= x < 58 for x in digits) else 0


def source():
    lines = ['import lib.app', 'gen n.7 : 0 -> 1', 'gen quote.a.line : 0 -> 1', 'gen quote.above : 0 -> 1', 'gen quote.plus : 0 -> 1',
             'def above = unpair ; lt', 'def plus = unpair ; add', 'def a.line = unpair ; write.value ; n.10 * id ; write.char',
             'let a = fst', 'let b = snd ; fst', 'let c = snd ; snd ; fst', 'def abc = copy ; id * copy ; a * b * c']
    for n, (chyp, _) in BOXES.items():
        lines.append(f'def try.{n} = abc ; {chyp}')
    every = 'n.0'
    for n in reversed(BOXES):
        every = f'(copy ; try.{n} * {every} ; cons)' if every != 'n.0' else f'(try.{n} ; id * n.0 ; cons)'
    return '\n'.join([*lines, f'def every = {every}',
                      'def main = app.arguments ; every * id ; quote.a.line * id * id ; list.each ; n.0 * id ; cons', ''])


def there(x):
    """What Chyp has for a value of Python."""
    if isinstance(x, (bytes, list)):
        out = 0
        for y in reversed(x):
            out = (there(y), out)
        return out
    return x


def shown(v):
    """As print.value writes it."""
    if not isinstance(v, tuple):
        return str(v)
    parts = []
    while isinstance(v, tuple):
        parts.append(shown(v[0]))
        v = v[1]
    return '(' + ' '.join(parts) + (f' . {v})' if v != 0 else ')')


def samples(n, seed=5):
    rng = random.Random(seed)
    for _ in range(n):
        letters = rng.choice([b'ab', b'a,b', b' \nx', b'-019', b'AZaz@[`{', bytes(range(1, 256))])
        yield [bytes(rng.choice(letters) for _ in range(rng.randint(0, most))) for most in (12, rng.choice([1, 2, 4]), 3)]


@pytest.fixture(scope='module')
def program(tmp_path_factory):
    folder = tmp_path_factory.mktemp('strings')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'strings.chyp').write_text(source())
    return folder / 'strings.chyp'


def test_as_python(program):
    rt = Runtime(load(str(program)))
    for abc in samples(300):
        for n, (_, python) in BOXES.items():
            assert rt.call('try.' + n, [there(abc)]) == there(python(*abc)), (n, abc)


@needs_tools
def test_native(program, monkeypatch):
    monkeypatch.chdir(program.parent)
    assert main(['compile', 'strings.chyp']) == 0
    for abc in [*samples(200, 6), [b'9223372036854775807', b'', b''], [b'-9223372036854775808', b'', b'']]:
        out = subprocess.run(['build/strings', *abc], capture_output=True, timeout=20)
        assert out.returncode == 0, (abc, out.stderr)
        for (n, (_, python)), line in zip(BOXES.items(), out.stdout.decode().splitlines(), strict=True):
            assert line == shown(there(python(*abc))), (n, abc)


def test_symbols(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 's.chyp').write_text('import lib.string\ngen s.good_day.x : 0 -> 1\n'
                                     'def letters = s.good_day.x ; string.of\ndef text = s.good_day.x ; string.text\n')
    rt = Runtime(load(str(tmp_path / 's.chyp')))
    assert rt.call('letters', []) == there(b'good_day.x') and rt.call('text', []) == there(b'good day.x')


def test_what_the_proofs_say(tmp_path):
    """Laws of lists, run on random lists. Lists that do not end in 0 are among them."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    # both files at once: lists and induction must not use the same name for different boxes
    (tmp_path / 'a.chyp').write_text('''import lib.category.numbers.induction
import lib.string
def left = copy ; id * copy ; fst * (snd ; fst) * (snd ; snd) ; list.join * id ; list.join
def right = copy ; id * copy ; fst * (snd ; fst) * (snd ; snd) ; id * list.join ; list.join
def twice = list.turn ; list.turn
def back = copy ; fst * snd ; id * copy ; string.split * id ; string.merge
''')
    p = load(str(tmp_path / 'a.chyp'))
    assert not p.state.errors
    rt = Runtime(p)
    rng = random.Random(7)

    def some(end, most=9):
        x = end
        for _ in range(rng.randrange(most)):
            x = (rng.choice((97, 97, 98)), x)
        return x

    def with_end(x, end):
        return (x[0], with_end(x[1], end)) if type(x) is tuple else end
    for _ in range(500):
        x, y, z = some(0), some(rng.choice((0, 5)), 4), some(0)
        assert rt.call('left', [(x, (y, z))]) == rt.call('right', [(x, (y, z))])
        assert rt.call('back', [(x, y)]) == rt.call('twice', [x]) == x
        assert rt.call('twice', [with_end(x, 5)]) == x
