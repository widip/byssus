"""Where a number can never fit in 64 bits, a compiled program goes straight to the error: what comes after is not in it, and
what comes before stays, in the same order."""
import itertools
import re
import shutil
import subprocess
from functools import partial

import pytest

from byssus.backed import as_list, backend
from byssus.cli import PRELUDE
from byssus.runtime import deeply
from byssus.x86 import build, holding, write
from byssus.x86.build import compile_program
from byssus.x86.moves import NEVER, never, rest
from byssus.x86.readback import Differs, read_back
from edges import TOP

ERROR = 'a number does not fit in 64 bits\n'
HEAD = """import lib.process
import lib.io
gen n.9223372036854775807 : 0 -> 1
gen n.m9223372036854775808 : 0 -> 1
gen n.9223372036854774807 : 0 -> 1
gen n.1 : 0 -> 1
gen n.2 : 0 -> 1
gen n.7 : 0 -> 1
gen n.1000 : 0 -> 1
gen s.before : 0 -> 1
gen s.after : 0 -> 1
gen quote.bad : 0 -> 1
gen quote.good : 0 -> 1
gen quote.down : 0 -> 1
gen quote.done : 0 -> 1
def bad = del ; n.m9223372036854775808 * n.1 ; sub
def good = id * n.2 ; mul
def rest.and.more = id * n.1000 ; mod ; id * n.1 ; add ; id * n.9223372036854775807 ; add
def always = copy ; id * rest.and.more ; add
def done = del ; n.9223372036854775807 * n.2 ; mul
def loop = copy ; ((id * n.1 ; lt) * quote.done * quote.down ; ite) * id ; run
def down = id * n.1 ; sub ; loop
"""


@pytest.fixture
def made(tmp_path, monkeypatch):
    """Compile a main -> its text, a way to run it, and the compiler."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    seen = []
    real = build.translated
    monkeypatch.setattr(build, 'translated', lambda *a, **k: seen.append(real(*a, **k)) or seen[-1])

    def compiled(main):
        path = tmp_path / 'it.chyp'
        path.write_text(HEAD + main + '\n')
        compile_program(str(path))

        def run(*args, out=subprocess.PIPE):
            r = subprocess.run([path.parent / 'build' / 'it', *map(str, args)], stdout=out, stderr=subprocess.PIPE, text=True, timeout=30)
            return r.stdout, r.stderr, r.returncode
        return (path.parent / 'build' / 'it.s').read_text(), run, seen[-1]
    return compiled


def count(text):
    return len(re.findall(r'(?m)^\t[a-z]', text))


@pytest.mark.parametrize('sum_', ['n.9223372036854775807 * n.1 ; add', 'n.m9223372036854775808 * n.1 ; sub', 'n.m9223372036854775808 * n.2 ; mul'])
def test_only_the_error_is_left(made, capsys, sum_):
    text, run, _ = made(f'def main = no.arguments ; ({sum_}) * id ; print')
    assert run() == ('', ERROR, 1)
    assert count(text) < 20 and 'show' not in text and '\tjo\t' not in text
    assert re.search(r'\nenter:\n(\n|#.*\n|\.L\w+:\n)*\tmovq\t\$3, %rdx\n\tret\n', text)
    assert len(re.findall(r'\.ascii', text)) == 1
    assert 'never fits in 64 bits, so the program always stops' in capsys.readouterr().out


def test_only_the_range_says_so(made):
    text, run, _ = made('def main = one.argument ; rest.and.more * id ; print')
    assert 'show' not in text and 'call\tmod.rest' not in text
    assert run(5) == run(-5) == run(0) == ('', ERROR, 1)
    assert run('x') == ('', 'an argument is not a whole number\n', 1) and run()[1].startswith('this program takes another')


def test_one_less_still_fits(made):
    """From 1 to 1000, and 9223372036854774807 more: the greatest number that fits is one of them."""
    text, run, _ = made('def main = one.argument ; (id * n.1000 ; mod ; id * n.1 ; add ; id * n.9223372036854774807 ; add) * id ; print')
    assert run(999) == (f'{TOP - 1}\n', '', 0) and 'show' in text
    text, run, _ = made('def main = one.argument ; (id * n.1000 ; mod ; id * n.9223372036854775807 ; add) * id ; print')
    assert run(0) == (f'{TOP - 1}\n', '', 0) and run(1) == ('', ERROR, 1)


def test_what_comes_before_stays(made):
    _, run, _ = made('def main = one.argument ; id * (s.before * id ; put.text) ; copy * id ; id * put.number ; id * (s.after * id ; put.text) ; always * id ; print')
    assert run(7) == ('before\n7\nafter\n', ERROR, 1)
    assert run('x') == ('', 'an argument is not a whole number\n', 1)
    with open('/dev/full', 'w') as full:
        assert run(7, out=full) == (None, 'the output cannot be written\n', 1)


def test_one_side_of_a_test(made):
    _, run, _ = made('def main = one.argument ; (copy ; ((id * n.7 ; lt) * quote.bad * quote.good ; ite) * id ; run) * id ; print')
    assert run(3) == ('', ERROR, 1) and run(7) == ('14\n', '', 0)


def test_after_a_loop(made):
    text, run, _ = made('def main = one.argument ; id * (s.before * id ; put.text) ; loop * id ; print')
    assert run(1000) == ('before\n', ERROR, 1) and 'show' not in text


def test_a_number_that_nobody_uses(made):
    """The law of `del`: it does not have to be worked out, so there is no error."""
    _, run, _ = made('def main = one.argument ; copy * id ; (rest.and.more ; del) * id * id ; print')
    assert run(5) == ('5\n', '', 0)


def test_more_numbers_than_registers(made, monkeypatch):
    """A function that keeps some on the stack is looked at a second time, after the functions that are only called behind the error are gone."""
    def item(i):
        return 'snd ; ' * i + ('fst' if i < 12 else 'id')

    def tree(parts):
        return parts[0] if len(parts) == 1 else f'copy ; ({parts[0]}) * ({tree(parts[1:])}) ; cons'
    mixed = [f'copy ; ({item(i % 12 + 1)}) * ({item((i + 4) % 12 + 1)}) ; bxor' for i in range(1, 13)]
    text = f"""gen n.0 : 0 -> 1
gen quote.turn : 0 -> 1
gen quote.end : 0 -> 1
gen quote.deep : 0 -> 1
gen quote.flat : 0 -> 1
def slow = copy ; ((id * n.1 ; lt) * quote.flat * quote.deep ; ite) * id ; run
def flat = id
def deep = copy ; (id * n.1 ; sub ; slow) * id ; add
def turns = copy ; ((fst ; id * n.1 ; lt) * quote.end * quote.turn ; ite) * id ; run
def end = {item(12)} ; bad ; slow
def turn = {tree(['fst ; id * n.1 ; sub', *mixed])} ; turns
def main = one.argument ; ({tree(['id'] + [f'id * n.{n} ; mul' for n in (1, 2, 7, 1000) * 3])} ; turns) * id ; print"""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)         # quicker, and this is about another part
    text, run, _ = made(text)
    assert '\nslow:' not in text and '(%rsp)' in text
    assert run(5) == ('', ERROR, 1)


@pytest.mark.parametrize('sum_, stop', [('del ; n.9223372036854775807 * n.2 ; mul', '\tmovq\t$3, %rdx\n\tret\n'),
                                        ('always', '\tcall\talways\n\tret\n')])
def test_what_the_reader_refuses(made, sum_, stop):
    text, _, c = made(f'def main = one.argument ; id * (s.before * id ; put.text) ; ({sum_}) * id ; print')

    def read(text):
        return deeply(partial(read_back, c, text))
    assert read(text).short
    start = text.index('\nenter:')
    writes = re.compile(r'\tcall\twrite\.linux\n(\tpopq\t.*\n)?\tcmpq\t\$0, %rdx\n\tjne\t\S+\n')
    at = text.index(stop, writes.search(text, start).end())
    # another reason, and an answer in place of the error
    for wrong in ('\tmovq\t$8, %rdx\n\tret\n', '\tmovq\t$0, %rax\n\tmovq\t$0, %rdx\n\tret\n'):
        with pytest.raises(Differs):
            read(text[:at] + stop.removesuffix('\tret\n') + wrong + text[at + len(stop):])
    with pytest.raises(Differs, match='stops before'):         # without what is written before
        read(text[:start] + writes.sub(r'\1', text[start:], count=1))


def test_a_compiler_that_stops_too_often_is_noticed(made, monkeypatch):
    monkeypatch.setattr(holding, 'too_big', lambda *a: 1)
    with pytest.raises(Exception, match='does not do what its diagrams say'):
        made('def main = one.argument ; (id * n.9223372036854775807 ; add) * id ; print')


def test_a_function_that_comes_back_is_noticed(made, monkeypatch):
    """The caller takes for granted that a function never gives an answer."""
    monkeypatch.setattr(write.Writer, 'comes_back', lambda self: False)
    with pytest.raises(Exception, match='may give an answer'):
        made('gen quote.next : 0 -> 1\ngen quote.same : 0 -> 1\ngen quote.less : 0 -> 1\ndef other = copy ; ((id * n.7 ; lt) * quote.bad * quote.next ; ite) * id ; run\n'
             'def next = copy ; ((id * n.1000 ; lt) * quote.same * quote.less ; ite) * id ; run\n'
             'def less = id * n.1 ; sub ; other\ndef main = one.argument ; other * id ; print')


ENDS = [-TOP, -TOP + 1, -2**32, -3, -1, 0, 1, 2, 5, 2**31, 2**62, TOP - 2, TOP - 1]


def test_never():
    """Against the answers at the ends of the ranges: the least and the greatest are among them."""
    ranges = [(a, b) for a in ENDS for b in ENDS if a <= b]
    do = {'x86.addq': lambda s, d: s + d, 'x86.subq': lambda s, d: d - s, 'x86.imulq': lambda s, d: s * d}
    assert do.keys() == NEVER.keys()
    seen = {True: 0, False: 0}
    for box, f in do.items():
        with backend('python'):
            for x, y in itertools.product(ranges, ranges):
                found = [f(a, b) for a in x for b in y]
                wanted = max(found) < -TOP or min(found) >= TOP
                assert never(box, x, y) == wanted, (box, x, y)
                seen[wanted] += 1
        assert not never(box, None, (TOP - 1, TOP - 1)) and not never(box, (TOP - 1, TOP - 1), None)
        with backend('both'):
            for x, y in itertools.product(ranges[::9], ranges[::7]):
                never(box, x, y)
    assert min(seen.values()) > 100


def test_rest():
    assert rest(None, (1000, 1000)) == (0, 999) and rest((-5, 5), (2, 7)) == (0, 6)
    assert rest((0, 5), (0, 7)) is None and rest((0, 5), (-3, 7)) is None and rest((0, 5), None) is None
    for k in range(1, 9):
        low, high = rest(None, (k, k))
        assert {n % k for n in range(-20, 20)} == set(range(low, high + 1))


def test_in_a_piece():
    steps = as_list([(as_list([2]), (6, as_list([('v', 1), ('n', 1000)]))), (as_list([3]), (4, as_list([('n', 1), ('v', 2)])))])
    with backend('both'):
        assert holding.too_big(4, ('n', TOP - 1), ('v', 3), steps, 64)
        assert not holding.too_big(4, ('n', TOP - 1), ('v', 2), steps, 64) and not holding.too_big(4, ('n', TOP - 1), ('v', 1), steps, 64)
