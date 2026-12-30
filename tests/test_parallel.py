"""`byssus compile` shares the calls that stand side by side out to several processors."""
import contextlib
import os
import platform
import signal
import subprocess
import time

import pytest

from byssus.cli import main

pytestmark = pytest.mark.skipif((platform.system(), platform.machine()) != ('Linux', 'x86_64'), reason='native programs are for Linux on x86-64')

# three calls, and - puts them together: with other brackets the answer is another one
THREE = '''import lib.process
gen three : 2 -> 1
gen quote.three.more : 0 -> 1
gen quote.three.end : 0 -> 1
def three.end = snd
def three.more = copy ; (fst ; id * n.1 ; sub ; copy3) * (snd ; copy3) ; sw[0, 3, 1, 4, 2, 5] ; id * (n.3 * id ; mul) * id * (id * n.1 ; add) * id * (n.2 * id ; sub) ; three * three * three ; id * sub ; sub
def three = copy * id ; id * cons ; (n.0 * id ; lt) * id ; id * quote.three.more * quote.three.end * id ; ite * id ; run
def main = two.arguments ; three * id ; print
'''
# the calls end at different depths
FIB = '''import lib.process
gen fib : 1 -> 1
gen quote.fib.more : 0 -> 1
gen quote.fib.end : 0 -> 1
def fib.end = id
def fib.more = copy ; (id * n.1 ; sub ; fib) * (id * n.2 ; sub ; fib) ; add
def fib = copy ; ((id * n.2 ; lt) * quote.fib.end * quote.fib.more ; ite) * id ; run
def main = one.argument ; fib * id ; print
'''
# the inputs are pairs, and in a list
LEAVES = '''import lib.process
gen grow : 1 -> 1
gen quote.grow.more : 0 -> 1
gen quote.leaves.end : 0 -> 1
def leaves.end = id
def grow.more = id * n.1 ; sub ; copy ; grow * grow ; cons
def grow = copy ; ((n.0 * id ; lt) * quote.grow.more * quote.leaves.end ; ite) * id ; run
gen leaves : 1 -> 1
gen quote.leaves.more : 0 -> 1
def leaves.more = copy ; (fst ; leaves) * (snd ; leaves) ; add ; id * n.1 ; add
def leaves = copy ; (pairp * quote.leaves.more * quote.leaves.end ; ite) * id ; run
def main = one.argument ; grow * id ; leaves * id ; print
'''
# the numbers of a file: file, depth. It has 2^depth words, and the calls read the memory
MEMORY = '''import lib.process
import lib.file
gen half : 1 -> 1
gen quote.half.more : 0 -> 1
gen quote.half.end : 0 -> 1
def half.open = copy ; fst * (snd ; copy ; fst * snd)
def half.end = half.open ; del * (id * n.8 ; cons) * id ; peek
def half.pack = id * cons ; cons
def half.right = copy * id * id ; id * (n.8 * id ; shl) * id * id ; id * add * id ; half.pack
def half.more = half.open ; (id * n.1 ; shr) * id * id ; copy * copy * copy ; sw[0, 2, 4, 1, 3, 5] ; (half.pack ; half) * (half.right ; half) ; add
def half = copy ; ((fst ; n.1 * id ; lt) * quote.half.more * quote.half.end ; ite) * id ; run
def main = del * copy * id ; id * (id * n.2 * id ; argument) ; sw * id ; id * ((id * n.8 ; add) * id ; read.word ; file.map ; id * del * id) ; id * id * copy ; id * id * fst * id ; half.pack * id ; half * id ; print
'''

# a sum over a list that is cut in halves: it takes a program to find what a call gets
HALVES = '''import lib.process
gen numbers : 1 -> 1
gen quote.numbers.more : 0 -> 1
gen quote.numbers.end : 0 -> 1
def numbers.end = del ; n.0
def numbers.more = copy ; id * (id * n.1 ; sub ; numbers) ; cons
def numbers = copy ; ((n.0 * id ; lt) * quote.numbers.more * quote.numbers.end ; ite) * id ; run
gen every : 1 -> 1
gen quote.every.more : 0 -> 1
def every.more = copy ; fst * (snd ; snd ; every) ; cons
# every other item
def every = copy ; (pairp * quote.every.more * quote.numbers.end ; ite) * id ; run
gen total : 1 -> 1
gen quote.total.more : 0 -> 1
gen quote.total.end : 0 -> 1
def total.end = fst
def total.more = copy ; (every ; total) * (snd ; every ; total) ; add
def total = copy ; ((snd ; pairp) * quote.total.more * quote.total.end ; ite) * id ; run
def main = one.argument ; (numbers ; total) * id ; print
'''
# every call that ends gives a pair, and + takes it for 0: with depth 8 these are the answers of the parts
ENDS = '''import lib.process
gen f : 1 -> 1
gen quote.f.more : 0 -> 1
gen quote.f.end : 0 -> 1
def f.end = snd ; id * n.3 ; cons
def f.more = copy ; (copy ; (fst ; id * n.1 ; sub) * (snd ; id * n.2 ; mul) ; cons ; f) * (copy ; (fst ; id * n.1 ; sub) * (snd ; id * n.2 ; mul ; id * n.1 ; add) ; cons ; f) ; copy * copy ; id * sw * id ; (fst * snd ; add) * add ; add
def f = copy ; ((fst ; n.0 * id ; lt) * quote.f.more * quote.f.end ; ite) * id ; run
def main = one.argument ; (id * n.1 ; cons ; f) * id ; print
'''


def built(folder, capsys, text, *options, shared=True):
    folder.mkdir(exist_ok=True)
    (folder / 'p.chyp').write_text(text)
    assert main(['compile', str(folder / 'p.chyp'), *options]) == 0
    assert ('stand side by side' in capsys.readouterr().out) == shared
    return str(folder / 'build' / 'p')


def answer(*command):
    return subprocess.run(command, capture_output=True, text=True, check=True).stdout.strip()


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def three(n, x):
    return x if n < 1 else three(n - 1, 3 * x) - (three(n - 1, x + 1) - three(n - 1, 2 - x))


def test_fib(tmp_path, capsys):
    p = built(tmp_path, capsys, FIB, '--threads', '3')
    assert [answer(p, str(n)) for n in (0, 1, 2, 7, 12, 34)] == [str(fib(n)) for n in (0, 1, 2, 7, 12, 34)]


def test_grouping_stays(tmp_path, capsys):
    p = built(tmp_path, capsys, THREE, '--threads', '5')
    for n in (0, 1, 4, 5, 6, 9):
        assert answer(p, str(n), '7') == str(three(n, 7))
    assert answer(p, '14', '-3')                                        # long enough for all five


def test_pairs(tmp_path, capsys):
    p = built(tmp_path, capsys, LEAVES)
    assert [answer(p, str(n)) for n in (0, 3, 20)] == [str(2 ** n - 1) for n in (0, 3, 20)]


def test_a_part_that_ends_with_a_pair(tmp_path, capsys):
    """fst and = can tell a pair from the number 0, so the pair can't be kept as a number."""
    p = built(tmp_path, capsys, ENDS, '--threads', '4')
    assert [answer(p, str(n)) for n in (1, 2, 7, 8, 9)] == ['5', '16', '12416', '49408', '197120']


def test_memory(tmp_path, capsys):
    p = built(tmp_path, capsys, MEMORY.replace('(id * n.1 ; shr)', '(id * n.2 ; div)').replace('(n.8 * id ; shl)', '(id * n.8 ; mul)')
              .replace('copy * id * id ; id * (id', 'copy * id * id ; id * (id'), '--threads', '4')
    words = [i * i for i in range(2 ** 18)]
    (tmp_path / 'words').write_bytes(b''.join(w.to_bytes(8, 'little') for w in words))
    for n in (1, 8, 2 ** 18):
        assert answer(p, str(tmp_path / 'words'), str(n)) == str(sum(words[:n]))


def test_a_thread_that_dies(tmp_path, capsys):
    p = built(tmp_path, capsys, FIB, '--threads', '4')
    killed = 0
    for wait in (0, 0, 0.005, 0.02, 0.04, 0.08):
        run = subprocess.Popen([p, '38'], stdout=subprocess.PIPE, text=True)
        time.sleep(wait)
        children: list[str] = []
        while not children and run.poll() is None:           # they may be there for a few milliseconds only
            with contextlib.suppress(OSError), open(f'/proc/{run.pid}/task/{run.pid}/children') as f:
                children = f.read().split()[:2]
        for child in children:
            with contextlib.suppress(ProcessLookupError):
                os.kill(int(child), signal.SIGKILL)
                killed += 1
        assert run.communicate()[0].strip() == str(fib(38))
    assert killed


@pytest.mark.parametrize('text, options', [
    (FIB, ['--threads', '1']),
    # each part would go through the whole list again to find its half
    (HALVES, []),
    (FIB.replace('; add\n', '; cons\n').replace('fib * id ; print', '(fib ; pairp) * id ; print'), []),      # the answer is a pair
    (FIB.replace('(id * n.1 ; sub ; fib) * (id * n.2 ; sub ; fib) ; add', '(id * n.1 ; sub ; fib) * (id * n.2 ; sub) ; id * (id * n.0 ; mul) ; add ; fib'), []),
])
def test_not_shared(tmp_path, capsys, text, options):
    """One call needs the answer of the other, or an answer is a pair, or nobody wants it."""
    built(tmp_path, capsys, text, *options, shared=False)
