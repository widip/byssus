"""`must.equal`, and the Frobenius rules of x86/flags/pick_checked.chyp that drop a check that was already made."""
import pathlib
import random
import re
import shutil
import subprocess

import pytest

from byssus.x86.build import compile_program
from byssus.loader import load
from byssus.runtime import Runtime, Stopped
from byssus.specialize import PRELUDE

EXAMPLES = pathlib.Path(__file__).parent.parent / 'examples' / 'native'


@pytest.fixture
def folder(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


def native(folder, name, text):
    (folder / f'{name}.chyp').write_text(text)
    compile_program(str(folder / f'{name}.chyp'))
    code = (folder / 'build' / f'{name}.s').read_text()
    return len(re.findall(r'jne\t\S*not\.equal', code)), lambda *a: run(folder / 'build' / name, a)


def run(program, args):
    r = subprocess.run([program, *map(str, args)], capture_output=True, text=True, timeout=10)
    return r.returncode, r.stdout + r.stderr


def without_rules(folder):
    path = folder / 'lib' / 'x86' / 'flags' / 'pick_checked.chyp'
    s = path.read_text()
    a, b = s.index('rule pick_same_l'), s.index('# --- compare, and jump to the end of the program if')
    path.write_text(s[:a] + s[b:])


WRONG = (1, 'two values that have to be the same are not\n')


def test_two_checks_become_one(folder):
    text = (EXAMPLES / 'square.chyp').read_text()
    checks, square = native(folder, 'square', text)
    assert checks == 1
    assert square(3, 3) == (0, '21\n') and square(-2, -2) == (0, '-4\n')
    assert square(3, 4) == square(4, 3) == WRONG
    without_rules(folder)
    checks, square = native(folder, 'square', text)
    assert checks == 2 and square(3, 3) == (0, '21\n') and square(3, 4) == WRONG


def test_what_was_written_before_the_check_stays_written(folder):
    _, f = native(folder, 'w', """import lib.process
def show.first = print ; snd
def main = two.arguments ; copy * copy * id ; sw[1, 3, 0, 2, 4] ; id * id * del * show.first ; must.equal * id ; print
""")
    assert f(5, 5) == (0, '5\n5\n')
    assert f(5, 6) == (1, '6\n' + WRONG[1])


def test_a_check_of_other_values(folder):
    """Pairs are compared as a whole."""
    checks, f = native(folder, 'p', """import lib.process
def both = cons ; copy ; (copy ; fst * snd ; cons) * (copy ; snd * fst ; cons) ; must.equal
def main = two.arguments ; both * id ; print.value
""")
    assert f(4, 4) == (0, '(4 . 4)\n') and f(4, 5) == WRONG


def program(r):
    """A program of two numbers a and b that checks, adds and multiplies them in some order."""
    lines, wires = ['copy ; fst * snd'], 2
    for _ in range(r.randrange(3, 9)):
        if wires < 5 and r.random() < .6:
            i = r.randrange(wires)
            lines.append(' * '.join(['id'] * i + ['copy'] + ['id'] * (wires - i - 1)))
            wires += 1
        order = list(range(wires))
        r.shuffle(order)
        lines.append(f'sw{order}' if wires > 1 else 'id')
        if wires > 2 or r.random() < .2 and wires > 1:
            lines.append(' * '.join([r.choice(['must.equal'] * 4 + ['add', 'sub', 'mul', 'lt'])] + ['id'] * (wires - 2)))
            wires -= 1
    while wires > 1:
        lines.append(' * '.join(['cons'] + ['id'] * (wires - 2)))
        wires -= 1
    return ' ; '.join(lines)


@pytest.mark.parametrize('seed', range(4))
def test_random_programs(folder, seed):
    """With the rules and without them, a program gives what the Python runtime gives."""
    r = random.Random(seed)
    bodies = [program(r) for _ in range(12)]
    bodies = [b for b in bodies if 'must.equal' in b]
    texts = [f'import lib.process\ndef f = {b}\ndef main = two.arguments ; (cons ; f) * id ; print.value\n' for b in bodies]
    results, checks = [], []
    for rules in (True, False):
        if not rules:
            without_rules(folder)
        for i, text in enumerate(texts):
            n, f = native(folder, f'r{i}', text)
            checks.append(n)
            results.append([f(a, b) for a, b in INPUTS])
    k = len(texts)
    assert results[:k] == results[k:]
    assert all(x <= y for x, y in zip(checks[:k], checks[k:])) and sum(checks[:k]) < sum(checks[k:])
    for i, text in enumerate(texts):
        rt = Runtime(load(str(folder / f'r{i}.chyp')))
        for (a, b), got in zip(INPUTS, results[i]):
            try:
                rt.call('f', [(a, b)])
                assert got[0] == 0, (text, a, b)
            except Stopped as e:
                assert e.args[0] == 7 and got == WRONG, (text, a, b)


INPUTS = [(3, 3), (3, 4), (0, 0), (1, 1), (0, 1), (-2, -2), (2, -2), (1, 0)]


def test_a_check_of_lists(folder):
    """Two lists built apart are the same if what is in them is, and the memory of the one that is dropped is used again."""
    text = """import lib.process
gen down : 1 -> 1
gen quote.down.more : 0 -> 1
gen quote.down.end : 0 -> 1
def down.end = del ; n.0
def down.more = copy ; id * (id * n.1 ; sub ; down) ; cons
def down = copy ; (id * quote.down.more * quote.down.end ; ite) * id ; run
def both = down * down ; must.equal
def main = two.arguments ; both * id ; print.value
"""
    _, f = native(folder, 'l', text)
    assert f(3, 3) == (0, '(3 2 1)\n') and f(3, 4) == f(0, 2) == WRONG and f(0, 0) == (0, '0\n')
    _, f = native(folder, 'many', text.replace('def main = two.arguments ; both * id ; print.value', """gen again : 1 -> 1
gen quote.again.more : 0 -> 1
gen quote.again.end : 0 -> 1
def again.end = snd
def again.more = unpair ; (id * n.1 ; sub) * (copy ; both ; fst) ; cons ; again
def again = copy ; (fst * quote.again.more * quote.again.end ; ite) * id ; run
def main = two.arguments ; (cons ; again) * id ; print"""))
    assert f(20000, 3000) == (0, '3000\n')          # 120 million pairs, and there is room for 33 million


def test_a_value_compared_with_itself(folder):
    """No instruction looks if a number is itself, with the rules or without them."""
    without_rules(folder)
    _, f = native(folder, 'itself', """import lib.process
def f = copy ; fst * snd ; id * copy ; sw[2, 1, 0] ; must.equal * id ; copy * id ; sw[1, 0, 2] ; must.equal * id ; copy * id ; sw[1, 2, 0] ; must.equal * id ; cons
def main = two.arguments ; (cons ; f) * id ; print.value
""")
    assert f(4, 4) == (0, '(4 . 4)\n') and f(4, 5) == WRONG
