"""`n.64 * add ; wrap`: a program that wants the overflow gets it when it is compiled too, and one that does not still stops."""
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor

import pytest

from byssus.loader import load
from byssus.runtime import Runtime
from edges import FEW, TOP

LIB = '''import lib.process
import lib.bits
gen n.64 : 0 -> 1
gen n.32 : 0 -> 1
gen n.31 : 0 -> 1
gen n.13 : 0 -> 1
gen n.14695981039346656037 : 0 -> 1
def plus = n.64 * add ; wrap
def minus = n.64 * sub ; wrap
def times = n.64 * mul ; wrap
def mix = id * n.31 ; mul ; id * n.14695981039346656037 ; add
def hash = id * copy ; n.64 * ((mix * id ; bxor ; mix) * id ; add) ; wrap
def step = n.64 * (id * n.31 ; mul) * id ; id * add ; wrap
def shift = copy * del ; id * n.13 * id ; n.64 * shl * id ; wrap * id ; bxor
def low = n.32 * mul ; wrap
def both = copy * copy ; id * sw * id ; (n.64 * add ; wrap) * add ; sub
'''


def fits(n: int) -> bool:
    return -TOP <= n < TOP


@pytest.mark.parametrize('name', ['plus', 'minus', 'times', 'hash', 'step', 'shift', 'low', 'both'])
def test_same_as_run(tmp_path, name):
    subprocess.run(['byssus', 'new', str(tmp_path)], check=True, capture_output=True)
    f = tmp_path / 'm.chyp'
    f.write_text(f'{LIB}def main = two.arguments ; {name} * id ; print\n')
    subprocess.run(['byssus', 'compile', str(f)], check=True, capture_output=True, cwd=tmp_path)
    rt, r = Runtime(load(str(f))), random.Random(name)
    pairs = [(a, b) for a in FEW for b in FEW] + [tuple(r.randrange(-TOP, TOP) >> r.randrange(64) for _ in 'ab') for _ in range(60)]

    def ran(ab):
        return subprocess.run([str(tmp_path / 'build' / 'm'), *map(str, ab)], capture_output=True, text=True)
    with ThreadPoolExecutor(4) as pool:
        for ab, p in zip(pairs, pool.map(ran, pairs)):
            if name == 'both' and not fits(sum(ab)):          # the second sum of the same two numbers is not cut, so it is checked
                assert p.returncode and 'does not fit' in p.stderr, ab
            else:
                assert p.returncode == 0 and int(p.stdout) == rt.call(name, list(ab)), ab
