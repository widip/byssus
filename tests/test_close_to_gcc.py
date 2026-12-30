"""Short functions and loops as gcc -O0 writes them: `optimize` should leave about what gcc -O3 leaves.

Every result also runs on the processor, next to the -O0 code, with random numbers and with the ones at the edges.
"""
import itertools
import platform
import random
import re
import shutil
import subprocess

import pytest
from test_idioms import NUMBERS, compiled

from byssus.cli import main
from byssus.specialize import PRELUDE

pytestmark = pytest.mark.skipif(platform.machine() != 'x86_64' or not shutil.which('gcc'), reason='needs gcc on x86-64')
FLAGS = ('-S', '-fno-stack-protector', '-fcf-protection=none', '-fno-asynchronous-unwind-tables')
# name: the body of long f(long x, long y), how many instructions may be left, and what may not be among them
CASES = {
    # one instruction that writes its answer elsewhere, instead of an operation and a move
    'times 8': ('return x * 8;', 2, 'shlq|movq'),
    'twice': ('return x + x;', 2, 'addq|movq'),
    'without the lowest bit': ('return x & (x - 1);', 3, 'mov.*'),
    # terms that cancel
    'swap with xor': ('x ^= y; y ^= x; x ^= y; return x - y;', 3, 'xorq'),
    'xor twice': ('return x ^ y ^ x;', 2, 'xorq'),
    'xor twice, 32 bits': ('unsigned a = x, b = y; return a ^ b ^ a;', 2, 'xor.'),
    # a branch whose sides are only values
    'choose': ('if (x > 0) return y; return x;', 4, 'j.*'),
    'absolute value': ('return x < 0 ? -x : x;', 4, 'j.*|testq'),
    'yes or no': ('if (x == y) return 1; else return 0;', 4, 'j.*|cmov.*'),
    # multiples
    'multiple of 3': ('return x % 3 == 0;', 9, 'idivq'),
    'multiple of 12, no sign': ('return (unsigned long)x % 12 == 0;', 9, 'divq'),
    'multiple of 8': ('return x % 8 == 0;', 4, 'idivq|shrq'),
    # loops
    'sum of multiples': ('long s = 0; for (long i = 1; i < (x & 255); i++) if (i % 3 == 0 || i % 5 == 0) s += i; return s;', 40, 'idivq'),
    'power': ('x &= 0xffff; y &= 0xffff; long r = 1; while (y > 0) { if (y & 1) r = r * x % 1000001; x = x * x % 1000001; y >>= 1; } return r;', 62, 'idivq'),
    'integer square root': ('int i = 0; int n = x & 0xffff; while ((i + 1) * (i + 1) <= n) i++; return i;', 16, ''),
}


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


def optimized(work, text):
    (work / 'f.c').write_text(text)
    subprocess.run(['gcc', '-O0', *FLAGS, 'f.c', '-o', 'in.s'], cwd=work, check=True)
    assert main(['optimize', str(work / 'in.s'), 'f', '--as', 'fast']) == 0
    return (work / 'fast.s').read_text()


def told(code):
    return re.findall(r'^\t([a-z]\w*)', code, re.M)


@pytest.mark.parametrize('name', CASES)
def test_little_is_left(name, work):
    body, most, gone = CASES[name]
    code = optimized(work, f'long f(long x, long y) {{ {body} }}\n')
    left = told(code)
    assert len(left) <= most, code
    assert not [i for i in left if gone and re.fullmatch(gone, i)], code
    f, g = compiled(work / 'in.s').f, compiled(work / 'fast.s').fast
    rng = random.Random(name)
    from ctypes import c_long
    f.restype = g.restype = c_long
    f.argtypes = g.argtypes = [c_long, c_long]
    for x, y in [*itertools.product(NUMBERS, repeat=2), *((rng.getrandbits(64) >> rng.randrange(64), rng.getrandbits(64)) for _ in range(500))]:
        assert f(x, y) == g(x, y), (x, y)


def test_a_loop_has_its_test_at_the_end(work):
    """One jump for each turn, and no way back up with `jmp`."""
    code = optimized(work, 'long f(long n) { long a = 0, b = 1; while (n > 0) { long t = a + b; a = b; b = t; n--; } return a; }\n')
    assert 'jmp' not in told(code), code
    start = re.findall(r'\tj\w+\t(\.L\d+)\n(?!\.L\d+:\n\tj)', code)
    assert any(code.index(f'{l}:') < code.index(f'\t{l}\n') for l in start), code


def test_a_recursion_is_not_taken_for_a_loop(work, capsys):
    (work / 'f.c').write_text('long f(long n) { if (n < 2) return n; return f(n - 1) + f(n - 2); }\n')
    subprocess.run(['gcc', '-O0', *FLAGS, 'f.c', '-o', 'in.s'], cwd=work, check=True)
    assert main(['optimize', str(work / 'in.s'), 'f', '--as', 'fast']) == 1
    assert 'last step' in capsys.readouterr().err


@pytest.mark.parametrize('name', ['swap with xor', 'choose', 'multiple of 3', 'multiple of 12, no sign', 'multiple of 8', 'times 8'])
def test_equal_proves_it_against_o3(name, work, capsys):
    (work / 'f.c').write_text(f'long f(long x, long y) {{ {CASES[name][0]} }}\n')
    for level in ('O0', 'O3'):
        subprocess.run(['gcc', f'-{level}', *FLAGS, 'f.c', '-o', f'{level}.s'], cwd=work, check=True)
    said = main(['equal', str(work / 'O0.s'), 'f', str(work / 'O3.s'), 'f', '--as', 'same', '--dir', str(work)])
    assert said == 0, capsys.readouterr().out


def test_equal_says_no_to_another_function(work, capsys):
    (work / 'a.c').write_text('long f(long x, long y) { x ^= y; y ^= x; x ^= y; return x - y; }\n')
    (work / 'b.c').write_text('long f(long x, long y) { return x - y; }\n')
    for n in 'ab':
        subprocess.run(['gcc', '-O0', *FLAGS, f'{n}.c', '-o', f'{n}.s'], cwd=work, check=True)
    assert main(['equal', str(work / 'a.s'), 'f', str(work / 'b.s'), 'f', '--as', 'same', '--dir', str(work)]) != 0
