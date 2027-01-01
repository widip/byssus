"""What `byssus run` accepts, `compile` accepts too, and both give the same: the flags of machine/flags.chyp, `wrap` for any size,
and programs that are put together while running. Where a number on the way needs more than 64 bits, the compiled one says so."""
import os
import random
import subprocess

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from edges import EDGES

PRELUDE = os.path.join(os.path.dirname(__file__), '..', 'byssus', 'prelude')
HEAD = '''import lib.interpreter
import lib.machine.flags
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.2 : 0 -> 1
gen n.7 : 0 -> 1
gen n.63 : 0 -> 1
let twice.and = (id * n.2 ; mul) * id ; add
gen quote.small : 0 -> 1
gen quote.moved : 0 -> 1
def small = n.7 * id ; wrap
def moved = n.63 * id ; wrap ; id * n.7 ; shr ; n.7 * id ; wrap ; id * n.2 ; shl
# n -> the program that does `moved` n times, put together while running
gen quote.many : 0 -> 1
gen quote.many.more : 0 -> 1
gen quote.many.none : 0 -> 1
def many.none = del ; quote.small ; snd ; body
def many.more = (quote.moved ; snd ; body) * (id * n.1 ; sub ; quote.many * id ; run) ; comp
def many = copy ; (n.0 * id ; lt) * quote.many.more * quote.many.none * id ; ite * id ; run
let as.digits = unpair4 ; twice.and * id * id ; twice.and * id ; twice.and
'''
INPUTS = {'add': 2, 'sub': 2, 'adc': 3, 'sbb': 3, 'same': 1}
SIZES = [-1, 0, 1, 2, 7, 8, 31, 32, 33, 61, 62, 63, 64, 65, 100, 65536, 65537]
TEXTS = {'wrap_any': ('wrap', 2), 'wrap_7': ('n.7 * id ; wrap', 1), 'wrap_63': ('n.63 * id ; wrap', 1),
         'from_memory': ('id * (quote.small ; snd ; body) * (quote.moved ; snd ; body) * id ; ite * id ; run ; n.0 * id ; add', 2),
         'made_while_running': ('(id * n.7 ; band ; many) * id ; run ; n.0 * id ; add', 2),
         'wrap_sum': ('n.63 * add ; wrap', 2), 'jump_less': ('n.64 * id * id ; sub.flags ; del * ask.less ; id * n.7 * n.2 ; ite', 2)}
for op, n in INPUTS.items():
    TEXTS[f'{op}_cut'] = f'n.64 * {" * ".join(["id"] * n)} ; {op}.flags ; id * del', n
    TEXTS[f'{op}_flags'] = f'n.64 * {" * ".join(["id"] * n)} ; {op}.flags ; del * as.digits', n
    TEXTS[f'{op}_any'] = f'{op}.flags ; del * as.digits', n + 1


def inputs(name, n):
    rng = random.Random(name)

    def number():
        return rng.choice(EDGES) if rng.random() < 0.6 else rng.randrange(-2**63, 2**63) >> rng.randrange(64)
    for _ in range(400):
        row = [number() for _ in range(n)]
        if name.endswith('_any'):
            row[0] = rng.choice(SIZES)
        if name.startswith(('adc', 'sbb')):
            row[-1] = rng.choice((0, 1))
        yield row


@pytest.mark.parametrize('name', TEXTS)
def test_the_same_as_run(name, tmp_path, capsys):
    text, n = TEXTS[name]
    os.symlink(os.path.abspath(PRELUDE), tmp_path / 'lib')
    (tmp_path / 'p.chyp').write_text(f'{HEAD}def f = {text}\n')
    assert main(['compile', str(tmp_path / 'p.chyp'), 'f']) == 0
    struct = 'struct {' in capsys.readouterr().out
    kind = 'struct { long value, trouble; }' if struct else 'long'
    say = 'if (x.trouble) printf("trouble %ld\\n", x.trouble); else printf("%ld\\n", x.value);' if struct else 'printf("%ld\\n", x);'
    (tmp_path / 'm.c').write_text(f'''#include <stdio.h>
typedef {kind} answer;
answer f({', '.join(['long'] * n)});
int main(void) {{
    long v[4];
    while (scanf("{'%ld' * n}", {', '.join(f'v + {i}' for i in range(n))}) == {n}) {{
        answer x = f({', '.join(f'v[{i}]' for i in range(n))});
        {say}
    }}
}}''')
    subprocess.run(['gcc', '-no-pie', '-o', tmp_path / 'm', tmp_path / 'm.c', tmp_path / 'build' / 'f.o'], check=True)
    rows = list(inputs(name, n))
    got = subprocess.run([tmp_path / 'm'], input='\n'.join(' '.join(map(str, r)) for r in rows), capture_output=True, text=True, check=True).stdout.splitlines()
    rt = Runtime(load(str(tmp_path / 'p.chyp')))
    stops = 0
    for row, line in zip(rows, got, strict=True):
        if line == 'trouble 3':                  # only where the exact answer, or 2 to the n, has more than 64 bits
            stops += 1
            assert name.endswith('_any') and (row[0] >= 63 and row[0] != 64) or name == 'wrap_any', row
        else:
            assert int(line) == rt.call('f', row), row
    assert stops < len(rows) / 2 and len(set(got)) > 1
    if not name.endswith('_any'):
        assert not stops



def test_the_short_way_is_right_for_every_number_of_64_bits():
    """The formulas of native.chyp, from the signs of a, b and the answer, against the question of machine/flags.chyp: did the cut change the exact answer?"""
    z3 = pytest.importorskip('z3')
    a, b, carry = z3.BitVecs('a b carry', 64)

    def two_of(x, y, z):
        return (x & y) | ((x | y) & z) < 0

    def changed(widen, op, s):
        exact = op(op(widen(2, a), widen(2, b)), widen(2, carry))
        return exact != widen(2, s)

    def plus(x, y):
        return x + y

    def minus(x, y):
        return x - y
    total, rest = a + b + carry, a - b - carry
    for short, long in (((a ^ total) & (b ^ total) < 0, changed(z3.SignExt, plus, total)), (two_of(a, b, ~total), changed(z3.ZeroExt, plus, total)),
                        ((a ^ b) & (a ^ rest) < 0, changed(z3.SignExt, minus, rest)), (two_of(~a, b, rest), changed(z3.ZeroExt, minus, rest))):
        solver = z3.Solver()
        solver.add(z3.Or(carry == 0, carry == 1), short != long)
        assert solver.check() == z3.unsat
