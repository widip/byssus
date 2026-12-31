"""How `optimize` sees that the assembly it wrote means the same: values get names, and only equal values may share one."""
import random
import subprocess

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE
from byssus.x86.emit import naming, picks

WORD = 2**64
ONE = ('x86_low32', 'x86_zero32', 'x86_low16', 'x86_zero16', 'x86_low8', 'x86_zero8', 'x86_not')
TWO = ('x86_add64', 'x86_sub64', 'x86_mul64', 'x86_add32', 'x86_sub32', 'x86_mul32', 'x86_and', 'x86_or', 'x86_xor', 'x86_equal', 'x86_less')
SHIFTS = ('x86_shl32', 'x86_shr32', 'x86_sar32', 'x86_shl64', 'x86_shr64', 'x86_sar64')


def signed(n):
    return (n + WORD // 2) % WORD - WORD // 2


def test_values_with_one_name_are_equal():
    r, rt = random.Random(1), Runtime(load(f'{PRELUDE}/x86.chyp'))
    rules, shared, cuts = picks(PRELUDE), 0, 0
    edges = [0, 1, -1, 2**31 - 1, 2**31, -2**31, 2**32, 2**32 - 1, 2**63 - 1, -2**63, 2**40, -2**32, 2**32 + 1]
    for _ in range(200):
        digest = naming(rules)
        inputs = [[r.choice(edges) if r.random() < .5 else signed(r.getrandbits(64)) for _ in range(5)] for _ in range(2)]
        made = {f'input {i}': (vs, '') for i, vs in enumerate(inputs)}
        for n in (0, 1, -1, 5, 65535, 2**31 - 1, 2**31, 2**32 + 7):
            made[str(n)] = [n] * 5, ''
        for _ in range(60):
            box = r.choice(r.choice([ONE, ONE, TWO, TWO, SHIFTS]))
            args = [r.choice(list(made)[-20:] if r.random() < .8 else list(made)) for _ in range(1 if box in ONE else 2)]
            if box in SHIFTS:
                args[1] = str(r.choice([0, 1, 31, 32, 63]))
                if args[1] not in made:
                    made[args[1]] = [int(args[1])] * 5, ''
            values = [signed(rt.call(box, [signed(made[a][0][k]) for a in args])) for k in range(5)]
            name = digest(box, args)
            if name in made:
                old, how = made[name]
                assert [signed(v) for v in old] == values, (box, args, how)
                shared += how not in ('', (box, args))
                cuts += box in ('x86_low32', 'x86_zero32') and how not in ('', (box, args))
            else:
                made[name] = values, (box, args)
    assert shared > 400 and cuts > 50


def test_a_cut_of_a_cut_is_no_news():
    digest = naming(picks(PRELUDE))
    x, y = 'input 0', 'input 1'
    low, zero = [lambda v, b=b: digest(b, [v]) for b in ('x86_low32', 'x86_zero32')]
    sub, sub32, sar32 = [lambda v, w, b=b: digest(b, [v, w]) for b in ('x86_sub64', 'x86_sub32', 'x86_sar32')]
    assert zero(sub32(x, y)) == zero(sub(x, y)) == zero(sub(low(x), zero(y)))
    assert low(sar32(x, '31')) == sar32(x, '31') == sar32(zero(x), '31')
    assert len({low(x), zero(x), x, sar32(x, '31'), digest('x86_shr32', [x, '31']), sub(x, y), sub32(x, y), sub(low(x), y)}) == 8
    kept = digest('x86_and', [x, '65535'])
    assert kept == low(kept) == digest('x86_and', ['65535', low(x)]) == low(digest('x86_and', ['65535', zero(x)]))
    assert all(digest('x86_and', [low(x), n]) != digest('x86_and', [x, n]) for n in ('-1', str(2**32)))
    assert all(digest(b, [low(x), '3']) != digest(b, [x, '3']) for b in ('x86_sar64', 'x86_shr64'))
    assert low(digest('x86_and', [low(x), y])) == low(digest('x86_and', [x, zero(y)]))
    assert low(digest('x86_less', [low(x), low(y)])) != low(digest('x86_less', [x, y]))
    assert low(digest('x86_not', [low(x)])) != low(digest('x86_not', [x]))              # x == 0, and 2**32 ends in 32 zeros


def test_sums_and_multiples():
    digest = naming(picks(PRELUDE))
    x, y = 'input 0', 'input 1'

    def of(box, *args):
        return digest('x86_' + box, list(args))
    assert of('mul64', x, '3') == of('add64', x, of('mul64', '2', x)) == of('sub64', of('shl64', x, '2'), x) == of('add64', of('add64', x, x), x)
    assert of('sub64', x, '5') == of('add64', '-5', x) and of('sub64', '0', x) == of('mul64', x, '-1') and of('sub64', of('add64', x, y), y) == x
    assert of('mul32', of('sub32', x, y), '4') == of('shl32', of('sub64', x, y), '2') == of('low32', of('shl64', of('zero32', of('sub64', x, y)), '2'))
    assert of('equal', of('sub64', x, y), '0') == of('equal', y, x) != of('equal', x, '0')
    assert of('equal', x, '-1') != of('equal', x, str(2**64 - 1))              # a register is below 2**63 here, so this is never so
    assert of('mul64', x, str(2**32)) != of('mul64', of('low32', x), str(2**32 + 1)) and of('less', of('sub64', x, y), '0') != of('less', x, y)
    assert of('low32', of('mul64', x, str(2**32))) == '0' and of('low32', str(2**31)) == str(-2**31)


@pytest.mark.parametrize('level, text, given, back', [
    ('-O2', '-((int)a % 3)', 'long a', 'int'), ('-O0', 'a % 7 + 1', 'int a', 'long'), ('-O0', '5 - a % 10', 'int a', 'int'),
    ('-O0', '(a % 3) * (a % 5)', 'int a', 'int'), ('-O2', '(unsigned)a % 10 - a / 7', 'int a', 'long')])
def test_remainders_of_32_bits(level, text, given, back, tmp_path):
    """gcc multiplies and shifts, and uses the 32-bit quotient twice."""
    (tmp_path / 'f.c').write_text(f'{back} f({given}) {{ return {text}; }}\n')
    subprocess.run(['gcc', level, '-S', '-w', '-fno-asynchronous-unwind-tables', '-fcf-protection=none', 'f.c', '-o', 'f.s'], cwd=tmp_path, check=True)
    assert main(['optimize', str(tmp_path / 'f.s'), 'f', '--as', 'g']) == 0
    (tmp_path / 'main.c').write_text(f"""#include <stdio.h>
{back} f({given}); {back} g({given});
int main(void) {{
    long some[] = {{0, 1, 2, 3, 9, 10, -1, -3, -10, 2147483647, -2147483648, 4294967295, 4294967301, 123456789, -987654321}};
    for (int i = 0; i < 15; i++) if (f(some[i]) != g(some[i])) return 1;
    return 0;
}}
""")
    subprocess.run(['gcc', '-w', '-z', 'noexecstack', 'main.c', 'f.s', 'g.s', '-o', 'main'], cwd=tmp_path, check=True)
    assert subprocess.run([tmp_path / 'main'], check=False).returncode == 0
