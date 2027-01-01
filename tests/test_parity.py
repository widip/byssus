"""What a test of the last bit has shown: the test is not made again, and an odd number is not 0. In `specialize --whole`, and in `optimize`
with the rules of x86/flags/parity.chyp."""
import platform
import random
import re
import shutil
import subprocess

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.runtime import deeply
from byssus.specialize import PRELUDE, specialize, with_supercompiler
from test_ranges import Rules
from edges import EDGES

POWER = '''import lib.pure.wires
import lib.run
gen n.2 : 0 -> 1
gen power : 2 -> 1
gen quote.zero : 0 -> 1
gen quote.step : 0 -> 1
gen quote.odd : 0 -> 1
gen quote.even : 0 -> 1
gen quote.powerp : 0 -> 1
def zero = del ; n.1
def even = unpair ; (id * n.2 ; div) * (copy ; mul) ; power
def odd  = copy ; snd * (unpair ; (id * n.1 ; sub) * id ; power) ; mul
def step = copy ; ((fst ; id * n.2 ; mod) * quote.odd * quote.even ; ite) * id ; run
def power = cons ; copy ; (fst * quote.step * quote.zero ; ite) * id ; run
def powerp = unpair ; power
gen quote.none : 0 -> 1
def none = del ; n.0
def guard = copy ; ((fst ; id * n.2 ; mod) * quote.powerp * quote.none ; ite) * id ; run
def guarded = del * cons ; guard
'''
VALUES = [0, 1, 2, 3, 6, 7, -1, -2, -7, 'a', (1, 2), ((3, 1), 5)]


def program(tmp_path, text):
    if not (tmp_path / 'lib').exists():
        shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'p.chyp').write_text(text)
    rt = with_supercompiler(load(str(tmp_path / 'p.chyp')), whole=True)
    assert rt.prog.errors == []
    return rt


def items(l):
    while type(l) is tuple:
        yield l[0]
        l = l[1]


def blocks(p):
    """The function that p starts with, and the others by name: each a list of (variable, how it is made)."""
    defs, (_, block) = p[1]
    return list(items(block[0]))[::-1], {name: list(items(d[1][0]))[::-1] for name, d in items(defs)}


def test_an_odd_check_goes_straight_to_the_odd_branch(tmp_path):
    rt = program(tmp_path, POWER)
    p = deeply(lambda: specialize(rt, 'guarded', [0], whole=True))
    first, others = blocks(p)
    made = dict(first)
    test, (then, _) = made[max(made)][1]                       # if n mod 2, then ...
    assert made[test[1]][1][0] == 'mod'
    (_, (tag, (name, _))), = items(then[0])
    assert tag == 'call'
    how, step = others[name][0][1]
    assert how == 'op' and step[0] == 'sub'                    # neither the test for 0 nor the one for odd comes first
    # how often the last bit is asked for: once at the start, and once in the loop
    asked = [step for block in [first, *others.values()] for step in made_in(block) if step[0] == 'mod']
    assert len(asked) == 2
    for n in range(9):
        for x in (2, 3, (1, 2)):
            assert rt.run_code(p, (n, x)) == rt.call('guarded', [0, n, x])


def made_in(block):
    """The operations in these steps, also in the branches of a test."""
    for _, (how, step) in block:
        if how == 'op':
            yield step
        elif how == 'if':
            for branch in (step[1][0], step[1][1][0]):
                yield from made_in(list(items(branch[0])))


def random_program(rng):
    """Functions of (n . (sum . rounds left)) that test remainders and move n by known steps."""
    k, used, lines = rng.randint(2, 4), {0, 1}, []

    def num(v):
        used.add(v)
        return f'n.m{-v}' if v < 0 else f'n.{v}'
    for i in range(k):
        for b in 'ab':
            how = rng.choice(['id', 'id * {} ; add', 'id * {} ; sub', '{} * id ; add', '{} * id ; sub', 'id * {} ; mul', 'id * {} ; div'])
            how = how.format(num(rng.choice([1, 1, 2, 3, 4, -1])))
            to = rng.choice([*(f't{j}' for j in range(k)), 'out'])
            lines.append(f'def t{i}.{b} = unpair ; ({how}) * (unpair ; (id * {num(2 * i + (b == "a") + 1)} ; add) * (id * n.1 ; sub) ; cons) ; cons ; {to}')
        test = rng.choice([f'id * {num(rng.choice([2, 2, 2, 3, 4, 1, 0, -2]))} ; mod'] * 3 + ['id', 'pairp', f'id * {num(rng.choice([0, 1, 5]))} ; eq',
                          f'{num(0)} * id ; eq', f'id * {num(2)} ; lt'])
        lines.append(f'def t{i}.go = copy ; ((fst ; {test}) * quote.t{i}.a * quote.t{i}.b ; ite) * id ; run')
        lines.append(f'def t{i} = copy ; ((snd ; snd ; n.0 * id ; lt) * quote.t{i}.go * quote.out ; ite) * id ; run')
    gens = [f'gen {num(v)} : 0 -> 1' for v in sorted(used)] + ['gen quote.out : 0 -> 1']
    gens += [f'gen t{i} : 1 -> 1' for i in range(k)] + [f'gen quote.t{i}.{b} : 0 -> 1' for i in range(k) for b in ('a', 'b', 'go')]
    return '\n'.join(['import lib.pure.wires', 'import lib.run', *gens, 'def out = snd ; fst', *lines, 'def first = sw ; id * (n.0 * id ; cons) ; cons ; t0', ''])


@pytest.mark.parametrize('seed', range(4))
def test_random_programs_with_remainders(tmp_path, seed):
    rng = random.Random(seed)

    def compare():
        for _ in range(8):
            text = random_program(rng)
            rt = program(tmp_path, text)
            p = specialize(rt, 'first', [5], whole=True)
            for x in VALUES:
                assert rt.run_code(p, x) == rt.call('first', [5, x]), (x, text)
    deeply(compare)


def test_the_rules_for_programs_hold():
    rules, rng, taken = Rules('parity'), random.Random(3), set()
    for rule in ('path_parity', 'path_parity_last'):
        for _ in range(600):
            a, b = rng.sample([('id', 0), ('op', 'fst'), ('op', 'snd'), ('op', 'pairp'), ('const', 9)], 2)
            x = rng.choice([*EDGES, 'a', (1, 2), ((1, 1), 3), 2**64 + 1, -2**70])
            left, right = rules.both(rule, [a, b, x, 7][:rules.size(rule)])
            assert left == right, (rule, a, b, x)
            taken.add((rule, type(x) is int and x & 1))
        # A is for even numbers and B for odd ones
        for x, want in ((4, 9), (3, 1)):
            assert rules.both(rule, [('const', 9), ('const', 1), x, 7][:rules.size(rule)]) == [want, want]
    assert len(taken) == 4


FUNCTIONS = {
    # name: the body of unsigned long f(unsigned long n, unsigned long x), and what the code after the first test starts with
    'power': ('if (n & 1) { u r = 1; while (n) { if (n & 1) r *= x; x *= x; n >>= 1; } return r; } return 0;', r'shrq\t\$1, %rdi'),
    'twice': ('if (n & 1) { x += 3; if (n & 1) x *= 5; else x -= 9; if (n == 0) x = 1; } else { if (n & 1) x = 2; x += n; } return x;', ''),
    'not a loop then': ('u c = 0; if (n == 0) return 64; if (n & 1) return 0; while (!(n & 1)) { n >>= 1; c++; } return c;', ''),
    # the last bit stays the same in the loop: only one round may be written apart
    'the same bit': ('u r = 0; if (n & 1) { x = (n >> 1) + (x & 255); n >>= 1; n |= 1; do { if (n & 1) r += n; else r += 1; n += 2; } while (n < x); } return r;', ''),
    'a flag': ('u r = 1; x &= 255; if (n & 1) while (x) { if (n & 1) r += x; else r ^= x; x--; } return r;', ''),
}


@pytest.mark.skipif(platform.machine() != 'x86_64' or not shutil.which('gcc'), reason='needs gcc on x86-64')
@pytest.mark.parametrize('level', ['-O0', '-O2'])
@pytest.mark.parametrize('name', FUNCTIONS)
def test_optimized(tmp_path, name, level):
    body, first = FUNCTIONS[name]
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'f.c').write_text(f'typedef unsigned long u; u f(u n, u x) {{ {body} }}\n')
    subprocess.run(['gcc', level, '-S', '-fno-stack-protector', '-fcf-protection=none', '-fno-asynchronous-unwind-tables', 'f.c', '-o', 'in.s'], cwd=tmp_path, check=True)
    assert main(['optimize', str(tmp_path / 'in.s'), 'f', '--as', 'fast']) == 0
    code = (tmp_path / 'fast.s').read_text()
    if first and level == '-O0':
        assert re.search(r'testq\t\$1, %rdi\n\tje\t\S+\n\t' + first, code), code
    if name == 'twice' and level == '-O0':
        assert len(re.findall(r'\ttest', code)) == 1 and 'cmp' not in code
    (tmp_path / 'main.c').write_text('''#include <stdio.h>
typedef unsigned long u; u f(u, u); u fast(u, u);
int main() { u s = 1, e[] = {0, 1, 2, 3, 4, 5, -1ul, -2ul, -3ul, 1ul << 31, 1ul << 32, (1ul << 32) + 1, 1ul << 63, (1ul << 63) + 1, (1ul << 63) - 1, 255};
  for (int i = 0; i < 20000; i++) {
    s = s * 6364136223846793005ul + 1442695040888963407ul; u a = i % 3 ? e[(s >> 33) % 16] : s >> ((s >> 7) & 63);
    s = s * 6364136223846793005ul + 1; u b = i % 5 ? e[(s >> 33) % 16] : s >> ((s >> 9) & 63);
    if (f(a, b) != fast(a, b)) { printf("%lu %lu\\n", a, b); return 1; } }
  return 0; }''')
    subprocess.run(['gcc', '-O1', 'main.c', 'in.s', 'fast.s', '-o', 'main'], cwd=tmp_path, check=True)
    assert subprocess.run(['./main'], cwd=tmp_path, capture_output=True, text=True, timeout=30).stdout == ''
