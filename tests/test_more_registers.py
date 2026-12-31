"""`optimize` when nine registers are not enough: it uses those that a C function has to give back, and then its own stack."""
import re
import subprocess
from itertools import permutations, product
from random import Random

import pytest

from byssus.backed import as_list, items
from byssus.cli import main
from byssus.x86 import emit
from byssus.x86.emit import matches
from byssus.x86.lines import REGISTERS
from byssus.x86.placing import frugal

WORD = 'unsigned long '
ARGS = 'unsigned long a, unsigned long b, unsigned long c, unsigned long d, unsigned long e, unsigned long n'
# A loop with 11 numbers. The other two are for a processor with fewer registers, so that they are quick: a loop with nine numbers, of which two are only
# needed after it, and stores to memory that the caller has
TURNS = f'''{WORD}f({ARGS}) {{
    {WORD}f = a ^ b, g = c ^ d, h = e ^ a, i = b ^ d, j = c ^ e;
    while (n) {{ a += b; b ^= c; c += d; d ^= e; e += f; f ^= g; g += h; h ^= i; i += j; j ^= a; n--; }}
    return a + b + c + d + e + f + g + h + i + j; }}'''
FULL = f'''{WORD}f({ARGS}) {{
    {WORD}f = a ^ d, x = b + c, y = a + e;
    while (n) {{ a += b; b ^= c; c += d; d ^= e; e += f; f ^= a; n--; }}
    return (a + b + c + d + e + f) ^ (x + 3 * y); }}'''
STORES = f'''void f({WORD}*p) {{
    {WORD}a = p[0], b = p[1], c = p[2], d = p[3], e = p[4], f = p[5];
    a += b; b ^= c; c += d; d ^= e; e += f; f ^= a; a += c; b ^= e;
    p[0] = a; p[1] = b; p[2] = c; p[3] = d; p[4] = e; p[5] = f; }}'''
CALLED = '''#include <stdio.h>
#include <string.h>
typedef unsigned long u;
u kept(u (*)(), u *);
%s
int main() {
    u x = 88172645463325252ul, s[2][12];
    for (int t = 0; t < 2000; t++) {
        for (int i = 0; i < 12; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; s[0][i] = s[1][i] = t %% 5 ? x : x %% 3; }
        u n = x %% 9, one, two;
        %s
        if (one != two || memcmp(s[0], s[1], sizeof s[0])) return printf("different at %%d\\n", t), 1;
    }
    puts("equal"); }
'''
# calls a function with six arguments, and stops the program if it does not give rbx, rbp, r12 to r15 and rsp back
KEPT = '''\t.text
\t.globl\tkept
kept:
\tpushq\t%rbx
\tpushq\t%rbp
\tpushq\t%r12
\tpushq\t%r13
\tpushq\t%r14
\tpushq\t%r15
\tmovq\t%rdi, %rax
\tmovq\t%rsi, %r10
\tmovq\t(%r10), %rdi
\tmovq\t8(%r10), %rsi
\tmovq\t16(%r10), %rdx
\tmovq\t24(%r10), %rcx
\tmovq\t32(%r10), %r8
\tmovq\t40(%r10), %r9
''' + ''.join(f'\tmovq\t${k}, %{r}\n' for k, r in enumerate(('rbx', 'rbp', 'r12', 'r13', 'r14', 'r15'), 101)) + '''\tmovq\t%rsp, there(%rip)
\tcall\t*%rax
\tcmpq\t%rsp, there(%rip)
\tjne\tbad
''' + ''.join(f'\tcmpq\t${k}, %{r}\n\tjne\tbad\n' for k, r in enumerate(('rbx', 'rbp', 'r12', 'r13', 'r14', 'r15'), 101)) + '''\tpopq\t%r15
\tpopq\t%r14
\tpopq\t%r13
\tpopq\t%r12
\tpopq\t%rbp
\tpopq\t%rbx
\tret
bad:
\tud2
\t.local\tthere
\t.comm\tthere,8,8
\t.section\t.note.GNU-stack,"",@progbits
'''


@pytest.mark.parametrize('text, void, free, more', [(TURNS, False, 9, 6), (FULL, False, 6, 2), (STORES, True, 4, 1), (STORES, True, 5, 6)],
                         ids=['a loop', 'a loop and the stack', 'stores and the stack', 'stores'])
def test_more_than_there_are(text, void, free, more, tmp_path, monkeypatch, capsys):
    for name, value in (('TRIES', 100), ('FREE', REGISTERS[:free]), ('KEEPS', REGISTERS[free:free + more]), ('LIMITS', range(free + more - 3, free + more + 1))):
        monkeypatch.setattr(emit, name, value)
    (tmp_path / 'f.c').write_text(text)
    subprocess.run(['gcc', '-O2', '-S', '-fno-tree-vectorize', '-fno-asynchronous-unwind-tables', '-fcf-protection=none', 'f.c', '-o', 'f.s'], cwd=tmp_path, check=True)
    assert main(['optimize', str(tmp_path / 'f.s'), 'f', '--as', 'g', *['--void'] * void]) == 0, capsys.readouterr()
    made = (tmp_path / 'g.s').read_text()
    pushed, popped = (re.findall(rf'{w}q\t%(\w+)', made) for w in ('push', 'pop'))
    rets = made.count('\tret\n')
    assert (pushed or more == 1) and popped == pushed[::-1] * rets
    assert (re.search(r'-\d+\(%rsp\)', made) is not None) == (more < 6)
    if void:
        head, call = 'void f(u *), g(u *);', 'f(s[0]); g(s[1]); one = two = 0;'
        call += ' u a[6] = {(u) s[1]}; kept((u (*)()) g, a); f(s[0]);'
    else:
        head, call = 'u f(u, u, u, u, u, u), g(u, u, u, u, u, u);', 's[0][5] = s[1][5] = n; one = f(s[0][0], s[0][1], s[0][2], s[0][3], s[0][4], n); two = kept((u (*)()) g, s[1]);'
    (tmp_path / 'main.c').write_text(CALLED % (head, call))
    (tmp_path / 'kept.s').write_text(KEPT)
    subprocess.run(['gcc', '-w', '-z', 'noexecstack', 'main.c', 'kept.s', 'f.s', 'g.s', '-o', 'main'], cwd=tmp_path, check=True)
    assert subprocess.run([tmp_path / 'main'], capture_output=True, text=True).stdout == 'equal\n'


def test_the_inputs_of_a_loop_in_another_order():
    for n in range(5):
        for left, right in product(product('ab', repeat=n), product('abc', repeat=n)):
            assert list(matches(left, right)) == [o for o in permutations(range(n)) if left == tuple(right[i] for i in o)]
    names = [str(k) for k in range(15)]          # not every one of 15! orders is looked at
    assert list(matches(names, names[::-1])) == [tuple(range(14, -1, -1))]


def test_an_order_with_few_numbers():
    """What an operation uses is made before it, and the one that ends the most numbers goes first."""
    def order(ops, last):
        return items(frugal(as_list((i, (out, as_list(uses))) for i, (out, uses) in enumerate(ops)), as_list(last)))
    # 1 and 2 are only used by the last one, and 3 by the others
    assert order([(4, [3]), (5, [3]), (6, [1, 2])], [4, 5, 6]) == [2, 0, 1]
    assert order([(4, [3]), (5, [4]), (6, [1, 2])], [5, 6]) == [2, 0, 1]
    assert order([(4, [1, 2]), (5, [4]), (6, [5])], [6]) == [0, 1, 2]
    assert order([], [1]) == []
    r = Random(1)
    for _ in range(300):
        ops = [(k, r.sample(range(1, k), r.randint(0, min(k - 1, 3)))) for k in range(5, r.randint(5, 25))]
        found = order(ops, r.sample(range(1, 5 + len(ops)), 3))
        assert sorted(found) == list(range(len(ops)))
        assert all(found.index(v - 5) < found.index(i) for i, (_, uses) in enumerate(ops) for v in uses if v > 4)


def test_no_more_than_128_bytes_below_the_stack(tmp_path, monkeypatch, capsys):
    """With only one place there, this loop is refused."""
    for name, value in (('TRIES', 100), ('FREE', REGISTERS[:6]), ('KEEPS', REGISTERS[6:7]), ('LIMITS', range(4, 8)), ('BELOW', 1)):
        monkeypatch.setattr(emit, name, value)
    (tmp_path / 'f.c').write_text(FULL)
    subprocess.run(['gcc', '-O2', '-S', '-fno-asynchronous-unwind-tables', '-fcf-protection=none', 'f.c', '-o', 'f.s'], cwd=tmp_path, check=True)
    assert main(['optimize', str(tmp_path / 'f.s'), 'f', '--as', 'g']) == 1
    assert 'more registers than there are' in capsys.readouterr().err
