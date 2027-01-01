"""byssus takes a file in Python where it takes one in Chyp, and compiles a function without a `main` for C."""
import collections
import os
import random
import re
import shutil
import subprocess
import sys

import pytest
from python_programs import answer, letters, small_program, small_python

from byssus.cli import main
from byssus.diagram import Unsupported
from byssus.python import front
from byssus.x86.build import compile_program
from byssus.x86.native import ARGS
from byssus.x86.lines import KEEPS
from byssus.x86.readback import Differs, starts_alone

FIFTH = 'def fifth(x):\n    y = x * x\n    return y * y * x\n'
POWER = '''def power(n, x):
    r = 1
    while n > 0:
        if n % 2 == 1:
            r = r * x
        x = x * x
        n = n // 2
    return r
'''
gcc = pytest.mark.skipif(not shutil.which('gcc'), reason='needs gcc')

# Calls a function with numbers from the command line, and looks if the registers and the stack are as they were
CALLER = '''
#include <stdio.h>
#include <stdlib.h>
long value, trouble, ends[7], from[7], a[6];

int main(int argc, char **argv) {
    for (int i = 1; i + 5 < argc; i += 6) {
        for (int k = 0; k < 6; k++) a[k] = strtol(argv[i + k], 0, 10);
        __asm__ volatile (
            "pushq %%rbx\\n pushq %%rbp\\n pushq %%r12\\n pushq %%r13\\n pushq %%r14\\n pushq %%r15\\n"
            "movq $11, %%rbx\\n movq $12, %%rbp\\n movq $13, %%r12\\n movq $14, %%r13\\n movq $15, %%r14\\n movq $16, %%r15\\n"
            "movq a(%%rip), %%rdi\\n movq a+8(%%rip), %%rsi\\n movq a+16(%%rip), %%rdx\\n movq a+24(%%rip), %%rcx\\n movq a+32(%%rip), %%r8\\n movq a+40(%%rip), %%r9\\n"
            "movq %%rsp, from+48(%%rip)\\n call NAME\\n movq %%rsp, ends+48(%%rip)\\n movq %%rax, value(%%rip)\\n movq %%rdx, trouble(%%rip)\\n"
            "movq %%rbx, ends(%%rip)\\n movq %%rbp, ends+8(%%rip)\\n movq %%r12, ends+16(%%rip)\\n movq %%r13, ends+24(%%rip)\\n movq %%r14, ends+32(%%rip)\\n movq %%r15, ends+40(%%rip)\\n"
            "popq %%r15\\n popq %%r14\\n popq %%r13\\n popq %%r12\\n popq %%rbp\\n popq %%rbx\\n"
            : : : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "memory", "cc");
        for (int k = 0; k < 6; k++) if (ends[k] != 11 + k) { printf("register %d\\n", k); return 1; }
        if (ends[6] != from[6]) { printf("stack\\n"); return 1; }
        printf("%ld %ld\\n", value, trouble);
    }
    return 0;
}
'''


@pytest.fixture
def folder(tmp_path):
    (tmp_path / 'fifth.py').write_text(FIFTH)
    (tmp_path / 'power.py').write_text(POWER)
    return tmp_path


def called(folder, name, inputs):
    """[(value, trouble)] of build/NAME.o for each row of inputs"""
    (folder / 'caller.c').write_text(CALLER.replace('NAME', name))
    subprocess.run(['gcc', '-O1', '-no-pie', '-o', folder / 'caller', folder / 'caller.c', folder / 'build' / f'{name}.o'], check=True)
    r = subprocess.run([folder / 'caller', *(str(x) for row in inputs for x in [*row, 0, 0, 0, 0, 0, 0][:6])], capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stdout[-200:]
    return [tuple(map(int, l.split())) for l in r.stdout.splitlines()]


# ------------------------------------------------------------ the commands
def test_commands_that_only_read(folder, capsys, monkeypatch):
    """they take the file, and leave nothing in its folder except the picture that was asked for"""
    monkeypatch.chdir(folder)
    assert main(['run', 'fifth.py', 'fifth', '-3']) == 0
    assert main(['run', 'fifth.py', 'fifth', 'n.1 * n.2 ; add']) == 0
    assert main(['check', 'fifth.py']) == 0
    assert main(['draw', 'fifth.py', 'fifth']) == 0
    assert capsys.readouterr().out == '-243\n243\nok   fifth.py\nwrote fifth.svg: 7 boxes\n'
    assert sorted(os.listdir()) == ['fifth.py', 'fifth.svg', 'power.py']


def test_names_and_values_of_python(folder, capsys):
    """a name that the library has is changed in Chyp, and the commands still know it"""
    file = folder / 'names.py'
    file.write_text('def failed(p):\n    a, b = p\n    return (b, a + 1)\n\n\ndef fst(p):\n    return p[0]\n')
    assert main(['run', str(file), 'failed', '(1, (2, -3))']) == 0
    assert main(['run', str(file), 'fst', '(7, 8)']) == 0
    assert capsys.readouterr().out == '((2, -3), 2)\n7\n'
    assert main(['compile', str(file)]) == 1
    assert 'It has failed, fst' in capsys.readouterr().err


STOPS = '''def less(a, b):
    return 1 if a < b else 0


def add(a, b):
    return a + b


def divide(a, b):
    return (a // b, a % b)


def shift(a, b):
    return (a << b, a >> b)


def first(p):
    return p[0]


def steps(a, b, s):
    n = 0
    for i in range(a, b, s):
        n += 1
    return n


def times(n, x):
    out = 0
    for i in range(n):
        out += x
    return out


def minus(a):
    return -a


def lost(a, b):
    c = a // b
    return 7
'''


def test_it_stops_where_python_does(folder, capsys):
    """and where Python would join or compare pairs, which is not translated. It never counts a pair as 0"""
    path = str(folder / 'stops.py')
    (folder / 'stops.py').write_text(STOPS)
    for words in (['less', '(1, 2)', '(3, 4)'], ['less', '1', '(3, 4)'], ['add', '(1, 2)', '3'], ['add', '1', 's.red'], ['divide', '5', '0'], ['shift', '5', '-1'], ['first', '5'],
                  ['steps', '0', '5', '0'], ['steps', '0', '(5, 1)', '1'], ['times', '2', '(1, 2)'], ['minus', '(1, 2)'], ['lost', '1', '0']):
        assert main(['run', path, *words]) == 1, words
        said = capsys.readouterr()
        assert said.out == '' and 'stops.py stopped: it divides by 0, takes a pair' in said.err, words
    for words in (['less', '1', '2'], ['divide', '-7', '2'], ['shift', '5', '1'], ['first', '((1, 2), 3)'], ['steps', '5', '0', '-2'], ['times', '0', '(1, 2)'], ['lost', '1', '2']):
        assert main(['run', path, *words]) == 0
    assert capsys.readouterr().out == '1\n(-4, 1)\n(10, 2)\n(1, 2)\n3\n0\n7\n'


def checks(source, numbers=False):
    return [l.strip() for l in front.small(source, 'f.py', numbers)[1].split('def py_')[0].split('\n') if re.search(r'py_|_known|while|^def (?!stop)', l)]


def test_checks_are_left_out():
    """once for a variable, before the loop, not where the file itself gives numbers, and not for C"""
    gcd = 'def gcd(a, b):\n    while b:\n        a, b = b, a % b\n    return a\n'
    fib = 'def fib(n):\n    return n if n < 2 else fib(n - 1) + fib(n - 2)\n'
    assert checks(gcd) == ['def gcd(a, b):', 'a = py_number(a)', 'b = py_divisor(b)', 'while b:']
    assert checks(fib) == ['def fib(n):', 'n = py_number(n)', 'return fib_known(n)', 'def fib_known(n):', 'return n if n < 2 else fib_known(n - 1) + fib_known(n - 2)']
    assert checks(gcd, True) == ['def gcd(a, b):', 'while b:'] and checks(fib, True) == ['def fib(n):']
    assert checks('def f(x):\n    return x + 1 if type(x) is int else 1 if type(x[0]) is tuple else x[1] * 2\n') == [
        'def f(x):', 'return x + 1 if type(x) is int else 1 if type(py_pair(x)[0]) is tuple else py_number(py_pair(x)[1]) * 2']
    # a program is no function for C, and there a pair comes in
    assert 'write_value(a, world)' in front.small('def f(a):\n    print(a)\n\n\nf((1, 2))\n', 'f.py', True)[1]


def test_a_check_that_always_stops(folder, capsys):
    """compile knows that it is a pair, and the program still compiles"""
    (folder / 'bad.py').write_text('def f(a, b):\n    if a > 3:\n        return (a, b) + 1\n    return a + b\n')
    assert main(['compile', str(folder / 'bad.py')]) == 0
    assert called(folder, 'f', [[1, 2], [4, 2]]) == [(3, 0), (called(folder, 'f', [[4, 2]])[0][0], front.STOP)]


def test_bits_without_a_program(folder, capsys):
    (folder / 'bits.py').write_text('def bits(a, b):\n    return (a & b) + (a | b) * 2 + ((a ^ b) << 1) + (b >> 1)\n')
    assert main(['run', str(folder / 'bits.py'), 'bits', '12', '10']) == 0
    assert capsys.readouterr().out == f'{(12 & 10) + (12 | 10) * 2 + ((12 ^ 10) << 1) + (10 >> 1)}\n'


def test_program_with_main(folder, capsys):
    file = folder / 'hello.py'
    file.write_text('def main():\n    for i in range(3):\n        print(i, i * i)\n\n\nmain()\n')
    assert main(['compile', str(file)]) == 0
    assert subprocess.run([folder / 'build' / 'hello'], capture_output=True).stdout == b'0 0\n1 1\n2 4\n'
    r = subprocess.run([sys.executable, '-m', 'byssus', 'run', str(file)], capture_output=True)
    assert r.stdout == b'0 0\n1 1\n2 4\n', r.stderr


def test_a_side_that_never_runs(folder, capsys):
    """the last loop begins with i = 3, so its first test needs no jump to the end. The assembly has one, and reading it back takes that as it is.
    The program adds a pair to a number, so it stops, as Python does"""
    file = folder / 'sides.py'
    file.write_text('''def f(x, z):
    for z in range(6, 5, x):
        x = 4 + z * z - x if z or type(z) is int else z if type(z) is tuple else z
        if -1 <= x:
            return x + z * z - x
    z -= 7 - -1
    i = 3
    while i > 0:
        i = i - 1
        if type(z) is tuple or i < z:
            y = (2, 8) + (i ^ i)
            a = y + -1 * y - y % (z + y)
        else:
            x = i ^ (x - i)
            z *= x // x
        y, b = x, z & x
        if z < -1:
            return i
    return x % z * (-1 ^ x)


def main(argc, argv):
    print(f(argc, (argc, 1)))
''')
    assert main(['compile', str(file)]) == 0
    r = subprocess.run([folder / 'build' / 'sides'], capture_output=True)
    assert r.returncode == 1 and r.stdout == b'' and b'not supported' in r.stderr


def test_refused(folder, capsys):
    (folder / 'bad.py').write_text('def f(x):\n    return x / 2\n')
    for words in (['run', 'bad.py', 'f', '3'], ['compile', 'bad.py'], ['specialize', 'bad.py', 'f', '3', '--as', 'g'], ['check', 'bad.py'], ['draw', 'bad.py', 'f']):
        assert main([words[0], str(folder / words[1]), *words[2:]]) == 1
        said = capsys.readouterr().err
        assert 'bad.py:2: ' in said and 'use //' in said and 'Nothing was translated' in said
    assert not (folder / 'bad.chyp').exists() and not (folder / 'lib').exists()


def test_a_file_of_somebody_else_stays(folder, capsys):
    (folder / 'fifth.chyp').write_text('# mine\n')
    assert main(['compile', str(folder / 'fifth.py')]) == 1
    assert 'was not made by byssus' in capsys.readouterr().err and (folder / 'fifth.chyp').read_text() == '# mine\n'


def test_functions_only(folder, capsys):
    assert main(['run', str(folder / 'fifth.py')]) == 1
    assert 'functions only' in capsys.readouterr().err
    assert main(['mutate', str(folder / 'fifth.py')]) == 1
    assert 'takes a .chyp file' in capsys.readouterr().err


@gcc
def test_from_python_to_short_assembly(folder, capsys):
    """fifth(x) as it is, and power(n, x) for n = 5, which has a proof"""
    assert main(['compile', str(folder / 'fifth.py')]) == 0
    assert 'struct { long value, trouble; } fifth(long);' in capsys.readouterr().out
    text = (folder / 'build' / 'fifth.s').read_text()
    assert text.count('imulq') == 3 and '\tcall' not in text and '\tpush' not in text
    assert called(folder, 'fifth', [[x] for x in (-3, 0, 2, 6208, 6209)]) == [(-243, 0), (0, 0), (32, 0), (6208 ** 5, 0), called(folder, 'fifth', [[6209]])[0]]
    assert called(folder, 'fifth', [[6209]])[0][1] == 3 and 6208 ** 5 < 2 ** 63 <= 6209 ** 5
    assert main(['specialize', str(folder / 'power.py'), 'power', '5', '--as', 'fast']) == 0
    assert 'proved: fast = n.5 * id ; power' in capsys.readouterr().out
    assert main(['compile', str(folder / 'fast.chyp')]) == 0
    assert called(folder, 'fast', [[-3]]) == [(-243, 0)] and '.loop' not in (folder / 'build' / 'fast.s').read_text()


# ------------------------------------------------------------ functions for C
OTHERS = '''import lib.run
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.2 : 0 -> 1
gen n.42 : 0 -> 1
gen fib : 1 -> 1
gen quote.fib.more : 0 -> 1
gen quote.fib.end : 0 -> 1
gen deep : 1 -> 1
gen quote.deep.more : 0 -> 1
def fib.end = id
def fib.more = copy ; (id * n.1 ; sub ; fib) * (id * n.2 ; sub ; fib) ; add
def fib = copy ; ((id * n.2 ; lt) * quote.fib.end * quote.fib.more ; ite) * id ; run
def deep.more = copy ; (id * n.1 ; sub ; deep) * id ; n.2 * id * id ; id * mod ; sub
def deep = copy ; (id * quote.deep.more * quote.fib.end ; ite) * id ; run
def constant = n.42
def last = del * del * del * del * del * id
def seven = del * last
def two = cons
'''


@gcc
def test_functions_for_c(folder, capsys):
    (folder / 'others.chyp').write_text(OTHERS)
    path = str(folder / 'others.chyp')
    for name in ('fib', 'constant', 'last'):
        assert main(['compile', path, name]) == 0
    said = capsys.readouterr().out
    assert 'long constant(void);' in said and 'long last(long, long, long, long, long, long);' in said
    assert called(folder, 'fib', [[20], [5], [25]]) == [(6765, 0), (5, 0), (75025, 0)]
    assert called(folder, 'constant', [[]])[0][0] == 42
    assert called(folder, 'last', [[1, 2, 3, 4, 5, 6]])[0][0] == 6
    text = (folder / 'build' / 'fib.s').read_text()
    assert 'link it with `gcc -no-pie`' in text and 'stack of its own' in text
    for name, why in (('two', 'only a number can go back to C'), ('seven', 'can take 6'), ('nothing', 'does not define nothing')):
        assert main(['compile', path, name]) == 1
        assert why in capsys.readouterr().err
    assert main(['compile', path, 'last', '--for', 'qemu']) == 1


@gcc
def test_a_call_that_may_stop_is_made(folder, capsys):
    """also if nobody uses its result, and there is a comparison or a `mod` beside it"""
    (folder / 'unused.py').write_text('''def inside(y):
    c, x = y
    return c


def rest(y):
    if y:
        y = inside(y % 8)
        return 4
    return 1


def compared(y):
    z = 5 // (y - 10)
    return 1 if y < 20 else 2
''')
    for name, rows, want in (('rest', [[-5], [0]], [front.STOP, 0]), ('compared', [[10], [11], [30]], [front.STOP, 0, 0])):
        assert main(['compile', str(folder / 'unused.py'), name]) == 0
        assert [trouble for _, trouble in called(folder, name, rows)] == want


def test_the_start_is_read_back():
    """what is written around a function for C is compared too"""
    head = '\t.text\n\t.globl\tf\n\t.type\tf, @function\n'
    good = head + 'f:\n\tpushq\t%rbx\n\tpushq\t%r12\n\tcall\tf.body\n\tpopq\t%r12\n\tpopq\t%rbx\n\tret\n\n'
    texts = {'f.body': '\tmovq\t%rdi, %rbx\n\tmovl\t%ebx, %r12d\n\tmovq\t%rbx, %rax\n\tret\n'}
    starts_alone(good, texts, 'f.body', 'f')
    starts_alone(head + '\n', {'f': '\tmovq\t%rdi, %rax\n\tret\n'}, 'f', 'f')
    swapped = good.replace('\tpopq\t%r12\n\tpopq\t%rbx\n', '\tpopq\t%rbx\n\tpopq\t%r12\n')
    for bad, body in ((swapped, texts), (good.replace('\tpushq\t%rbx\n', '').replace('\tpopq\t%rbx\n', ''), texts), (good.replace('globl\tf', 'globl\tg'), texts),
                      (good.replace('\tret', '\tnop\n\tret'), texts), (good, {'f.body': texts['f.body'] + '\tcmpq\t$stack.floor, %rsp\n'})):
        with pytest.raises(Differs):
            starts_alone(bad, body, 'f.body', 'f')
    with pytest.raises(Differs):
        starts_alone(head, {'f': texts['f.body']}, 'f', 'f')
    assert set(KEEPS).isdisjoint(ARGS)


@gcc
@pytest.mark.parametrize('seed', range(4))
def test_made_up_functions(tmp_path, seed):
    """compiled for C, they give what Python gives, or say that a number does not fit"""
    R, count = random.Random(seed), collections.Counter()
    while count['programs'] < 8:
        source, n = small_program(R)
        try:
            chyp, names = front.translated(source, 'p.py', R.random() < .7)
        except front.Refused:
            count['refused'] += 1
            continue
        count['programs'] += 1
        (tmp_path / 'p.chyp').write_text(chyp)
        name = list(names)[-1]
        rows = [R.choices([0, 1, 2, 3, 5, 10, -4, 77, -1, 2 ** 40], k=n) for _ in range(12)]
        f = small_python(letters(source), careful=True)

        def pairs(row):
            return row[0] if len(row) == 1 else (row[0], pairs(row[1:]))
        want = [answer(f, pairs(row)) for row in rows]
        rows, want = [r for r, w in zip(rows, want) if w[0] in ('answer', 'stops')], [w for w in want if w[0] in ('answer', 'stops')]
        try:
            compile_program(str(tmp_path / 'p.chyp'), 'p', function=names[name])
        except Unsupported as e:
            count['no number' if 'only a number' in str(e) else str(e)] += 1
            continue
        for row, w, (value, trouble) in zip(rows, want, called(tmp_path, 'p', rows)):
            stops = 'struct' in (tmp_path / 'build' / 'p.s').read_text()
            if stops and trouble:
                assert trouble in (3, 4) or trouble == front.STOP and w[0] == 'stops', (source, row)
                count['stopped'] += 1
            else:
                assert ('answer', value) == w, (source, row)
                count['same'] += 1
    print(dict(count))
    assert count['same'] >= 30, count
