"""What takes several steps in C and is one instruction: rotations, single bits, bswap, popcnt, adc and sbb.

Each function is written as gcc -O0 writes it, optimized, and compared with the instructions it should become.
`optimize` has then checked the proof and read its assembly back. Here the result also runs on the processor.
"""
import ctypes
import itertools
import platform
import random
import shutil
import subprocess

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.x86.draw import assemble
from byssus.x86.lines import REGISTER
from byssus.x86.write import Writer
from edges import PLAIN

pytestmark = pytest.mark.skipif(platform.machine() != 'x86_64' or not shutil.which('gcc'), reason='needs gcc on x86-64')
V2, V3 = 'x86-64-v2', 'x86-64-v3'
M = 2**64 - 1
SWAP = 'x = (x >> 8 & 0x00ff00ff00ff00ff) | (x & 0x00ff00ff00ff00ff) << 8; x = (x >> 16 & 0x0000ffff0000ffff) | (x & 0x0000ffff0000ffff) << 16; '
COUNT = ('x = x - (x >> 1 & 0x5555555555555555); x = (x & 0x3333333333333333) + (x >> 2 & 0x3333333333333333); '
         'x = (x + (x >> 4)) & 0x0f0f0f0f0f0f0f0f; ')
WIDE = '(((U)y << 64 | x) {} ((U)w << 64 | z))'
# name: C for f(x, y, z, w), the processor, the instruction it becomes, and what it may not have any more
CASES = {
    'rotate': ('return x << 13 | x >> 51;', '', 'rolq', 'shrq'),
    'rotate, other way round': ('return x >> 51 | x << 13;', '', 'rolq', 'shrq'),
    'rotate with a sum': ('return (x << 13) + (x >> 51);', '', 'rolq', 'shrq'),
    'rotate with xor': ('return (x >> 51) ^ (x << 13);', '', 'rolq', 'shrq'),
    'rotate 32 bits': ('unsigned a = x; return a << 7 | a >> 25;', '', 'roll', 'shrl'),
    'not a rotation': ('return x << 13 | x >> 50;', '', 'orq', 'rolq'),
    'shift two': ('return x << 13 | y >> 51;', '', 'shldq', 'shrq'),
    'set a bit': ('return x | 1UL << y;', '', 'btsq', 'orq'),
    'clear a bit': ('return x & ~(1UL << y);', '', 'btrq', 'andq'),
    'turn a bit around': ('return x ^ 1UL << y;', '', 'btcq', 'xorq'),
    'test a bit': ('return x >> y & 1;', '', 'btq', 'andq'),
    'bytes': (SWAP + 'return x >> 32 | x << 32;', '', 'bswapq', 'andq'),
    'count': (COUNT + 'return x * 0x0101010101010101 >> 56;', V2, 'popcntq', 'imulq'),
    'count on an old processor': (COUNT + 'return x * 0x0101010101010101 >> 56;', '', 'imulq', 'popcntq'),
    'without the lowest bit': ('return x & (x - 1);', V3, 'blsrq', 'andq'),
    'without the lowest bit of a sum': ('x += y; return x & (x - 1);', V3, 'blsrq', 'andq'),
    'the lowest bit': ('return x & -x;', V3, 'blsiq', 'andq'),
    'the lowest bit on an old processor': ('return x & -x;', '', 'andq', 'blsiq'),
    'and not': ('return ~x & y;', V3, 'andnq', 'xorq'),
    'sum of 128 bits': (f'return {WIDE.format("+")} >> 64;', '', 'adcq', 'orq'),
    'difference of 128 bits': (f'return {WIDE.format("-")} >> 64;', '', 'sbbq', 'orq'),
    'compare 128 bits': (f'return {WIDE.format("<")};', '', 'sbbq', 'orq'),
    'add the carry': ('unsigned long s = x + y; return s + (s < x);', '', 'adcq', 'setb'),
    'two that change places': ('while (z > 0) { unsigned long t = x; x = y; y = t; z--; } return x - y * w;', '', 'xchgq', 'pushq'),
    'take away a test': ('return x - (y < z);', '', 'sbbq', 'setb'),
}
NUMBERS = [*PLAIN, 5]


def compiled(path, *flags):
    subprocess.run(['gcc', '-shared', '-fPIC', *flags, str(path), '-o', str(path) + '.so'], check=True)
    f = ctypes.CDLL(str(path) + '.so')
    return f


def has(march):
    """Whether this processor can run it."""
    if not march:
        return True
    with open('/proc/cpuinfo') as f:
        flags = next((l for l in f if l.startswith('flags')), '').split()
    return {'popcnt'} <= set(flags) if march == V2 else {'bmi1', 'bmi2', 'abm'} <= set(flags)


@pytest.mark.parametrize('name', CASES)
def test_becomes_one_instruction(name, tmp_path):
    text, march, new, old = CASES[name]
    # the first argument is known, and not used
    source = tmp_path / 'in.c'
    source.write_text('typedef unsigned __int128 U;\nunsigned long f(unsigned long n, unsigned long x, unsigned long y, '
                      f'unsigned long z, unsigned long w) {{ {text} }}\n')
    subprocess.run(['gcc', '-O0', '-S', '-fno-stack-protector', '-fcf-protection=none', str(source), '-o', str(tmp_path / 'in.s')], check=True)
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    assert main(['optimize', str(tmp_path / 'in.s'), 'f', '7', '--as', 'fast', *(['--march', march] if march else [])]) == 0
    code = (tmp_path / 'fast.s').read_text()
    names = [l.split()[0] for l in code.splitlines() if l.startswith('\t') and l[1] != '.']
    assert new in names and old not in names
    if not has(march):
        return
    before, after = compiled(source).f, compiled(tmp_path / 'fast.s').fast
    before.restype = after.restype = ctypes.c_uint64
    r = random.Random(name)
    for _ in range(300):
        args = [ctypes.c_uint64(r.choice([r.choice(NUMBERS), r.getrandbits(64)])) for _ in range(4)]
        if name == 'test a bit' or 'a bit' in name:
            args[1] = ctypes.c_uint64(args[1].value % 64)           # C does not say what a longer shift does
        if 'change places' in name:
            args[2] = ctypes.c_uint64(args[2].value % 100)
        assert before(7, *args) == after(*args), [a.value for a in args]


# a sum of 128 bits, with a line in between after which the carry flag may be another one
CARRY = """	.globl	f
f:
	addq	%rdx, %rsi
{}	adcq	$0, %rsi
	movq	%rsi, %rax
	ret
"""


@pytest.mark.parametrize('between, fine', [('', True), ('\tleaq\t1(%rsi), %rsi\n', True), ('\tdecq\t%rcx\n', True),
                                           ('.L2:\n', True),
                                           ('\timulq\t%rcx, %rcx\n', False), ('\tshlq\t$3, %rcx\n', False)])
def test_the_carry_flag_is_only_read_where_it_is_known(between, fine, tmp_path, capsys):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'in.s').write_text(CARRY.format(between))
    assert (main(['optimize', str(tmp_path / 'in.s'), 'f', '7', '--as', 'fast']) == 0) == fine
    if not fine:
        out = capsys.readouterr()
        assert ('the box x86_flags_mul64 cannot be written' if 'imul' in between else 'the carry flag, which no instruction gives a value') in out.out + out.err


SWAPS = """	.globl	f
f:
	movq	%rsi, %rax
	movq	%rdx, %r8
	xchg{}
	leaq	(%rax,%r8,2), %rax
	ret
"""


@pytest.mark.parametrize('operands', ['q\t%rax, %r8', 'l\t%eax, %r8d', 'w\t%ax, %r8w', 'b\t%al, %r8b', 'b\t%al, %al'])
def test_xchg(operands, tmp_path):
    (tmp_path / 'in.s').write_text(SWAPS.format(operands))
    before = compiled(tmp_path / 'in.s').f
    before.restype = ctypes.c_uint64
    text, _ = assemble(SWAPS.format(operands), 'f', 'f')
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'f.chyp').write_text(text)
    rt = Runtime(load(str(tmp_path / 'f.chyp')))
    r = random.Random(operands)
    for _ in range(50):
        a, b = r.choice(NUMBERS), r.getrandbits(64)
        assert rt.call('f', [0, a, b]) % 2**64 == before(0, ctypes.c_uint64(a), ctypes.c_uint64(b))


def test_registers_are_set_at_the_same_time():
    """Every way to set four registers from each other."""
    names = ['rax', 'rcx', 'rdx', 'rsi']
    for sources in itertools.product(names, repeat=4):
        e = Writer.__new__(Writer)
        e.lines = []
        e.move([(REGISTER[to], ('r', REGISTER[x])) for to, x in zip(names, sources)])
        has = {n: n for n in names}
        for line in e.lines:
            name, a, b = line.replace('%', '').replace(',', '').split()
            if name == 'xchgq':
                has[a], has[b] = has[b], has[a]
            else:
                has[b] = has[a]
        assert has == dict(zip(names, sources))
