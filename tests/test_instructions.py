"""Every box of x86.chyp against the processor this test runs on."""
import ctypes
import os
import platform
import random
import shutil
import subprocess

import pytest

from byssus.x86.registers import SUFFIX
from byssus.x86.decode import table
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

pytestmark = pytest.mark.skipif(platform.machine() != 'x86_64' or os.name != 'posix' or not shutil.which('gcc'),
                                reason='needs gcc on x86-64')
SOURCE = {'b': '%cl', 'w': '%cx', 'l': '%ecx', 'q': '%rcx'}
TARGET = {'b': '%al', 'w': '%ax', 'l': '%eax', 'q': '%rax'}
CONDITIONS = ['e', 'ne', 's', 'ns', 'l', 'ge', 'g', 'le', 'b', 'ae', 'a', 'be']
# from the bits of the flags register: carry, zero, sign, overflow
HOLDS = {'e': lambda c, z, s, o: z, 's': lambda c, z, s, o: s, 'l': lambda c, z, s, o: s != o,
         'b': lambda c, z, s, o: c, 'g': lambda c, z, s, o: not z and s == o, 'a': lambda c, z, s, o: not c and not z}
HOLDS.update({n: (lambda f: lambda *a: not f(*a))(HOLDS[p])
              for n, p in [('ne', 'e'), ('ns', 's'), ('ge', 'l'), ('ae', 'b'), ('le', 'g'), ('be', 'a')]})
NUMBERS = [0, 1, -1, 2, 7, 127, 128, 255, 256, -128, 32767, 65535, 2**31 - 1, 2**31, 2**32 - 1, 2**32, -2**31, 2**63 - 1, -2**63]


def text(box):
    """The instruction for a box, on rcx (source), rax (destination) and rdx."""
    if box.startswith(('movs', 'movz')):
        return f'{box} {SOURCE[box[4]]}, {TARGET[box[5]]}'
    base, _, kind = box.partition('.')
    if kind == 'c':
        return text(base)
    if base[:-1] in ('adc', 'sbb'):
        return f'btq $0, %rdx\n{base} {SOURCE[base[-1]]}, {TARGET[base[-1]]}'
    size = base[-1]
    if base.startswith('cmov'):
        return f'testq %rdx, %rdx\ncmovne{size} {SOURCE[size]}, {TARGET[size]}'
    if base in ('cwtl', 'cltq', 'cltd', 'cqto'):
        return base
    if base[:-1] in ('shld', 'shrd'):
        return f'{base} {"%cl" if kind else "$3"}, {TARGET[size].replace("a", "d")}, {TARGET[size]}'
    if base[:-1] in ('shl', 'shr', 'sar'):
        return f'{base} {"%cl" if kind else "$3"}, {TARGET[size]}'
    if base.startswith('lea'):
        return f'{base} (%rcx), {TARGET[size]}'
    if kind == '3':
        return f'{base} $-7, {SOURCE[size]}, {TARGET[size]}'
    if kind == '1' or base[:-1] in ('idiv', 'div'):
        return f'{base} {SOURCE[size]}'
    if base[:-1] in ('inc', 'dec', 'neg', 'not'):
        return f'{base} {TARGET[size]}'
    if base[:-1] in ('andn', 'shlx', 'shrx', 'sarx'):
        return f'{base} {SOURCE[size]}, {TARGET[size].replace("a", "d")}, {TARGET[size]}'
    if base[:-1] == 'rorx':
        return f'{base} $3, {SOURCE[size]}, {TARGET[size]}'
    if base[:-1] == 'mulx':
        return f'{base} {SOURCE[size]}, {TARGET[size]}, {TARGET[size].replace("a", "d")}'
    if base[:-1] == 'bswap':
        return f'{base} {TARGET[size]}'
    if base[:-1] in ('rol', 'ror'):
        return f'{base} %cl, {TARGET[size]}'
    if box == 'imulb':
        return None                          # there is no such instruction
    return f'{base} {SOURCE[size]}, {TARGET[size]}'


WHOLE = load(os.path.join(PRELUDE, 'x86.chyp')).defs         # test_vectors.py has the others
BOXES = [b for b in table() if 'x86.' + b in WHOLE and not b.startswith('if_') and b not in ('set', 'xchg', 'push', 'pop', 'ret', 'near', 'scaled', 'far')
         and text(b)]


@pytest.fixture(scope='module')
def machine(tmp_path_factory):
    """Functions that set rcx, rax and rdx, run one instruction, and give rax, rdx and the flags."""
    d = tmp_path_factory.mktemp('machine')
    code = ['.text']
    for i, b in enumerate(BOXES):
        code.append(f'.globl f{i}\nf{i}:\nmovq %rdi, %r8\nmovq (%r8), %rcx\nmovq 8(%r8), %rax\nmovq 16(%r8), %rdx\n'
                    f'{text(b)}\npushfq\npopq %r9\nmovq %rax, 8(%r8)\nmovq %rdx, 16(%r8)\nmovq %r9, (%r8)\nret')
    code.append('.section .note.GNU-stack,"",@progbits')
    (d / 'm.s').write_text('\n'.join(code) + '\n')
    subprocess.run(['gcc', '-shared', '-o', str(d / 'm.so'), str(d / 'm.s')], check=True)
    lib = ctypes.CDLL(str(d / 'm.so'))

    def run(box, *regs):
        a = (ctypes.c_int64 * 3)(*regs)
        lib[f'f{BOXES.index(box)}'](a)
        return a[1], a[2], [a[0] >> k & 1 for k in (0, 6, 7, 11)]
    return run


def inputs(box, count):
    r = random.Random(box)
    pick = lambda: r.choice([r.choice(NUMBERS), r.randrange(-2**63, 2**63), r.randrange(-300, 300)])
    for _ in range(count):
        src, rax, rdx = pick(), pick(), pick()
        size = box.partition('.')[0][-1]
        if box.startswith(('idiv', 'div')):
            # only divisions that the processor can finish
            bits = SUFFIX[size]
            half = 1 << bits - 1
            wrap = lambda v: (v + half) % (2 * half) - half
            src = wrap(src) or 3
            if box.startswith('div'):
                rdx = 0
            elif r.random() < .5 or abs(src) < 2**20:
                rdx = -1 if wrap(rax) < 0 else 0
                src = 5 if src == -1 else src
            else:
                rdx = wrap(rdx) // 2**(bits - 12)
        if box.startswith('cmov'):
            rdx = r.randrange(2)
        yield src, rax, rdx


@pytest.mark.parametrize('box', BOXES)
def test_box(box, machine, rt):
    b = table()[box]
    base = box.partition('.')[0]
    seen = 0
    for src, rax, rdx in inputs(box, 150):
        got_rax, got_rdx, bits = machine(box, src, rax, rdx)
        if base in ('cwtl', 'cltq', 'cltd', 'cqto'):
            args = [rax]
        elif base.startswith('cmov'):
            args = [rdx, src, rax]
        elif box.endswith('.3'):
            args = [-7, src, rax]
        elif base[:-1] in ('idiv', 'div') or box.endswith('.1'):
            args = [src, rax, rdx]
        elif base[:-1] in ('adc', 'sbb'):
            args = [src, rdx & 1, rax]
        elif base[:-1] in ('andn', 'shlx', 'shrx', 'sarx'):
            args = [src, rdx, rax]
        elif base[:-1] == 'rorx':
            args = [3, src, rax]
        elif base[:-1] == 'mulx':
            args = [src, rdx]
        elif base[:-1] in ('shld', 'shrd'):
            args = [src if box.endswith('.any') else 3, rdx, rax]
        elif base[:-1] in ('shl', 'shr', 'sar') and not box.endswith('.any'):
            args = [3, rax]
        else:
            args = [src, rax][2 - b.ins:]
        out, v = [], rt.call('x86.' + box, args)
        for _ in range(b.outs - 1):
            out.append(v[0])
            v = v[1]
        out.append(v)
        if box.endswith('.c') or base[:-1] == 'bt':
            assert out.pop() == bits[0], (box, args)
        flags = {}
        if len(out) >= 4:
            flags, out = dict(zip(range(len(out) - 4, len(out)), out[-4:])), out[:-4]
        if base in ('cltd', 'cqto'):
            assert out == [got_rdx], (box, args)
        elif len(out) == 2:
            assert out == [got_rax, got_rdx], (box, args)
        elif out:
            assert out == [got_rax], (box, args)
        known = [i for i in flags if i not in b.unset]
        for c in CONDITIONS if known else []:
            if len(known) == 4 or 2 in table()['if_' + c].unread:
                assert rt.call('x86.if_' + c, list(flags.values())) == int(HOLDS[c](*bits)), (box, c, args)
                seen += 1
    assert seen or len(b.unset) >= 4 or b.outs < 4 or b.outs == 5 and box.endswith('.c')


@pytest.fixture(scope='module')
def rt():
    return Runtime(load(os.path.join(PRELUDE, 'x86.chyp')))
