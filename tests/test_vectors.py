"""Vector instructions against the processor this test runs on, and the SIMD code that clang makes of rapidhash."""
import ctypes
import os
import platform
import random
import shutil
import subprocess

import pytest

from byssus.x86.draw import assemble
from byssus.numbers import signed
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from edges import PLAIN

FILES = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'rapidhash')
TWO = ['paddq', 'pmuludq', 'pxor', 'pand', 'por', 'punpcklqdq', 'punpckhqdq']
# instructions on xmm0 and xmm1 (ymm0 and ymm1), with the result in xmm0 (ymm0)
SSE = [f'{o} %xmm1, %xmm0' for o in TWO] + [
    'pxor 32(%rsi), %xmm0', 'pshufd $238, %xmm1, %xmm0', 'pshufd $85, %xmm0, %xmm0', 'pshufd $0x1b, %xmm0, %xmm0',
    'psrldq $8, %xmm0', 'psrlq $32, %xmm0', 'psrlq $7, %xmm0', 'psllq $9, %xmm0', 'pxor %xmm0, %xmm0',
    'movdqa %xmm1, %xmm0', 'movq %rcx, %xmm0', 'movq %xmm1, %xmm0', 'movq 8(%rsi), %xmm0',
    'movq %xmm1, %rax\nmovq %rax, %xmm0']
AVX = [f'v{o} %ymm1, %ymm0, %ymm0' for o in TWO] + [f'v{o} %xmm0, %xmm1, %xmm0' for o in TWO] + [
    'vpaddq (%rsi), %ymm1, %ymm0', 'vextracti128 $1, %ymm1, %xmm0', 'vextracti128 $0, %ymm1, %xmm0',
    'vpshufd $27, %ymm1, %ymm0', 'vpsrldq $8, %ymm1, %ymm0', 'vpsrlq $32, %ymm1, %ymm0', 'vpsllq $5, %xmm1, %xmm0',
    'vpblendd $170, %ymm1, %ymm0, %ymm0', 'vpblendd $0x36, %ymm0, %ymm1, %ymm0', 'vpbroadcastq %xmm1, %ymm0',
    'vmovdqa %ymm1, %ymm0', 'vmovdqa %xmm1, %xmm0', 'vmovq %rcx, %xmm0', 'vpxor %xmm0, %xmm0, %xmm0',
    'vzeroupper']

def has(flag):
    return platform.machine() == 'x86_64' and shutil.which('gcc') and flag in open('/proc/cpuinfo').read()


def code(text):
    r, v = ('y', 'v') if '%ymm' in text or text.startswith('v') else ('x', '')
    step = 32 if r == 'y' else 16
    return (f'{v}movdqu (%rsi), %{r}mm0\n{v}movdqu {step}(%rsi), %{r}mm1\nmovq 24(%rsi), %rcx\n{text}\n'
            f'{v}movdqu %{r}mm0, (%rdi)\nmovl $0, %eax\nret\n')


@pytest.mark.skipif(not has('avx2'), reason='needs gcc on x86-64 with AVX2')
def test_every_instruction(tmp_path):
    both = SSE + AVX
    whole = '.text\n' + ''.join(f'.globl f{i}\n.type f{i}, @function\nf{i}:\n{code(t)}' for i, t in enumerate(both))
    (tmp_path / 'm.s').write_text(whole + '.section .note.GNU-stack,"",@progbits\n')
    subprocess.run(['gcc', '-shared', '-o', str(tmp_path / 'm.so'), str(tmp_path / 'm.s')], check=True)
    lib = ctypes.CDLL(str(tmp_path / 'm.so'))
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    r = random.Random(1)
    for i, t in enumerate(both):
        # one function in each file: xmm code alone does not look at the upper halves
        text, k_args = assemble(f'.text\n.type f, @function\nf:\n{code(t)}', 'f', 'f', memory=True)
        (tmp_path / 'f.chyp').write_text(text)
        rt = Runtime(load(str(tmp_path / 'f.chyp')))
        for _ in range(12):
            words = [r.choice([r.getrandbits(64), r.getrandbits(64), r.choice(PLAIN), r.choice(PLAIN)]) for _ in range(8)]
            a, out = (ctypes.c_uint64 * 8)(*words), (ctypes.c_uint64 * 4)()
            lib[f'f{i}'](out, a)
            mem = 0
            for k, w in enumerate(words):
                mem = (((8192 + 8 * k, 8), signed(w, 64)), mem)
            m = rt.call('f', [mem, 4096, 8192][:k_args + 1])[1]
            n = 4 if 'v' == t[0] else 2
            got = [rt.call('x86_load64', [4096 + 8 * k, m]) for k in range(n)]
            assert got == [signed(w, 64) for w in out[:n]], t


def equal(work, file, n):
    return main(['equal', f'{FILES}/plain.s', 'hash', file, 'hash', str(n), '--pointer', '2', '--as', 'same', '--dir', str(work)])


def test_shuffle_in_rapidhash(tmp_path):
    """clang reads 16 bytes at once, xors them with a constant from a table, and takes them apart with pshufd."""
    assert equal(tmp_path, f'{FILES}/shuffled.s', 24) == 0


@pytest.mark.parametrize('right, wrong', [('pshufd\t$238', 'pshufd\t$78'), ('pshufd\t$238', 'pshufd\t$68'),
                                          ('4766890152743124950 ', '4766890152743124951 ')])
def test_wrong_shuffles(tmp_path, right, wrong):
    text = open(f'{FILES}/shuffled.s').read()
    at = text.index('.LCPI3_0:')
    assert right in text[at:]
    (tmp_path / 'other.s').write_text(text[:at] + text[at:].replace(right, wrong, 1))
    # 78 also puts the upper half where it is read, so that code is right too
    assert equal(tmp_path, str(tmp_path / 'other.s'), 24) == (0 if wrong.endswith('78') else 1)
