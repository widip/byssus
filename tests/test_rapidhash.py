"""Functions that read memory through a pointer, on rapidhash as clang and gcc compiled it."""
import os
import shutil
import subprocess

import pytest

from byssus.x86.draw import assemble
from byssus.check import check_file, quick
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE

FILES = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'rapidhash')


@pytest.fixture
def work(tmp_path):
    for f in ('clang.s', 'gcc.s'):
        shutil.copy(f'{FILES}/{f}', tmp_path)
    return tmp_path


def processor(tmp_path, code):
    """What a small C program that includes rapid.c prints."""
    if not shutil.which('gcc') or os.uname().machine != 'x86_64':
        pytest.skip('needs gcc on x86-64')
    (tmp_path / 'main.c').write_text('#include "rapid.c"\n#include <stdio.h>\n' + code)
    subprocess.run(['gcc', '-O1', '-I', FILES, '-o', str(tmp_path / 'main'), str(tmp_path / 'main.c'),
                    *map(str, tmp_path.glob('hash*.s'))], check=True)
    return subprocess.run([str(tmp_path / 'main')], check=True, capture_output=True, text=True).stdout.split()


def test_diagram_answers_like_the_processor(work):
    key = bytes((i * 37 + 11) % 256 for i in range(160))
    lengths = [0, 1, 3, 4, 7, 8, 16, 17, 40, 81, 113, 150]
    want = processor(work, 'int main() { unsigned char k[160]; for (int i = 0; i < 160; i++) k[i] = i * 37 + 11;\n'
                     f'size_t n[] = {{{",".join(map(str, lengths))}}};\n'
                     'for (int i = 0; i < sizeof n / sizeof *n; i++) printf("%ld\\n", (long)rapid(n[i], k, 5)); }')
    memory = 0
    for i in reversed(range(160)):
        memory = (((8192 + i, 1), key[i] - 256 if key[i] > 127 else key[i]), memory)
    shutil.copytree(PRELUDE, work / 'lib')
    for compiler in ('clang', 'gcc'):
        text, _ = assemble((work / f'{compiler}.s').read_text(), 'rapid', 'f', reads=True)
        (work / 'f.chyp').write_text(text)
        rt = Runtime(load(str(work / 'f.chyp')))
        assert [str(deeply(lambda: rt.call('f', [memory, n, 8192, 5]))) for n in lengths] == want


def test_optimize_for_one_length(work, capsys):
    assert main(['optimize', str(work / 'clang.s'), 'hash', '16', '--pointer', '2', '--as', 'hash16']) == 0
    assert 'hash16 = id * n.16 * x86_apart ; hash' in capsys.readouterr().out
    code = [l for l in (work / 'hash16.s').read_text().splitlines() if l.startswith('\t') and l[1] != '.']
    assert len(code) == 12
    got = processor(work, 'uint64_t hash16(const void *);\nint main() { unsigned char k[64]; int bad = 0;\n'
                    'for (int i = 0; i < 64; i++) k[i] = i * 91 + 7;\n'
                    'for (int i = 0; i < 48; i++) bad += hash16(k + i) != rapidhash(k + i, 16); printf("%d", bad); }')
    assert got == ['0']


def test_two_compilers_and_two_functions_agree(work):
    for name, a, f, b, g in [('compilers', 'gcc.s', 'nano', 'clang.s', 'nano'), ('variants', 'clang.s', 'micro', 'clang.s', 'nano')]:
        assert main(['equal', str(work / a), f, str(work / b), g, '6', '--pointer', '2', '--as', name, '--dir', str(work)]) == 0
    p = work / 'variants.chyp'
    p.write_text(p.read_text().replace(' = id * n.6 *', ' = id * n.7 *'))
    assert not quick(lambda: check_file(str(p))).ok


def test_different_functions_are_not_equal(work, capsys):
    # rapidhashNano takes another path from 49 bytes on
    assert main(['equal', str(work / 'clang.s'), 'nano', str(work / 'clang.s'), 'micro', '49', '--pointer', '2',
                 '--as', 'wrong', '--dir', str(work)]) == 1
    assert 'NOT PROVED' in capsys.readouterr().err
    assert not (work / 'wrong.chyp').exists()


def test_a_proof_about_a_broken_program_does_not_pass(work):
    assert main(['optimize', str(work / 'clang.s'), 'hash', '0', '--pointer', '2', '--as', 'none']) in (0, 1)
    proof = str(work / 'none_proof.chyp')
    assert quick(lambda: check_file(proof)).ok
    p = work / 'none.chyp'
    p.write_text(p.read_text().replace('import lib.x86\n', 'import lib.x86\ngen n.0 : 0 -> 1\ndef more = missing\n'))
    assert not quick(lambda: check_file(proof)).ok


@pytest.mark.parametrize('seed', range(3))
def test_order_of_operands_does_not_matter_for_registers(work, seed):
    """The rewriting may leave products and xors in any order. The writer finds one that fits in nine registers."""
    from random import Random
    from byssus.x86 import emit
    from byssus.diagram import Diagram
    from byssus.rewriter import Part
    # seven sums that go on side by side, as for keys above 112 bytes
    rng = Random(seed)
    d = Diagram(2)
    memory, key = d.inputs

    def box(name, a, b):
        return d.box(name, [b, a] if rng.random() < 0.5 else [a, b])[0]

    def load(k):
        return d.box('x86_load64', [d.box('x86_add64', [key, d.value(8 * k)])[0], memory])[0]
    lanes = []
    for lane in range(7):
        s = d.value(10**15 + lane)
        for turn in range(2):
            a = box('x86_xor', load(28 * turn + 2 * lane), d.value(10**17 + lane))
            b = box('x86_xor', load(28 * turn + 2 * lane + 1), s)
            halves = [box('x86_mul64', a, b), box('x86_uhigh64', a, b)]
            s = box('x86_xor', *halves)
        lanes += halves
    end = lanes.pop()
    for s in lanes:                      # worked out from the left, all fourteen would wait for the end
        end = d.box('x86_xor', [s, end])[0]
    g = d.graph([end])
    text = emit.assembly([Part('lanes', g, [], [], g)], emit.picks(), reads=True)
    assert text.count('mulq') == 14
