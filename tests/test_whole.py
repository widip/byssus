"""Registers of 16 bytes as one number (prelude/x86/vector/whole.chyp), and functions that call each other in a circle."""
import random

import pytest

from byssus.cli import main
from test_native import folder, native, needs_tools, reference  # noqa: F401

HEAD = '''import lib.run
import lib.process
import lib.x86.vector.whole
import lib.x86.pick_checked
'''
VECTORS = HEAD + '''
# which argument, argv, world -> its first 16 bytes
def text = add * copy ; id * fst * fst ; x86.movq.load * id ; id * n.0 * id ; x86.movdqu.load.at
def first = n.8 * id * id ; text
def second = n.16 * id * id ; text
def texts = copy * copy ; id * sw * id ; first * second
'''
CIRCLE = HEAD + '''
gen even : 1 -> 1
gen odd : 1 -> 1
gen quote.even.more : 0 -> 1
gen quote.odd.more : 0 -> 1
gen quote.even.end : 0 -> 1
gen quote.odd.end : 0 -> 1
def even.more = id * n.1 ; sub ; odd
def odd.more = id * n.1 ; sub ; even
def even.end = del ; n.1
def odd.end = del ; n.0
def even = copy ; (id * quote.even.more * quote.even.end ; ite) * id ; run
def odd = copy ; (id * quote.odd.more * quote.odd.end ; ite) * id ; run
'''


@needs_tools
@pytest.mark.parametrize('box', ['pcmpeqb', 'por', 'pand'])
def test_sixteen_bytes(folder, box):
    path = folder / 'whole.chyp'
    path.write_text(VECTORS + f'def main = del * id * copy ; (texts ; x86.{box}.x ; x86.pmovmskb.x) * id ; print\n')
    assert main(['compile', str(path)]) == 0
    r = random.Random(1)
    for _ in range(12):
        a = ''.join(r.choice('abé') for _ in range(20))
        b = ''.join(c if r.random() < .6 else r.choice('abé') for c in a)
        assert native(path, a, b) == reference(path, a, b), (a, b)


AVX2 = pytest.mark.skipif('avx2' not in open('/proc/cpuinfo').read(), reason='needs a processor with AVX2')


@needs_tools
@AVX2
@pytest.mark.parametrize('boxes', ['x86.vpcmpeqb.y', 'x86.vpor.y', 'x86.vpand.y', 'copy * id ; id * x86.vpcmpeqb.y ; x86.vpor.y', 'x86.vpshufb.y',
                                   'copy * id ; id * x86.vpshufb.y ; x86.vpcmpeqb.y', 'x86.vpsrlw.four.y * id ; copy * id ; id * x86.vpshufb.y ; x86.vpcmpeqb.y'])
def test_thirty_two_bytes(folder, boxes):
    path = folder / 'broad.chyp'
    path.write_text(VECTORS.replace('vector.whole', 'vector.broad').replace('movdqu', 'vmovdqu') +
                    f'def main = del * id * copy ; (texts ; {boxes} ; x86.vpmovmskb.y) * id ; print\n')
    assert main(['compile', str(path)]) == 0
    assert 'vzeroupper' in (folder / 'build' / 'broad.s').read_text()
    r = random.Random(2)
    for _ in range(10):
        a = ''.join(r.choice('abé') for _ in range(36))
        b = ''.join(c if r.random() < .6 else r.choice('abé') for c in a)
        assert native(path, a, b) == reference(path, a, b), (a, b)


@needs_tools
@AVX2
@pytest.mark.parametrize('box', ['vpcmpeqb', 'vpor'])
def test_thirty_two_bytes_from_memory(folder, box):
    """The second text is not loaded first."""
    path = folder / 'memory.chyp'
    path.write_text(VECTORS.replace('vector.whole', 'vector.broad').replace('movdqu', 'vmovdqu') + f'''
def where = add * fst ; x86.movq.load
def main = del * copy * copy ; id * id * copy * copy ; id * sw * id * id * id ; first * (n.16 * id * id ; where) * fst * id ; id * id * n.0 * id * id ; x86.{box}.load.at * id ; x86.vpmovmskb.y * id ; print
''')
    assert main(['compile', str(path)]) == 0
    assert '(' in next(l for l in (folder / 'build' / 'memory.s').read_text().split('\n') if l.strip().startswith(box))
    for a, b in (('a' * 40, 'ab' * 20), ('é' * 20, 'x' * 40), ('abc' * 12, 'abc' * 12)):
        assert native(path, a, b) == reference(path, a, b), (a, b)


def test_sixteen_and_thirty_two_do_not_mix(folder, capsys):
    path = folder / 'mixed.chyp'
    path.write_text(VECTORS.replace('vector.whole', 'vector.broad') + 'def main = del * id * copy ; (texts ; x86.vpand.y ; x86.vpmovmskb.y) * id ; print\n')
    assert main(['compile', str(path)]) != 0
    assert 'has not 32 bytes' in capsys.readouterr().err


@needs_tools
def test_a_circle_of_functions(folder):
    path = folder / 'circle.chyp'
    path.write_text(CIRCLE + 'def main = one.argument ; even * id ; print\n')
    assert main(['compile', str(path)]) == 0
    for n in (0, 1, 2, 7, 1000):
        assert native(path, str(n)) == reference(path, str(n))
    assert native(path, '100000001')[1].strip() == b'0'           # a loop, not the stack


def test_no_sixteen_bytes_across_a_call(folder, capsys):
    """A function may change these registers, so this has to be refused."""
    path = folder / 'across.chyp'
    path.write_text(CIRCLE + VECTORS[len(HEAD):] + '''
def main = del * id * copy ; (texts ; id * copy ; (x86.pand.x ; x86.pmovmskb.x ; even) * id ; sw ; (copy ; x86.pcmpeqb.x ; x86.pmovmskb.x) * id ; add) * id ; print
''')
    assert main(['compile', str(path)]) != 0
    assert 'needs a number of 16 bytes after call.' in capsys.readouterr().err
