"""The code of `gcc -O0` against that of `gcc -O3`: tables, long code, and the way back."""
import os
import re
import shutil
import subprocess

import pytest

from byssus.x86.draw import assemble
from byssus.check import check_file, quick
from byssus.cli import main
from byssus.diagram import Diagram, term
from byssus.kernel.matcher import find_iso
from byssus.loader import parse_file

# factors that the compiler does not turn into shifts and sums, which has no rule yet
CODE = '''static const long table[4] = {0, 1000003, -777767777, 5};
long pick(long n, const long *p, long x) {
    long r = x;
    for (long i = 0; i < n; i++) r = (r ^ p[i]) * table[i + 1];
    return r;
}
'''


@pytest.fixture
def work(tmp_path):
    if not shutil.which('gcc') or os.uname().machine != 'x86_64':
        pytest.skip('needs gcc on x86-64')
    (tmp_path / 'pick.c').write_text(CODE)
    for level in '03':
        subprocess.run(['gcc', f'-O{level}', '-fcf-protection=none', '-fno-stack-protector', '-fno-asynchronous-unwind-tables',
                        '-S', str(tmp_path / 'pick.c'), '-o', str(tmp_path / f'O{level}.s')], check=True)
    return tmp_path


def equal(work, *more):
    return main(['equal', str(work / 'O0.s'), 'pick', str(work / 'O3.s'), 'pick', '2', '--pointer', '2',
                 '--as', 'same', '--dir', str(work), *more])


def test_both_ways(work):
    assert equal(work, '--back') == 0
    p = work / 'same_back.chyp'
    text = p.read_text()
    assert re.search(r'rewrite same_back :\n  .*O3_pick\n', text) and re.search(r'O0_pick by \S+\n*$', text)
    # one wrong constant in the middle of the walk
    lines = text.splitlines()
    k = next(i for i, l in enumerate(lines) if i > len(lines) // 2 and 'n.1000003 ' in l)
    lines[k] = lines[k].replace('n.1000003 ', 'n.1000004 ', 1)
    p.write_text('\n'.join(lines) + '\n')
    assert not quick(lambda: check_file(str(p))).ok


def test_another_table_is_not_equal(work, capsys):
    s = work / 'O0.s'
    text = s.read_text()
    assert '.quad\t1000003\n' in text
    s.write_text(text.replace('.quad\t1000003\n', '.quad\t1000033\n'))
    assert equal(work) == 1
    assert 'NOT PROVED' in capsys.readouterr().err


def test_terms_draw_the_same_diagram(tmp_path):
    d = Diagram(3)
    a, b, c = d.inputs
    for i in range(45):
        a, b, c = d.box('add', [b, d.value(i % 3)])[0], c, d.box('mul', [a, c])[0]
    d.box('del', [d.box('add', [a, a])[0]], 0)
    g = d.graph([c, a, d.value(1), b, a])
    (tmp_path / 't.chyp').write_text('gen add : 2 -> 1\ngen mul : 2 -> 1\ngen copy : 1 -> 2\ngen del : 1 -> 0\n'
                                     + ''.join(f'gen n.{i} : 0 -> 1\n' for i in range(3)) + f'def t = {term(g)}\n')
    st = parse_file(str(tmp_path / 't.chyp'))
    assert not st.errors
    assert find_iso(st.defs['t'], g)
