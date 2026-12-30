"""`byssus equal` on products that gcc or clang -O3 writes with shifts, sums and `or`."""
import random
import shutil
import subprocess

import pytest

from byssus.check import check_file, quick
from byssus.cli import main
from byssus.loader import Translator, load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

FUNCTIONS = {
    'seven': 'long seven(long x) { return 7 * x; }',
    'minus_five': 'long minus_five(long x) { return -5 * x; }',
    'hundred': 'long hundred(long x) { return 100 * x + 3; }',
    'seven32': 'int seven32(int x) { return 7 * x; }',
    'hundred32': 'unsigned hundred32(unsigned x) { return 100 * x + 3; }',
    'two32': 'int two32(int x, int y) { return 24 * x + 3 * y - x; }',
    'not_a_sum': 'long not_a_sum(long x) { return (4 * x) | 5; }',
}
OPTIONS = ['-fcf-protection=none', '-fno-stack-protector', '-fno-asynchronous-unwind-tables', '-S']


def compiled(compiler, level, code, path):
    if not shutil.which(compiler):
        pytest.skip(f'needs {compiler}')
    (path.parent / 'f.c').write_text(code)
    subprocess.run([compiler, f'-O{level}', *OPTIONS, str(path.parent / 'f.c'), '-o', str(path)], check=True)
    return str(path)


@pytest.mark.parametrize('compiler', ['gcc', 'clang'])
@pytest.mark.parametrize('name', FUNCTIONS)
def test_O0_equals_O3(name, compiler, tmp_path):
    slow, fast = [compiled(compiler, l, FUNCTIONS[name], tmp_path / f'O{l}.s') for l in (0, 3)]
    assert main(['equal', slow, name, fast, name, '--as', 'same', '--back', '--dir', str(tmp_path)]) == 0
    assert quick(lambda: check_file(str(tmp_path / 'same.chyp'))).ok


@pytest.mark.parametrize('one, other', [('7 * x', '6 * x'), ('100 * x + 3', '100 * x + 7'), ('4 * x + 5', '(4 * x) | 5')])
@pytest.mark.parametrize('kind', ['long', 'int'])
def test_others_are_not_equal(one, other, kind, tmp_path, capsys):
    a, b = [compiled('gcc', 3, f'{kind} f({kind} x) {{ return {e}; }}', tmp_path / f'{n}.s') for n, e in (('a', one), ('b', other))]
    assert main(['equal', a, 'f', b, 'f', '--as', 'same', '--dir', str(tmp_path)]) == 1
    assert 'NOT PROVED' in capsys.readouterr().err


def test_the_new_rules_hold():
    """On numbers near the edges, where a wrong rule would show."""
    rng = random.Random(4)
    edge = [0, 1, -1, 3, 4, 31, 32, 33, 63, 64, 100, 2**31, -2**31, 2**32 - 1, 2**62, 2**63 - 1, -2**63, 2**63, 2**64, 2**70]
    count = {True: 0, False: 0}
    prog = load(f'{PRELUDE}/x86/optimize.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    names = [n for n in prog.state.rules if prog.state.where.get(n, ('',))[0].endswith('/equal.chyp') and not n.endswith('_def')]
    assert len(names) > 25
    for name in names:
        rule = prog.state.rules[name]
        sides = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
        n = len(rule.lhs.inputs())
        for _ in range(600):
            args = [rng.choice(edge) if rng.random() < .6 else rng.randrange(-2**63, 2**63) >> rng.randrange(63) for _ in range(n)]
            if 'shl' in name:
                args[1] = rng.randrange(-70, 70)
            if name == 'or_as_sum':
                count[rt.call('x86_disjoint', args[1:]) == 1] += 1
            x = args[-1]
            for a in reversed(args[:-1]):
                x = (a, x)
            left, right = [rt.run_code(s, x) for s in sides]
            assert left == right, (name, args)
    assert min(count.values()) > 20
