"""Dividing 32-bit numbers by numbers that are not known, in `byssus optimize`: idivl and divl. And divq, which nothing did before."""
import os
import random
import subprocess

import pytest

from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.x86.emit import naming, picks
from edges import PLAIN

SOME = [*PLAIN, 5, 9, 10, 100, 1000, 2**32 - 2, 2**32 - 7, 2**32 - 100, 2**33 + 5]
MAIN = """#include <stdio.h>
{both}
int main(void) {{
    unsigned long some[] = {{{some}}};
    int n = sizeof some / sizeof *some;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {{
        unsigned long a = some[i], b = some[j];
        if ((int)b == 0 || (int)b == -1 && (int)a == -2147483647 - 1 || (long)b == -1 && (long)a < -9223372036854775807) continue;       /* these stop the processor */
        if (f({args}) != g({given})) {{ printf("%lx %lx\\n", a, b); return 1; }}
    }}
    return 0;
}}
"""
CASES = {
    'quotient': ('int', 'int a, int b', 'return a / b;', ['cltd', 'idivl']),
    'remainder': ('int', 'int a, int b', 'return a % b;', ['cltd', 'idivl']),
    'no_sign_quotient': ('unsigned', 'unsigned a, unsigned b', 'return a / b;', ['divl']),
    'no_sign_remainder': ('unsigned', 'unsigned a, unsigned b', 'return a % b;', ['divl']),
    'both': ('int', 'int a, int b', 'return a / b + a % b;', ['idivl']),
    'both_no_sign': ('unsigned', 'unsigned a, unsigned b', 'return a / b - a % b;', ['divl']),
    'widened': ('long', 'int a, int b', 'return a / b;', ['idivl', 'movslq']),
    'after_another': ('int', 'int a, int b', 'return (a - 7) / b % (b * b + 3 == 0 ? 5 : 11);', ['idivl']),
    'small': ('unsigned', 'unsigned a, unsigned b', 'return (a & 255) / b;', ['divl']),
    'below_zero': ('int', 'int a, int b', 'return -(a % b) == b;', ['idivl']),
    'mixed': ('long', 'int a, unsigned b', 'return (long)(a / 7) + 100u / b;', ['divl']),
    'greatest_common_divisor': ('unsigned', 'unsigned a, unsigned b', 'while (b) { unsigned t = a % b; a = b; b = t; } return a;', ['divl']),
    'digits': ('unsigned', 'unsigned a, unsigned b', 'unsigned s = 0; b |= 2; while (a) { s += a % b; a /= b; } return s;', ['divl']),
    'long_quotient': ('unsigned long', 'unsigned long a, unsigned long b', 'return a / b;', ['divq']),
    'long_remainder': ('unsigned long', 'unsigned long a, unsigned long b', 'return a % b;', ['divq']),
}


def compiled(folder, back, given, body, level):
    (folder / 'f.c').write_text(f'{back} f({given}) {{ {body} }}\n')
    subprocess.run(['gcc', level, '-S', '-w', '-fno-asynchronous-unwind-tables', '-fcf-protection=none', 'f.c', '-o', 'f.s'], cwd=folder, check=True)


def same_answers(folder, back, given, args='a, b', new=None, new_given='a, b'):
    (folder / 'main.c').write_text(MAIN.format(both=f'{back} f({given}); {back} g({new or given});', some=', '.join(f'{n}ul' for n in SOME), args=args, given=new_given))
    subprocess.run(['gcc', '-w', '-z', 'noexecstack', 'main.c', 'f.s', 'g.s', '-o', 'main'], cwd=folder, check=True)
    done = subprocess.run([folder / 'main'], check=False, capture_output=True, text=True)
    assert done.returncode == 0, done.stdout


@pytest.mark.parametrize('level', ['-O0', '-O2'])
@pytest.mark.parametrize('name', CASES)
def test_dividing_by_an_unknown_number(name, level, tmp_path):
    back, given, body, words = CASES[name]
    compiled(tmp_path, back, given, body, level)
    assert main(['optimize', str(tmp_path / 'f.s'), 'f', '--as', 'g']) == 0
    text = (tmp_path / 'g.s').read_text()
    assert all(f'\t{w}\t' in text or f'\t{w}\n' in text for w in words) and '\tidivq' not in text
    same_answers(tmp_path, back, given)


@pytest.mark.parametrize('known', [1000, 7, -7, 8, -2**31])
@pytest.mark.parametrize('body', ['k / b + k % b', 'b / k - b % k'])
def test_one_of_the_two_is_known(body, known, tmp_path):
    compiled(tmp_path, 'int', 'int k, int b', f'return {body};', '-O2')
    assert main(['optimize', str(tmp_path / 'f.s'), 'f', f'n.{known}'.replace('-', 'm'), 'id', '--as', 'g']) == 0
    if body[0] == 'b' and known in (7, 8, 1000):
        assert 'idiv' not in (tmp_path / 'g.s').read_text()           # a product and shifts
    same_answers(tmp_path, 'int', 'int k, int b', f'{known}, {"b" if known != -2**31 else "(int)b & 65535 | 1"}', 'int b', 'b' if known != -2**31 else '(int)b & 65535 | 1')


# --- the rules that z3 doesn't decide. x86/arithmetic/derived/division32.chyp proves them (test_division_proved.py)
UNDECIDED = {'arithmetic/division32': ['rem_is_short'],
             'registers/width': ['udiv32_wide', 'urem32_wide', 'zero_urem64_l', 'zero_urem64_r']}


@pytest.mark.parametrize('name', UNDECIDED)
def test_the_rules_hold_for_many_numbers(name):
    from byssus.check import outcome
    from byssus.loader import Translator
    prog = load(os.path.join(PRELUDE, 'x86', name + '.chyp'))
    rt, tr, r = Runtime(prog), Translator(prog), random.Random(3)
    tr.kinds()
    tr.comp_branch['?'] = -1
    edges = [s * (n + k) for n in (0, 2**31, 2**32, 2**63, 2**64) for k in (-2, -1, 0, 1, 2, 7) for s in (1, -1)]
    pairs = [(a, b) for a in edges for b in edges] + [(r.randrange(-2**70, 2**70), r.randrange(-2**k, 2**k)) for k in range(1, 71) for _ in range(10)]
    for rule in UNDECIDED[name]:
        left, right = [tr.translate('?', g) for g in (prog.state.rules[rule].lhs, prog.state.rules[rule].rhs)]
        for pair in pairs:
            assert outcome(rt, left, pair) == outcome(rt, right, pair), (rule, pair)


def test_names_of_quotients():
    digest = naming(picks(PRELUDE))
    x, y = 'input 0', 'input 1'

    def of(box, *args):
        return digest('x86_' + box, list(args))
    for box in ('quot32', 'rest32', 'uquot32', 'urest32'):
        whole = of(box, x, y)
        assert whole == of(box, of('low32', x), of('zero32', y)) == of('zero32', whole) != of('low32', whole)
        assert whole != of(box, y, x) and whole != of(box, of('low16', x), y)
    assert of('div', x, y) != of('div', of('low32', x), y) and of('zero32', of('udiv64', x, y)) != of('udiv64', x, y)
    assert len({of(b, x, y) for b in ('quot32', 'rest32', 'uquot32', 'urest32', 'div', 'rem', 'udiv64', 'urem64')}) == 8


@pytest.mark.parametrize('between, fine', [('movl %edi, %eax\n\taddl $3, %esi', True), ('imull %edx, %edi\n\tmovl %edi, %eax', True),
                                           ('movl %edi, %eax\n\tmovl %edi, %edx', False), ('movl %edi, %eax\n.L1:', False), ('movl %edi, %eax\n\tcltd', False)])
def test_where_rdx_is_cleared(between, fine, tmp_path, capsys):
    """gcc puts other instructions between the one that clears edx and divl. None of them may write it, and nothing may jump in between."""
    (tmp_path / 'f.s').write_text(f'\t.text\n\t.globl f\nf:\n\txorl %edx, %edx\n\t{between}\n\tdivl %esi\n\tret\n')
    assert (main(['optimize', str(tmp_path / 'f.s'), 'f', '--as', 'g', 'id', 'id']) == 0) == fine
    assert fine or 'div is only supported after clearing edx' in capsys.readouterr().err
