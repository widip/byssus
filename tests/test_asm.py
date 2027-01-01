"""Assembly in and out. compiled/*.s is functions.c as gcc 13 compiled it, and
expected.json is what the compiled functions answered on a real x86-64 processor."""
import json
import os
import shutil

import pytest

from byssus.x86.convention import ARGUMENTS
from byssus.x86.registers import ORDER
from byssus.x86.syntax import AsmError
from byssus.x86.draw import Program, assemble
from byssus.x86.decode import Source
from byssus.check import check_file, quick
from byssus.cli import main
from byssus.x86.emit import cost
from byssus.loader import load
from byssus.x86.optimize import rule_files
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE

HERE = os.path.dirname(os.path.abspath(__file__))
POWER = os.path.join(os.path.dirname(HERE), 'examples', 'assembly', 'power.s')
with open(f'{HERE}/compiled/expected.json') as f:
    EXPECTED = json.load(f)
FUNCTIONS = sorted({c[0] for c in EXPECTED})


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    shutil.copy(POWER, tmp_path)
    return tmp_path


@pytest.mark.parametrize('level', ['O0', 'O1', 'O2'])
def test_compiled_functions_answer_like_the_processor(level, work):
    with open(f'{HERE}/compiled/{level}.s') as f:
        text = f.read()
    for name in FUNCTIONS:
        source, k = assemble(text, name, 'f')
        (work / 'f.chyp').write_text(source)
        prog = load(str(work / 'f.chyp'))
        assert prog.errors == []
        rt = Runtime(prog)
        for f, args, want in EXPECTED:
            if f == name:
                assert deeply(lambda: rt.call('f', args[:max(k, 1)])) == want, (name, args)


def test_optimize_power(work, capsys):
    assert main(['optimize', str(work / 'power.s'), 'power', '5', '--as', 'power5']) == 0
    code = [l.strip() for l in (work / 'power5.s').read_text().splitlines() if l.startswith('\t') and l[1] != '.']
    assert [c.split()[0] for c in code] == ['movq', 'imulq', 'imulq', 'imulq', 'ret']
    assert 'power5 = n.5 * id ; power' in capsys.readouterr().out
    # a wrong program does not pass with the old proof
    p = work / 'power5.chyp'
    p.write_text(p.read_text().replace('x86_mul64', 'x86_add64'))
    assert not quick(lambda: check_file(str(work / 'power5_proof.chyp'))).ok


def test_a_false_rule_is_refuted(work):
    (work / 'more.chyp').write_text('import lib.x86\nrule wrong : id * n.1 ; x86_add64 = x86_low64\n')
    assert not quick(lambda: check_file(str(work / 'more.chyp'))).ok
    for f in rule_files(PRELUDE):
        assert quick(lambda: check_file(str(work / 'lib' / f))).ok


LOOPS = {'O0': ['bits', 'collatz', 'gcd', 'isqrt', 'power'], 'O1': ['bits', 'collatz', 'gcd', 'isqrt', 'power'],
         'O2': ['bits', 'collatz', 'fact', 'gcd', 'isqrt', 'power']}


@pytest.mark.parametrize('level,name', [(l, n) for l in LOOPS for n in LOOPS[l]])
def test_loops_are_kept(level, name, work):
    """The new assembly answers what the processor answered for the old one."""
    shutil.copy(f'{HERE}/compiled/{level}.s', work / 'in.s')
    assert main(['optimize', str(work / 'in.s'), name, '--as', 'fast']) == 0
    source, k = assemble((work / 'fast.s').read_text(), 'fast', 'f')
    (work / 'f.chyp').write_text(source)
    prog = load(str(work / 'f.chyp'))
    rt = Runtime(prog)
    cases = [(args, want) for f, args, want in EXPECTED if f == name]
    assert cases
    for args, want in cases:
        assert deeply(lambda: rt.call('f', args[:k])) == want, args


def test_registers_are_chosen_to_avoid_moves(work):
    shutil.copy(f'{HERE}/compiled/O1.s', work / 'in.s')
    assert main(['optimize', str(work / 'in.s'), 'gcd', '--as', 'fast']) == 0
    loop = (work / 'fast.s').read_text().split('.L3:')[1].split('jne')[0]        # the test is at the end
    assert loop.count('movq') == 2          # not a third one, into rax for idivq
    assert cost('f:\n\tnop\n.L1:\n\tnop\n\tjmp\t.L1\n') == 21


@pytest.mark.parametrize('level, found, size', [('O0', True, 13), ('O0', False, 13), ('O1', False, 9)])
def test_needless_widening_is_removed(level, found, size, work, capsys):
    """With the rules of x86/registers/found.chyp, which are switched off, and without."""
    if found:
        rules = work / 'lib' / 'x86/optimize.chyp'
        text = rules.read_text()
        assert '\n# import lib.x86.registers.found\n' in text
        rules.write_text(text.replace('\n# import lib.x86.registers.found\n', '\nimport lib.x86.registers.found\n'))
    shutil.copy(f'{HERE}/compiled/{level}.s', work / 'in.s')
    assert main(['optimize', str(work / 'in.s'), 'isqrt', '--as', 'fast']) == 0
    assert f'{size} instructions' in capsys.readouterr().out
    assert 'movslq' not in (work / 'fast.s').read_text().split('.L3:')[-1]       # not in the loop


def test_new_rules_are_found_and_proved(work, capsys):
    before = (work / 'lib' / 'x86/registers/found.chyp').read_text()
    assert main(['discover', str(work / 'lib' / 'x86/registers/width.chyp'), '--as', 'found']) == 0
    assert '480 new rules from 141' in capsys.readouterr().out
    after = (work / 'lib' / 'x86/registers/found.chyp').read_text()
    assert [l for l in after.splitlines() if l[:7] == 'rewrite'] == [l for l in before.splitlines() if l[:7] == 'rewrite']
    # one of them as a claim that is not true
    wrong = before.replace('x86_mul64 ; x86_low32 by', 'x86_add64 ; x86_low32 by')
    assert wrong != before
    (work / 'lib' / 'x86/registers/found.chyp').write_text(wrong)
    assert not quick(lambda: check_file(str(work / 'lib' / 'x86/registers/found.chyp'))).ok


def test_where_the_order_of_rules_matters(work, capsys):
    before = sorted(p.name for p in (work / 'lib' / 'x86/registers').iterdir())
    assert main(['discover', str(work / 'lib' / 'x86/registers/width.chyp'), '--orders']) == 0
    out = capsys.readouterr().out
    assert '935 of 2222 overlaps end differently' in out
    assert ('low_load, low64_sar64: x86_load64 * id ; x86_low64 * id ; x86_sar64 ; x86_low64\n'
            '     low_load first: x86_load64 * id ; x86_sar64 ; x86_low64\n'
            '     low64_sar64 first: x86_load64 * id ; x86_sar64\n') in out
    assert sorted(p.name for p in (work / 'lib' / 'x86/registers').iterdir()) == before
    # rules that swap inputs never come to an end
    assert main(['discover', str(work / 'lib' / 'x86/arithmetic/sums.chyp'), '--orders']) != 0
    assert 'applied forever' in ''.join(capsys.readouterr())


def test_each_instruction_is_a_box(work):
    source, _ = assemble((work / 'power.s').read_text(), 'power', 'power')
    assert '\ndef power_line17 = at.line17 ; movq.m8_rbp.rax ; imulq.m32_rbp.rax ; movq.rax.m8_rbp ; go.L3\n' in source
    assert '\ndef power = n.0 * id * id ; sysv_args2 ; enter.power ; sysv_result\n' in source


def test_the_calling_convention(work):
    rt = Runtime(load(str(work / 'lib' / 'x86/control/sysv.chyp')))
    got, wires = rt.call('sysv_args6', [0, 1, 2, 3, 4, 5, 6]), []
    for _ in ORDER[1:]:
        wires.append(got[0])
        got = got[1]
    wires.append(got)
    regs = {r: v for r, v in zip(ORDER, wires) if v}
    assert regs == {**{r: i + 1 for i, r in enumerate(ARGUMENTS)}, 'rsp': -8}
    assert rt.call('sysv_result', list(range(len(ORDER)))) == ORDER.index('rax')


def test_a_result_that_is_a_constant(work, capsys):
    """With every input known, no register of an input is left to read the new assembly back with."""
    (work / 'c.s').write_text('five:\n\tmovl $5, %eax\n\tret\nminus:\n\tmovq %rdi, %rax\n\tsubq %rsi, %rax\n\tret\n')
    for name, given, n in [('five', ['3'], 5), ('five', [], 5), ('minus', ['9', '4'], 5)]:
        assert main(['optimize', str(work / 'c.s'), name, *given, '--as', 'known']) == 0
        code = [c for c in (work / 'known.s').read_text().splitlines() if c.startswith('\t') and not c.startswith('\t.')]
        assert code == [f'\tmovq\t${n}, %rax', '\tret'], code


def test_what_cannot_be_written_is_refused(work, capsys):
    shutil.copy(f'{HERE}/compiled/O1.s', work / 'in.s')
    for name, why in [('look', 'still uses memory'), ('fib', 'not the last step')]:
        assert main(['optimize', str(work / 'in.s'), name, '--as', 'same']) == 1
        assert why in capsys.readouterr().err
        assert not (work / 'same.s').exists()


def test_errors():
    def program(code):
        return Program(Source('f:\n' + code), 'f', False)
    for code, message in [('jmp *%rax\n', 'computed address'), ('call puts\nret\n', 'puts is not defined'),
                          ('addsd %xmm0, %xmm1\nret\n', 'addsd is not supported'), ('movq %rdi, %rax\n', 'past its end')]:
        with pytest.raises(AsmError, match=message):
            program(code)
    with pytest.raises(AsmError, match='flags'):
        assemble('f:\nimulq %rdi, %rsi\nje .L\n.L:\nmovq %rsi, %rax\nret\n', 'f', 'g')
