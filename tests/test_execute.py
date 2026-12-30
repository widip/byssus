"""Whole programs, run by rewriting: against Linux on the real processor, one line at a time."""
import os
import re
import shutil
import subprocess

import pytest

from byssus.x86.syntax import DATA
from byssus.x86.registers import ORDER
from byssus.check import check_file, quick
from byssus.cli import main
from byssus.files import load_with_rules
from byssus.x86.execute import Execution, Lines
from byssus.runtime import deeply

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = os.path.join(HERE, '..', 'examples', 'linux', 'print_power.c')
PRELUDE = os.path.join(HERE, '..', 'byssus', 'prelude')
FLAGS = ['-fno-stack-protector', '-fno-asynchronous-unwind-tables', '-fcf-protection=none', '-fno-inline',
         '-ffreestanding',
         '-fno-align-functions', '-fno-align-jumps', '-fno-align-loops']    # padding is not in the listing
needs_gcc = pytest.mark.skipif(not shutil.which('gcc') or os.uname().machine != 'x86_64', reason='needs gcc on x86-64')
EXIT = '\tmovl $60, %eax\n\tmovl $7, %edi\n\tsyscall\n'


def follow(text, folder, name='prog', limit=2000):
    shutil.copytree(PRELUDE, os.path.join(folder, 'lib'), dirs_exist_ok=True)

    def go():
        lines = Lines(text, '_start', name)
        path = os.path.join(folder, name + '.chyp')
        with open(path, 'w') as f:
            f.write(lines.text())
        o = Execution(load_with_rules(path, 'lib.laws'), lines, name + '_run')
        o.run_program(limit)
        return o
    return deeply(go)


def natively(text, folder, data=0x500000):
    """The registers before each instruction, what it printed, and the exit status."""
    src, exe, step = [os.path.join(folder, n) for n in ('native.s', 'native', 'step')]
    with open(src, 'w') as f:
        f.write(text)
    subprocess.run(['gcc', '-nostdlib', '-static', '-no-pie', f'-Wl,-Tdata={data:#x}', src, '-o', exe], check=True)
    subprocess.run(['gcc', os.path.join(HERE, 'step.c'), '-o', step], check=True)
    r = subprocess.run([step, exe], capture_output=True, check=True)
    *rows, last = r.stdout.decode().splitlines()
    return [[int(x) for x in row.split()] for row in rows], r.stderr, int(last.split()[1])


def compare(text, folder):
    o = follow(text, folder)
    rows, printed, status = natively(text, folder)
    assert (o.status, b''.join(d for _, d in o.output())) == (status, printed)
    assert len(rows) == len(o.trace)
    top, unset = rows[0][7], set()
    for row, (k, state) in zip(rows, o.trace):
        for i, reg in enumerate(ORDER[:16]):
            # the stack and the data are at other addresses in the model
            if reg not in unset:
                same = [state[i], state[i] + 16 + top, state[i] - DATA + 0x500000]
                assert row[i] in same, (o.lines.src.code[k], reg)
        for ins in o.lines.src.ins[k]:
            unset = unset - set(ins.outs) | set(ins.unset if ins.kind == 'op' else ins.outs)
            if ins.kind == 'syscall':
                unset |= {'rcx', 'r11'}
    return o


@needs_gcc
@pytest.mark.parametrize('level', '0123')
def test_print_power(level, tmp_path):
    out = tmp_path / 'p.s'
    subprocess.run(['gcc', '-O' + level, '-S', *FLAGS, SOURCE, '-o', str(out)], check=True)
    o = compare(out.read_text(), str(tmp_path))
    assert o.output() == [(1, b'243\n')]


@needs_gcc
def test_status_and_two_writes(tmp_path):
    text = '''\t.text
\t.globl _start
_start:
\tmovl $1, %eax
\tmovl $1, %edi
\tleaq hello(%rip), %rsi
\tmovl $3, %edx
\tsyscall
\tmovl %eax, %ebx
\tmovl $1, %eax
\tmovl $2, %edi
\taddq $1, %rsi
\tmovl $2, %edx
\tsyscall
\tmovl $60, %eax
\tleal 300(%rbx), %edi
\tsyscall
\t.data
hello:
\t.byte 104, 105, 200
'''
    o = compare(text, str(tmp_path))
    assert o.output() == [(1, bytes([104, 105, 200])), (2, bytes([105, 200]))]
    assert o.status == (300 + 3) % 256


def test_command_and_kernel(tmp_path, capsys):
    p = tmp_path / 'three.s'
    p.write_text('''\t.text
_start:
\tmovl $1, %eax
\tmovl $1, %edi
\tleaq hi(%rip), %rsi
\tmovl $3, %edx
\tsyscall
''' + EXIT + '''\t.section .rodata
hi:
\t.string "hi\\n"
''')
    assert main(['execute', str(p), '--as', 'short']) == 0
    seen = capsys.readouterr()
    assert seen.out == 'hi\n' and 'exit status 7' in seen.err and 'checked it' in seen.err
    assert main(['execute', str(tmp_path / 'short.s')]) == 0
    assert capsys.readouterr().out == 'hi\n'
    proof = (tmp_path / 'three_run.chyp').read_text()
    main_part = proof[proof.index('theorem '):]
    assert len(re.findall(r' by step_\d+\.', main_part)) == 8
    # a run that says something else is rejected
    assert ' n.104 ' in proof
    (tmp_path / 'three_run.chyp').write_text(proof.replace('n.104 ', 'n.105 '))
    assert not quick(lambda: check_file(str(tmp_path / 'three_run.chyp'))).ok


@pytest.mark.parametrize('body, message', [
    ('\tmovl $39, %eax\n\tsyscall\n', 'system call 39'),
    ('\tmovl $1, %eax\n', 'goes on where there is no code'),
    ('.L1:\n\tjmp .L1\n', 'still running'),
    ('\tsyscall\n' + EXIT, 'system call 0'),
    ('\tmovl $1, %eax\n\tmovl $1, %edi\n\tsyscall\n\tmovq %rcx, %rax\n' + EXIT, 'rcx, which has no value'),
])
def test_refusals(body, message, tmp_path):
    with pytest.raises(Exception, match=re.escape(message)):
        follow('\t.text\n_start:\n' + body, str(tmp_path), limit=20)


def test_optimize_refuses_syscalls(tmp_path, capsys):
    p = tmp_path / 'f.s'
    p.write_text('\t.text\nf:\n\tmovl $60, %eax\n\tsyscall\n\tret\n')
    assert main(['optimize', str(p), 'f', '--as', 'g']) != 0
    assert 'byssus execute' in capsys.readouterr().err


def test_a_program_that_does_not_load_is_not_proved(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'p.chyp').write_text('import lib.run\ngen p : 1 -> 1\ndef p = missing\n')
    (tmp_path / 'p_proof.chyp').write_text('import lib.run\nimport lib.laws\n')
    assert not quick(lambda: check_file(str(tmp_path / 'p_proof.chyp'))).ok
