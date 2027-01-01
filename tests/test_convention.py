"""Which register an argument is in is said once, in Chyp, and everything reads it there."""
import glob
import os
import re
import subprocess

import pytest

from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.x86.convention import ARGUMENTS, SYSTEM, order
from byssus.x86.native import ARGS
from byssus.x86.registers import ORDER

HERE = os.path.dirname(os.path.abspath(__file__))


def outputs(name, args, file):
    rt = Runtime(load(f'{PRELUDE}/x86/{file}.chyp'))
    x, out = rt.call(name, args), []
    while len(out) < len(ORDER) - 1:
        out.append(x[0])
        x = x[1]
    return dict(zip(ORDER, [*out, x]))


def test_the_order_is_that_of_the_diagrams():
    """Running the definitions puts each number in the register that is said, for every number of arguments."""
    assert ARGUMENTS == ('rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9') and SYSTEM == ('rax', 'rdi', 'rsi', 'rdx', 'r10', 'r8', 'r9')
    for n in range(7):
        got = outputs(f'sysv_args{n}', [5, *range(11, 11 + n)], 'control/sysv')
        assert [got[r] for r in ARGUMENTS] == [*range(11, 11 + n)] + [0] * (6 - n) and got['mem'] == 5
        assert order('control/sysv', f'sysv_args{n}') == ARGUMENTS[:n]
    got = outputs('linux_args6', [5, *range(11, 18)], 'system/convention')
    assert [got[r] for r in SYSTEM] == [*range(11, 18)] and got['mem'] == 5
    assert tuple(ARGS[:6]) == ARGUMENTS and len(set(ARGS)) == 8


def test_python_has_no_list_of_its_own():
    for path in glob.glob(os.path.join(os.path.dirname(HERE), 'byssus', '**', '*.py'), recursive=True):
        with open(path) as f:
            assert not re.search(r"'rdi',\s*'rsi'", f.read()), path


def test_gcc_agrees(tmp_path):
    """A function of six arguments that gcc compiles, read as ours are."""
    text = subprocess.run(['gcc', '-O1', '-S', '-x', 'c', '-', '-o', '-'], capture_output=True, text=True,
                          input=''.join(f'long f{i}({", ".join(f"long a{k}" for k in range(6))}) {{ return a{i}; }}\n' for i in range(6))).stdout
    if not text:
        pytest.skip('gcc is not here')
    assert re.findall(r'movq\t%(\w+), %rax\n', text) == list(ARGUMENTS)


def test_another_order_in_chyp_is_another_order_in_the_program(tmp_path, monkeypatch):
    """The compiler has no other source: with the first two turned around in sysv.chyp, so they are in what it reads."""
    with open(f'{PRELUDE}/x86/control/sysv.chyp') as f:
        text = f.read()
    (tmp_path / 'x86' / 'control').mkdir(parents=True)
    (tmp_path / 'x86' / 'control' / 'turned.chyp').write_text(text.replace('def sysv_args6 = sw[4, 3, 2, 1, 5, 6, 0]', 'def sysv_args6 = sw[4, 3, 1, 2, 5, 6, 0]'))
    monkeypatch.setattr('byssus.x86.convention.PRELUDE', str(tmp_path))
    assert order('control/turned', 'sysv_args6') == ('rsi', 'rdi', 'rdx', 'rcx', 'r8', 'r9')
