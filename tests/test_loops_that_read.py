"""Loops that stay in functions that read memory. compiled/loops.c says how loops.s was made."""
import os
import shutil
import subprocess

import pytest

from byssus.cli import main
from byssus.x86.emit import saving

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'compiled')
CHECK = '''
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>
uint64_t FUNCTION(const uint64_t *, size_t), fast(const uint64_t *, size_t);
int main() {
    static uint64_t m[400];
    for (int i = 0; i < 400; i++) m[i] = (i + 1) * 0x9e3779b97f4a7c15;
    for (size_t n = FIRST; n < 30; n++)
        for (int i = 0; i < 90; i++)
            if (FUNCTION(m + i, n) != fast(m + i, n)) return 1;
    puts("equal");
}'''


def optimized(tmp_path, monkeypatch, name, *more):
    monkeypatch.chdir(tmp_path)
    shutil.copy(f'{HERE}/loops.s', tmp_path)
    return main(['optimize', 'loops.s', name, 'id', '--pointer', '1', '--as', 'fast', *more])


@pytest.mark.parametrize('name, first, given', [('sum', 0, False), ('lanes', 1, True)])
def test_same_answers(tmp_path, monkeypatch, capsys, name, first, given):
    assert not optimized(tmp_path, monkeypatch, name, *['--away'] * given)
    assert ('given with --away, not proved' in capsys.readouterr().out) == ('given, not proved' in (tmp_path / 'fast.s').read_text()) == given
    if not shutil.which('gcc') or os.uname().machine != 'x86_64':
        pytest.skip('needs gcc on x86-64')
    (tmp_path / 'main.c').write_text(CHECK.replace('FUNCTION', name).replace('FIRST', str(first)))
    subprocess.run(['gcc', '-o', 'main', 'main.c', 'loops.s', 'fast.s'], check=True)
    assert subprocess.run(['./main'], capture_output=True, text=True).stdout == 'equal\n'


def test_refuses_a_loop_that_reads_its_own_stack(tmp_path, monkeypatch):
    """What `turned` keeps on its stack is read there, so its stores can't be left out."""
    assert optimized(tmp_path, monkeypatch, 'turned', '--away')
    assert not os.path.exists('fast.s')


def test_asks_for_the_condition(tmp_path, monkeypatch, capsys):
    assert optimized(tmp_path, monkeypatch, 'lanes')
    said = capsys.readouterr()
    assert 'say so with --away' in said.out + said.err and not os.path.exists('fast.s')


# lines as placing.py makes them, the first one first: a test, a short way that uses rax, and a way with a loop that uses rbx (10)
def way(*words):
    return [(0, w) for w in words][::-1]


IF, RET = (0, ('if', (1, (0, 1)))), (0, ('ret', 0))


def test_registers_are_saved_where_they_are_needed():
    lines = way(IF, (10, ('mov', ('n', 1))), (0, ('label', 2)), (10, ('x', 0)), (0, ('if', (2, (0, 2)))), RET, (0, ('label', 1)), (1, ('mov', ('n', 0))), RET)
    assert saving(lines) == ([10], 1, {1, 2, 3, 4, 5})
    both = way(IF, (10, ('mov', ('n', 1))), RET, (0, ('label', 1)), (10, ('mov', ('n', 0))), RET)
    assert saving(both) == ([10], 0, set(range(6)))
    # not inside the loop, where they would be saved every time
    loop = way((1, ('mov', ('n', 1))), (0, ('label', 2)), (10, ('x', 0)), (0, ('if', (2, (0, 2)))), RET)
    assert saving(loop)[1] == 0
    # nor where another way comes in later
    meets = way(IF, (10, ('mov', ('n', 1))), (0, ('label', 1)), (1, ('mov', ('n', 0))), RET)
    assert saving(meets)[1] == 0
