"""The command in Python and the compiled byssus: which one does what. A small script stands for the compiled one here; tests/test_shell.py has the real one."""
import os
import subprocess
import sys
from pathlib import Path

import pytest

from byssus import compiled
from byssus.cli import main

pytestmark = pytest.mark.skipif(sys.platform != 'linux', reason='the compiled byssus is for Linux')
FILE = 'gen add : 2 -> 1\ngen n.1 : 0 -> 1\ndef next = id * n.1 ; add\n'


@pytest.fixture
def stand_in(tmp_path, monkeypatch):
    def write(text):
        made = tmp_path / 'made'
        made.write_text('#!/bin/sh\n' + text)
        made.chmod(0o755)
        monkeypatch.setattr(compiled, 'compiled', lambda: str(made))
    return write


def test_a_definition_runs_there(stand_in, tmp_path, capsys):
    (tmp_path / 'f.chyp').write_text(FILE)
    stand_in('echo "$1 $3 $4"\n')
    assert main(['run', str(tmp_path / 'f.chyp'), 'next', 'n.4']) == 0
    assert capsys.readouterr().out == 'run next n.4\n'


def test_the_runtime_has_the_last_word(stand_in, tmp_path, capsys):
    (tmp_path / 'f.chyp').write_text(FILE)
    stand_in('echo half an answer; echo too large >&2; exit 1\n')
    assert main(['run', str(tmp_path / 'f.chyp'), 'next', f'n.{2 ** 70}']) == 0
    got = capsys.readouterr()
    assert (got.out, got.err) == (f'n.{2 ** 70 + 1}\n', '')


@pytest.mark.parametrize('words', [[], ['f.chyp'], ['f.chyp', '-c', 'n.1'], ['-c', 'n.1']])
def test_the_shell_is_there(stand_in, tmp_path, words):
    stand_in('echo "$#" "$BYSSUS_PYTHON"\n')
    code = f'from byssus import compiled, cli; compiled.compiled = lambda: {str(tmp_path / "made")!r}; cli.main({words!r})'
    done = subprocess.run([sys.executable, '-c', code], capture_output=True, text=True)
    assert done.stdout == f'{len(words)} {sys.executable}\n', done.stderr


def test_only_a_compiled_one_counts(tmp_path, monkeypatch, capsys):
    """The command in Python is called byssus too, and may come first in the PATH: it must not start itself."""
    for name, start in ('a', b'#!/usr/bin/python3\n'), ('b', b'\x7fELF and so on'):
        (tmp_path / name).mkdir()
        (tmp_path / name / 'byssus').write_bytes(start)
        (tmp_path / name / 'byssus').chmod(0o755)
    monkeypatch.setattr(compiled, 'HERE', tmp_path / 'nothing')
    monkeypatch.setattr(compiled.platform, 'machine', lambda: 'x86_64')
    monkeypatch.setenv('PATH', os.pathsep.join([str(tmp_path / 'a'), str(tmp_path / 'b')]))
    assert compiled.compiled() == str(tmp_path / 'b' / 'byssus')
    monkeypatch.setenv('PATH', str(tmp_path / 'a'))
    assert compiled.compiled() is None and main([]) == 2
    assert 'examples/shell' in capsys.readouterr().err


@pytest.mark.parametrize('words, says', [(['compile', 'none.chyp'], 'none.chyp: No such file or directory'), (['compile', 'f.chyp'], 'only the assembly was written')])
def test_what_cannot_be_done_is_one_line_and_a_status(tmp_path, monkeypatch, capsys, words, says):
    (tmp_path / 'f.chyp').write_text((Path(__file__).parent.parent / 'examples/native/hello.chyp').read_text())
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr('platform.machine', lambda: 'aarch64')
    assert main(words) == 1
    err = capsys.readouterr().err
    assert says in err and err.count('\n') == 1


def test_version(capsys):
    with pytest.raises(SystemExit) as end:
        main(['--version'])
    assert end.value.code == 0 and capsys.readouterr().out.startswith('byssus ')
