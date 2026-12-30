"""Functions of C libraries in a native program: `clib.z.crc32`."""
import shutil
import sqlite3
import subprocess
import zlib
from pathlib import Path

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE
from test_native import needs_tools

pytestmark = [needs_tools, pytest.mark.skipif(not shutil.which('ldconfig') and not Path('/sbin/ldconfig').exists(), reason='needs ldconfig')]
CRC = """import lib.app
gen n.77 : 0 -> 1
def clib.z.crc32  = del * del * del * n.m1 * id
def clib.c.strlen = del * n.m1 * id
let tell = print ; snd
let strlen = id * unpair ; clib.c.strlen * id ; id * cons
let crc = id * id * unpair ; n.0 * id * id * id * id ; clib.z.crc32 * id ; id * cons
# a number that is needed after a call is still there: 77 goes over both
# address, how many bytes, address, world -> CRC, world
let crc.of = id * id * del * id ; crc
def main = del * (id * n.8 ; add) * id ; read.word ; n.77 * copy * id ; id * id * strlen ; id * copy * copy * id ; sw[0, 3, 1, 4, 2, 5] ; add * crc.of ; id * tell ; tell ; n.0 * id ; cons
"""


def compiled(folder, name):
    shutil.copytree(PRELUDE, folder / 'lib', dirs_exist_ok=True)
    return main(['compile', str(folder / (name + '.chyp'))])


def test_functions(tmp_path):
    (tmp_path / 'crc.chyp').write_text(CRC)
    assert compiled(tmp_path, 'crc') == 0
    for text in (b'hello world', b'', bytes(range(1, 256)) * 9):
        out = subprocess.run([tmp_path / 'build' / 'crc', text], capture_output=True, timeout=20)
        assert out.stdout.split() == [b'%d' % zlib.crc32(text), b'%d' % (len(text) + 77)]


@pytest.mark.skipif(not list(Path('/lib/x86_64-linux-gnu').glob('libsqlite3.so.*')), reason='needs SQLite')
def test_sqlite(tmp_path):
    shutil.copy(Path(__file__).parent.parent / 'examples' / 'native' / 'query.chyp', tmp_path)
    assert compiled(tmp_path, 'query') == 0

    def query(sql, file='n.db'):
        return subprocess.run([tmp_path / 'build' / 'query', file, sql], cwd=tmp_path, capture_output=True, text=True, timeout=20)
    assert query('create table t (a, b)').returncode == 0
    assert query("insert into t values ('ñ x', 3), (null, 4)").returncode == 0
    assert query('select * from t order by b').stdout == 'ñ x|3\n|4\n'
    assert sqlite3.connect(tmp_path / 'n.db').execute('select count(*) from t').fetchall() == [(2,)]
    assert query('selec').returncode == 1 and query('select 1', '/nope/x').returncode == 1


def test_not_installed(tmp_path, capsys):
    (tmp_path / 'no.chyp').write_text('import lib.file\ndef clib.nosuchlibrary.f = n.m1 * id\n'
                                      'def main = del * del * (unpair ; clib.nosuchlibrary.f * id ; id * cons)\n')
    assert compiled(tmp_path, 'no') == 1
    assert 'libnosuchlibrary.so is not installed' in capsys.readouterr().err


def test_same_name(tmp_path, capsys):
    (tmp_path / 'same.chyp').write_text('import lib.file\ngen getpid : 1 -> 1\ngen quote.getpid : 0 -> 1\ngen quote.same.end : 0 -> 1\n'
                                        'def clib.c.getpid = n.m1 * id\ndef same.end = snd\n'
                                        'def getpid = unpair ; copy * id ; id * (print ; snd) ; (id * n.1 ; sub ; copy) * id ; (id * quote.getpid * quote.same.end ; ite) * cons ; run\n'
                                        'def main = del * del * (unpair ; clib.c.getpid * id ; id * cons) ; cons ; getpid ; n.0 * id ; cons\n')
    assert compiled(tmp_path, 'same') == 1
    assert 'has the name of the C function getpid' in capsys.readouterr().err
