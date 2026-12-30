"""The file searcher of examples/search, the largest program here: it compiles, and finds what it should in a small folder."""
import shutil
import subprocess
from pathlib import Path

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE
from test_native import needs_tools

SOURCES = Path(__file__).parent.parent / 'examples' / 'search'
pytestmark = needs_tools
FILES = {'a.txt': 'one\nmutex_lock(x)\nthree\n', 'in/b.c': 'spin_unlock(y);\nPM_RESUME = 12345\n', 'in/c.o': 'mutex_lock(x)\n', '.gitignore': '*.o\n'}


@pytest.fixture(scope='module')
def search(tmp_path_factory):
    d = tmp_path_factory.mktemp('search')
    for f in SOURCES.glob('*.chyp'):
        shutil.copy(f, d)
    shutil.copytree(PRELUDE, d / 'lib')
    assert main(['compile', str(d / 'search.chyp')]) == 0
    there = d / 'there'
    for name, text in FILES.items():
        (there / name).parent.mkdir(parents=True, exist_ok=True)
        (there / name).write_text(text)
    (there / '.git').mkdir()

    def run(*args):
        r = subprocess.run([str(d / 'build' / 'search'), *args], cwd=there, capture_output=True, text=True, timeout=60)
        return sorted(r.stdout.splitlines()), r.returncode
    return run


def test_the_searcher_compiles_and_finds(search):
    assert search('PM_RESUME', 'in') == (['in/b.c:PM_RESUME = 12345'], 0)
    assert search('-n', '[a-z]+_(lock|unlock)\\(', '.') == (['./a.txt:2:mutex_lock(x)', './in/b.c:1:spin_unlock(y);'], 0)
    assert search('-c', '[0-9]{5}', 'in/b.c') == (['1'], 0)
    assert search('-i', 'pm_resume', 'in') == (['in/b.c:PM_RESUME = 12345'], 0)
    assert search('zqzqzq', '.') == ([], 1)
