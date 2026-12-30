"""Functions that read memory and have tests that stay: rapidhash for keys of 0 to 16 bytes, when the length is not known."""
import os
import shutil
import subprocess

import pytest

from byssus.cli import main
from byssus.kernel.matcher import find_iso
from byssus.loader import load

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'compiled')
CHECK = '''
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>
uint64_t hash(size_t, const void *), fast(size_t, const void *);
int main() {
    uint64_t key[4] = {0x0123456789abcdef, 0xfedcba9876543210, 0xdeadbeefcafef00d, 77};
    for (int k = 0; k < 1000; k++, key[k % 4] = key[k % 4] * 0x9e3779b97f4a7c15 + k)
        for (size_t n = 0; n < 17; n++)
            if (hash(n, (char *)key + k % 8) != fast(n, (char *)key + k % 8)) return 1;
    puts("equal");
}'''


def test_c_and_rust_give_one_program(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    parts = {}
    for language in ('c', 'rust'):
        os.mkdir(language)
        shutil.copy(f'{HERE}/short_{language}.s', language)
        assert not main(['optimize', f'{language}/short_{language}.s', 'hash', 'id', '--pointer', '2', '--as', 'fast'])
        rules = load(f'{language}/fast.chyp').state.rules
        parts[language] = {n: r.rhs for n, r in rules.items() if n.startswith('fast') and n.endswith('_def')}
    assert len(parts['c']) == 7 and parts['c'].keys() == parts['rust'].keys()
    assert all(find_iso(g, parts['rust'][n]) for n, g in parts['c'].items())
    if not shutil.which('gcc') or os.uname().machine != 'x86_64':
        pytest.skip('needs gcc on x86-64')
    (tmp_path / 'main.c').write_text(CHECK)
    subprocess.run(['gcc', '-o', 'main', 'main.c', 'c/short_c.s', 'c/fast.s'], check=True)
    assert subprocess.run(['./main'], capture_output=True, text=True).stdout == 'equal\n'
