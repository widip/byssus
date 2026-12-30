"""A proof may open the def of a C function or a Linux call. The def is not what the native program does, so `check` has to name it."""
import shutil

import pytest

from byssus.check import check_file
from byssus.specialize import PRELUDE

FALSE_ON_LINUX = """import lib.laws
import lib.file
gen n.5 : 0 -> 1
gen n.m1 : 0 -> 1
def clib.c.labs = del * n.5 * id
def twice = clib.c.labs ; clib.c.labs
rewrite {}
"""


@pytest.mark.parametrize('proof, assumed', [
    ('labs_is_5 : clib.c.labs\n  = del * n.5 * id by clib.c.labs_def', ['clib.c.labs_def']),
    ('mkdir_fails : linux.mkdir\n  = del * del * n.m1 * id by linux.mkdir_def', ['linux.mkdir_def']),
    ('labs_is_5 : clib.c.labs\n  = del * n.5 * id by simp(fst_cons)', ['clib.c.labs_def']),
    ('same : clib.c.labs ; id * id\n  = clib.c.labs by refl', []),
    ('without : cons ; fst\n  = id * del by fst_cons', [])])
def test_check_names_what_it_believes_of_code_of_others(proof, assumed, tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'a.chyp').write_text(FALSE_ON_LINUX.format(proof))
    r = check_file(str(tmp_path / 'a.chyp'))
    assert r.ok, (r.errors, r.proofs)
    assert r.assumed == assumed
