"""lib/category/: the laws after Selinger's survey."""
import pathlib
import shutil

import pytest

from byssus.check import check_file
from byssus.specialize import PRELUDE


@pytest.mark.parametrize('name, proved, tested', [
    ('symmetric/laws', 6, 0), ('products/comonoid', 47, 4), ('products/pair', 2, 2), ('lens/pair', 6, 0), ('lens/word', 3, 0),
    ('traced/turned', 1, 0), ('numbers/induction', 8, 5), ('numbers/order', 14, 4), ('../machine/limits', 12, 0), ('numbers/counting', 1, 2), ('numbers/counting_laws', 0, 5),
    ('numbers/counted_laws', 0, 5)])
def test_the_laws(name, proved, tested):
    r = check_file(str(pathlib.Path(PRELUDE, 'category', name + '.chyp')))
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert (len({p.name for p in r.proofs}), r.tested) == (proved, tested)


def test_an_array_place_is_no_lens(tmp_path):
    """Outside the array there is nothing to put a number into."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    f = tmp_path / 'a.chyp'
    f.write_text("""import lib.array
rule put_get : copy * id * id ; id * (sw[2, 0, 1] ; array.put) ; sw ; array.at = del * id * del
""")
    assert any('put_get is false' in m for _, _, m in check_file(str(f)).errors)
