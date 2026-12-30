"""lib/pure/texts.chyp says what programs look like. These tests compare it with the evaluators."""
import inspect
import re

from byssus.loader import load
from byssus.runtime import Plain, Runtime
from byssus.specialize import PRELUDE
from byssus.walk import drive

FILE = """import lib.pure.texts
def made.pev = pev
def made.comp = comp
def same.pev = sw ; text.const * text.same * id ; text.fork * id ; text.seq
def same.comp = text.seq
"""


def test_pev_and_comp_write_these_texts(tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'a.chyp').write_text(FILE)
    prog = load(str(tmp_path / 'a.chyp'))
    assert not prog.errors
    rt = Runtime(prog)
    for f, y in ((('id', 0), 5), (('op', 'add'), 3), (('seq', (('id', 0), ('id', 0))), (1, 2)), (7, 0)):
        for box in ('pev', 'comp'):
            assert rt.call('made.' + box, [f, y]) == rt.call('same.' + box, [f, y])


def test_the_kinds_of_program_are_the_same_everywhere():
    kinds = {'seq', 'fork', 'const', 'id', 'if', 'op', 'call', 'rec'}
    texts = open(f'{PRELUDE}/pure/texts.chyp').read() + open(f'{PRELUDE}/machine/laws.chyp').read()
    assert set(re.findall(r'^gen s\.(\w+)', texts, re.M)) == kinds - {'op', 'call', 'rec'}
    interpreter = open(f'{PRELUDE}/interpreter.chyp').read()
    assert kinds <= set(re.findall(r'^gen s\.(\w+)', interpreter, re.M))
    assert set(re.findall(r"tag == '(\w+)'", inspect.getsource(drive))) - {'mcall'} == kinds - {'rec'}
    assert "c[0] == 'rec'" in inspect.getsource(Plain.other)
