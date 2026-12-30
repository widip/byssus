"""Specializing the interpreter of lib/interpreter.chyp to a known program removes the interpreter. So it and the supercompiler agree on
what each kind of program means."""
import pytest

from byssus import specialize as S
from byssus.export import exported
from byssus.files import PRELUDE
from byssus.loader import load
from byssus.runtime import deeply
from byssus.values import Name

FILE = """import lib.run
import lib.interpreter
gen quote.by.table : 0 -> 1
gen quote.fact : 0 -> 1
gen quote.fact.go : 0 -> 1
gen quote.fact.end : 0 -> 1
gen quote.rev : 0 -> 1
gen quote.rev.go : 0 -> 1
gen quote.rev.end : 0 -> 1
gen fact : 1 -> 1
gen rev : 2 -> 1
def fact.go = copy ; id * (id * n.1 ; sub ; fact) ; mul
def fact.end = del ; n.1
def fact = copy ; ((copy ; id * (del ; n.0) ; eq) * quote.fact.end * quote.fact.go ; ite) * id ; run
def rev.go = copy ; (fst ; snd) * (copy ; (fst ; fst) * snd ; cons) ; rev
def rev.end = snd
def rev = cons ; copy ; ((fst ; pairp) * quote.rev.go * quote.rev.end ; ite) * id ; run
# (how . (name . input)): the table is a list of (name . program)
def by.table = copy ; fst * (copy ; (copy ; (snd ; fst) * (fst ; snd ; snd) ; heap.assoc) * (snd ; snd)) ; heap.run.with
let entry = snd ; copy ; id * body ; cons
def table = (quote.fact ; entry) * ((quote.fact.go ; entry) * ((quote.fact.end ; entry) * ((quote.rev ; entry) * ((quote.rev.go ; entry) * ((quote.rev.end ; entry) * n.0 ; cons) ; cons) ; cons) ; cons) ; cons) ; cons
def how = quote.by.table * (quote.heap.run.do * table ; cons) ; cons
# program, input -> answer
def by.name = how * id * id ; heap.run.with
"""


@pytest.fixture(scope='module')
def prog(tmp_path_factory):
    d = tmp_path_factory.mktemp('removed')
    (d / 'lib').symlink_to(PRELUDE)
    (d / 'a.chyp').write_text(FILE)
    p = load(str(d / 'a.chyp'))
    assert not p.errors
    return p


@pytest.mark.parametrize('kind', ['smix', 'smix.runs', 'smix.whole'])
def test_the_interpreter_is_removed(prog, kind):
    rt = S.with_supercompiler(prog, True)

    def run(name, inputs):
        program = rt.quotes[name]
        made = rt.run_code(('call', Name(f'{S.PREFIX}.{kind}')), (rt.quotes['by.name'], program))
        for x in inputs:
            assert rt.run_code(made, x) == rt.call('by.name', [program, x]) == rt.run_code(program, x)
        return exported(made, 'made', ('call', 'by.name', ('D', 0)), drop=True).text('')
    text = deeply(lambda: run('fact', range(12)))
    assert text.count('\ndef ') == 7 and 'heap' not in text.replace('made_heap', '') and 's.' not in text
    deeply(lambda: run('rev', [(0, 0), ((1, 0), 5), ((1, (2, (3, 0))), 0)]))
