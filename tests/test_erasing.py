"""Boxes that nobody uses are erased together, by chyp's own `simp`, and what a proof says about it is checked."""
import re
import shutil

import pytest

from byssus.check import check_file, quick
from byssus.diagram import Diagram, term
from byssus.kernel.graph import Graph
from byssus.loader import load
from byssus.prove import Prover, by_lines, erased
from byssus.export import Module
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

PROGRAM = '''import lib.run
gen n.7 : 0 -> 1
gen quote.down : 0 -> 1
gen quote.twice : 0 -> 1
def twice = copy ; add
def sum7 = twice * n.7 ; add
def down.if = (id * quote.down * quote.twice ; ite) * id ; run
def down = copy ; (id * n.1 ; sub) * id ; down.if
def any = copy * id ; id * run ; add
'''


@pytest.fixture
def prover(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'some.chyp').write_text(PROGRAM)
    prog = load(str(tmp_path / 'some.chyp'))
    return Prover(prog, Runtime(prog), Module('out'))


def holds(prover, tmp_path, more=()):
    gens = [f'gen {n} : {a} -> {b}' for n, (a, b) in prover.gens.items() if n != 'n.7']
    path = tmp_path / 'check_this.chyp'
    path.write_text('\n'.join(['import some', 'import lib.laws', *gens, *prover.support, *more]) + '\n')
    r = quick(lambda: check_file(str(path)))
    return r.ok, r


def waste(count: int) -> Graph:
    d = Diagram(1)
    for _ in range(count):
        d.box('del', [d.box('n.7', [])[0]], 0)
    return d.graph(d.inputs)


def test_a_definition_is_erased_by_a_proof_and_not_by_a_rule(prover, tmp_path):
    assert prover.drop('sum7', 1) == 'drop_sum7'
    text = '\n'.join(prover.support)
    assert 'rewrite drop_sum7' in text and 'rewrite drop_twice' in text
    assert not re.search('rule drop_(sum7|twice)', text)
    ok, r = holds(prover, tmp_path)
    assert ok, r


def test_what_runs_an_unknown_program_gets_no_proof(prover):
    prover.drop('any', 2)
    prover.drop('down', 1)
    assert [s.split(' :')[0] for s in prover.support if '; run' not in s][-2:] == ['rule drop_any', 'rule drop_down']


@pytest.mark.parametrize('count', [2, 40, 249, 250, 251, 256])
def test_any_number_is_erased_and_the_last_ones_at_once(prover, tmp_path, count):
    g = start = waste(count)
    assert erased(g) == count
    prover.drop('n.7', 0)
    steps = []
    for _ in range(count):
        g = prover.apply(g, 'drop_n.7', None)
        steps.append((g, 'drop_n.7'))
    proof = f'rewrite gone :\n  {term(start)}' + by_lines(steps)
    assert proof.count(' by ') == max(1, count - 249) and proof.count('simp') == 1
    ok, r = holds(prover, tmp_path, [proof])
    assert ok, r


def test_a_step_that_simp_does_not_finish_is_refused(prover, tmp_path):
    prover.drop('n.7', 0)
    by = 'simp(+nodefs, +nobound, drop_n.7)'
    for left in (term(waste(260)), 'twice * (n.7 ; del)'):
        ok, r = holds(prover, tmp_path, [f'rewrite gone :\n  {left}\n  = id by {by}'])
        assert not ok and not r.errors and [p.name for p in r.proofs if not p.ok] == ['gone']
