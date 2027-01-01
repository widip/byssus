"""checking.py: proofs are judged as Chyp's own checker judges them, in both languages."""
import os
from pathlib import Path

import pytest

from byssus.backed import backend, items
from byssus.checking import checked, said
from byssus.diagram import Unsupported
from byssus.loader import check_proofs, load
from byssus.runtime import deeply
from byssus.specialize import PRELUDE

EXAMPLES = Path(__file__).resolve().parent.parent / 'examples'


@pytest.fixture(autouse=True)
def compared():
    with backend('both'):
        yield


def judged(path):
    """What Chyp says of each proof, and the first step that we refuse, or 0."""
    st = load(str(path)).state
    assert not st.errors, st.errors
    file, names = said(st)
    chyp = {r.name: r.ok for r in check_proofs(st)}
    wrong = {line for _, line, _ in st.errors}                # Chyp goes on without a rule of `simp` that is not there, and says so
    chyp = {n: ok and not wrong & set(lines) for n, lines in names if (ok := chyp.get(n)) is not None}
    return chyp, {names[n - 1][0]: step for n, step in items(deeply(lambda: checked(file)))}


HEAD = '''gen f : 1 -> 1
gen g : 1 -> 1
gen m : 2 -> 1
gen d : 1 -> 2
gen a : 0 -> 1
gen b : 0 -> 1
gen e : 1 -> 0
gen s : 0 -> 0
rule f_g : f = g
rule f_id : f = id
rule ff : f ; f = f
rule ae : a ; e = id0
rule a_b : a = b
rule mm : m * id ; m = id * m ; m
rule swap : f * g = g * f
rule dm : d ; m = id
rule sa : s = a ; e
rule ss : s * s = id0
rule ffm : f * f ; m = m
rule side : f * id = g * f
def h = f ; g
rule gh : g ; f = h
'''


@pytest.fixture
def step(tmp_path):
    def go(text):
        path = tmp_path / 'some.chyp'
        path.write_text(HEAD + text)
        chyp, ours = judged(path)
        assert {n: s == 0 for n, s in ours.items()} == chyp
        return ours
    return go


@pytest.mark.parametrize('left, right, by, holds', [
    ('f ; f', 'g ; f', 'f_g', 1), ('f ; f', 'f ; g', 'f_g', 1), ('f ; f', 'g ; g', 'f_g', 0), ('g', 'f', 'f_g', 0), ('g', 'f', '-f_g', 1), ('g', 'f', 'f_f', 0),
    # the place of a rule that is a wire alone, on either side
    ('g ; f', 'g', 'f_id', 1), ('g ; g', 'g ; f ; g', '-f_id', 1), ('id', 'f', '-f_id', 1), ('f', 'id', 'f_id', 1), ('f * g', 'id * g', 'f_id', 1), ('id * g', 'g * id', '-f_id', 0),
    ('a', 'a ; f', '-f_id', 1), ('e', 'f ; e', '-f_id', 1), ('d', 'd ; f * id', '-f_id', 1), ('d', 'd ; f * f', '-f_id', 0), ('d', 'f ; d', '-dm', 0), ('d', 'd ; m ; d', '-dm', 1),
    # no wires to the outside
    ('a ; e', 'id0', 'ae', 1), ('id0', 'a ; e', '-ae', 1), ('f', 'f * (a ; e)', '-ae', 1), ('f * (a ; e)', 'f', 'ae', 1), ('f * (a ; e) * (a ; e)', 'f', 'ae', 0),
    ('f * (a ; e) * (b ; e)', 'f * (b ; e)', 'ae', 1), ('s * s', 's * (a ; e)', 'sa', 1), ('a ; e', 's', '-sa', 1),
    # crossed wires
    ('m * id ; m', 'id * m ; m', 'mm', 1), ('m * id ; m', 'id * m ; sw ; m', 'mm', 0), ('sw * id ; m * id ; m', 'sw * id ; id * m ; m', 'mm', 1),
    ('d ; sw ; m', 'id', 'dm', 0), ('d ; m', 'id', 'dm', 1), ('d ; f * id ; m', 'f', 'dm', 0),
    # two pieces: next to each other, and not one after the other or in a ring
    ('f * g', 'g * f', 'swap', 1), ('f ; g', 'g ; f', 'swap', 0), ('f * f ; g * g', 'f * g ; f * g', 'swap', 1), ('f * f ; g * g', 'g * f ; f * g', 'swap', 0),
    ('f * id ; m ; g', 'g * id ; m ; f', 'swap', 0), ('d ; f * g ; m', 'd ; g * f ; m', 'swap', 1), ('f * g * f', 'g * f * f', 'swap', 1), ('f * g * f', 'f * f * g', 'swap', 1),
    ('s * s', 'id0', 'ss', 1), ('f * id', 'g * f', 'side', 1), ('f', 'f ; g', 'side', 0), ('f', 'g ; f', 'side', 0), ('f ; f', 'g ; f ; f', 'side', 0),
    # what a definition says
    ('h ; h', 'f ; g ; h', 'h_def', 1), ('f ; f ; g', 'f ; h', '-h_def', 1), ('f ; f', 'h', '-h_def', 0),
])
def test_one_step(step, left, right, by, holds):
    if by == 'f_f':
        by = 'later'
    text = f'rewrite r :\n  {left}\n  = {right} by {by}\nrule later : g = f\n'
    assert step(text) == {'r': 1 - holds}


@pytest.mark.parametrize('left, right, rules, holds', [
    ('f ; f ; f', 'g ; g ; g', 'f_g', 1), ('f ; f ; f', 'f', 'ff', 1), ('f ; f', 'g', 'ff', 0), ('f ; f', 'g', 'ff, f_g', 1), ('f ; g', 'g ; f', 'f_g', 1),
    ('a ; f ; e', 'id0', 'f_id, ae', 1), ('a ; f ; e', 'b ; e', 'a_b, f_id, ae', 1), ('h', 'f ; g', 'h_def', 1), ('h', 'g ; g', 'h_def, f_g', 1), ('h', 'g ; g', 'f_g', 0),
    ('f', 'g', '-f_g', 1), ('a', 'b', 'none', 0), ('s', 'id0', 'ss', 0), ('s * s * s', 's', 'ss', 1), ('f * id ; m', 'm', 'ffm', 0), ('id * f ; m', 'm', 'ffm', 0),
    ('f', 'g', 'f_g, later', 0), ('f', 'f', 'later', 0), ('f ; g', 'g ; f', 'h_def, -gh', 0), ('h', 'g ; f', '-gh', 1), (' * '.join(['a'] * 100), ' * '.join(['b'] * 100), 'a_b', 1),
])
def test_simp(step, left, right, rules, holds):
    got = step(f'rewrite r :\n  {left}\n  = {right} by simp(+nodefs, {rules})\n') if rules != 'none' else step(f'rewrite r :\n  {left}\n  = {right} by simp(+nodefs)\n')
    assert got == {'r': 1 - holds}


@pytest.mark.parametrize('count, flags, holds', [(100, '', 1), (134, '', 0), (134, '+nobound, ', 1), (254, '+nobound, ', 1), (255, '+nobound, ', 1), (256, '+nobound, ', 1), (257, '+nobound, ', 0)])
def test_simp_gives_up(step, count, flags, holds):
    """after 255 rewrites (it does one more, that it doesn't count), and at a diagram of size 400"""
    left = ' * '.join(['(a ; e)'] * count)
    assert step(f'rewrite r :\n  {left}\n  = id0 by simp(+nodefs, {flags}ae)\n') == {'r': 1 - holds}


def test_simp_stops_at_size_400(step):
    for wires, holds in (('', 1), (' * id', 0)):         # 3 for each, and 1 for the wire
        left = ' * '.join(['(a ; e)'] * 133) + wires
        assert step(f'rewrite r :\n  {left}\n  = {wires[3:] or "id0"} by simp(+nodefs, ae)\n') == {'r': 1 - holds}


def test_simp_opens_definitions_in_its_rules(step):
    assert step('rule hh : h = id\nrewrite r :\n  f ; g\n  = id by simp(hh)\n')['r'] == 0
    assert step('rule hh : h = id\nrewrite r :\n  f ; g\n  = id by simp(+nodefs, hh)\n')['r'] == 1
    assert step('rule hh : h = id\nrewrite r :\n  h\n  = id by simp(+nodefs, h_def, hh)\n')['r'] == 0


def test_which_step(step):
    text = 'rewrite r :\n  f ; f\n  = g ; f by f_g\n  = f ; f by {}\n  = f by {}\n'
    assert step(text.format('-f_g', 'ff'))['r'] == 0
    assert step(text.format('-f_g', 'f_g'))['r'] == 3
    assert step(text.format('ff', 'f_g'))['r'] == 2
    assert step('rewrite r :\n  f ; g\n  = (f * id0) ; id ; g\n  = g ; g by f_g\n')['r'] == 1      # Chyp wants a rule for every step
    assert step('rewrite r :\n  f ; g\n  = g\n')['r'] == 1


def test_a_proof_without_steps(step):
    assert step('rewrite r :\n  f\n')['r'] == 1


def test_what_the_loader_never_says():
    """a theorem used as a rule, and a rewrite that claims more than its steps show"""
    f, g = ((3, (((1, (x, ((1, 0), (2, 0)))), 0), ((1, 0), (2, 0)))) for x in 'fg')
    use = 'left', (('rule', (1, 0)), g)
    for kind, holds in (('given', 1), ('theorem', 0), ('other', 0)):
        assert items(checked(((kind, (f, (g, 0))), (('rewrite', (f, (g, (use, 0)))), 0))))[-1] == (2, 1 - holds)
    assert items(checked((('given', (f, (g, 0))), (('rewrite', (f, (f, (use, 0)))), 0)))) == [(2, 2)]


def test_a_rewrite_is_a_rule_after_it(step):
    text = 'rewrite one :\n  f ; f ; f\n  = f ; f by ff\n  = f by ff\nrewrite two :\n  g ; f ; f ; f\n  = g ; f by {}\n'
    assert step(text.format('one')) == {'one': 0, 'two': 0}
    assert step(text.format('ff')) == {'one': 0, 'two': 1}
    assert step(text.format('two')) == {'one': 0, 'two': 1}


@pytest.mark.parametrize('steps, first', [
    ('rewrite LHS\n = g ; f by f_g\n = g ; g by f_g', 0),
    ('rewrite LHS\n = g ; f by f_g', 2),
    ('rewrite LHS\n = g ; f by f_g\nrewrite RHS\n = g ; f by -f_g', 0),
    ('rewrite RHS\n = f ; g by -f_g\n = f ; f by -f_g', 0),
    ('rewrite LHS\n = g ; f by f_g\n = RHS by f_g', 0),
    ('rewrite RHS\n = f ; g by -f_g\n = LHS by -f_g', 0),
    ('rewrite LHS\n = RHS by f_g', 1),
    ('rewrite LHS\n = RHS by simp(+nodefs, f_g)', 0),
    ('rewrite LHS\n = g ; f by f_g\n = g ; g by f_g\n = g ; g', 3),
    ('rewrite LHS\n = g ; f by f_g\n = f ; g by f_g', 2), ('rewrite LHS\n = g ; f by f_g\n = g ; g by f_g\n = g ; f by -f_g', 3),
])
def test_a_theorem(step, steps, first):
    assert step(f'theorem t : f ; f = g ; g\nproof\n{steps}\nqed\n') == {'t': first}


def test_apply_and_types_are_not_known(tmp_path):
    for text in ('theorem t : f = g\nproof\napply simp(+nodefs, f_g)\nqed\n', 'type T\ngen t : T -> T\nrewrite r :\n  t\n  = t\n'):
        (tmp_path / 'some.chyp').write_text(HEAD + text)
        st = load(str(tmp_path / 'some.chyp')).state
        if not st.errors:
            with pytest.raises(Unsupported):
                said(st)


@pytest.mark.parametrize('path', [f'{EXAMPLES}/basics/power5_proof.chyp', f'{EXAMPLES}/basics/ack2_proof.chyp', f'{EXAMPLES}/basics/find112_proof.chyp',
                                  f'{PRELUDE}/category/products/comonoid.chyp', f'{PRELUDE}/x86/flags/choices.chyp', f'{PRELUDE}/machine/unique.chyp'], ids=os.path.basename)
def test_proofs_that_are_shipped(path):
    chyp, ours = judged(os.path.realpath(path))
    assert chyp and all(chyp.values()) and ours == dict.fromkeys(chyp, 0)
