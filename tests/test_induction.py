"""The two induction rules, on random programs: some satisfy a recursion, most do not. Rules with a part missing must fail."""
import pathlib
import random
import re
import shutil

import pytest

from byssus.check import check_file, outcome
from byssus.loader import Translator, load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

EXAMPLES = pathlib.Path(__file__).parent.parent / 'examples' / 'basics'
ID = ('id', 0)


def const(v):
    return ('const', v)


def op(name):
    return ('op', name)


def fork(a, b):
    return ('fork', (a, b))


def then(a, b):
    return ('seq', (a, b))


def program(r, depth=3):
    x = r.random()
    if depth == 0 or x < .25:
        return r.choice([ID, const(0), const(1), const(2), op('fst'), op('snd'), const(-1)])
    if x < .75:
        return then(fork(program(r, depth - 1), program(r, depth - 1)), op(r.choice(['add', 'mul', 'sub', 'cons', 'eq', 'lt'])))
    if x < .85:
        return ('if', (program(r, depth - 1), (program(r, depth - 1), program(r, depth - 1))))
    return then(program(r, depth - 1), program(r, depth - 1))


def table(answers, other):
    """A program that looks its answer up."""
    known = 0
    for k, v in answers.items():
        known = ((k, (v, 0)), known)
    found = then(fork(ID, const(known)), op('assoc'))
    return then(fork(found, ID), ('if', (op('fst'), (then(op('fst'), op('fst')), then(op('snd'), other)))))


def a_list(r):
    out = r.choice([0, 0, 0, 5, 'a'])
    for _ in range(r.randrange(6)):
        out = (r.randrange(3), out)
    return out


def solution(r, rt, kind, g, x, base):
    """The program that satisfies the recursion, or now and then one that does not at one place."""
    answers = {}
    if kind == 'nat':
        v = answers[0] = base
        for m in range(8):
            v = answers[m + 1] = rt.run_code(g, (m, v))
    else:
        items = []
        while type(x) is tuple:
            items.append(x[0])
            x = x[1]
        v = answers[x] = base
        for a in reversed(items):
            v = rt.run_code(g, (a, (x, v)))
            x = (a, x)
            answers[x] = v
    if r.random() < .35:
        answers[r.choice(list(answers))] = r.randrange(5)
    return table(answers, const(r.randrange(9)))


def differences(path, kind, n):
    """On how many of n random h, k, g and x the two sides differ, and how often h(x) = k(x)."""
    prog = load(str(path))
    assert not prog.errors, prog.errors
    rt, r = Runtime(prog), random.Random(1)
    tr = Translator(prog)
    tr.kinds()
    tr.comp_branch.setdefault('?', -1)
    rule = prog.state.rules['induction_' + kind]
    left, right = (tr.translate('?', side) for side in (rule.lhs, rule.rhs))
    wrong = equal = 0
    for _ in range(n):
        g = program(r)
        x = r.randrange(-2, 7) if kind == 'nat' else a_list(r)
        base = r.randrange(4)
        h, k = (solution(r, rt, kind, g, x, b) if r.random() < .8 else program(r)
                for b in (base, base if r.random() < .7 else r.randrange(4)))
        v = (h, (k, (g, x)))
        a = outcome(rt, left, v)
        wrong += a != outcome(rt, right, v)
        equal += a == rt.run_code(k, max(x, 0) if kind == 'nat' else x)
    return wrong, equal


@pytest.fixture
def folder(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


@pytest.mark.parametrize('kind', ['nat', 'list'])
def test_the_rule_holds(folder, kind):
    wrong, equal = differences(folder / 'lib' / 'category' / 'numbers' / 'induction.chyp', kind, 4000)
    assert wrong == 0 and 1000 < equal < 3000


@pytest.mark.parametrize('kind', ['nat', 'list'])
@pytest.mark.parametrize('part', ['base', 'step of h', 'place'])
def test_every_part_is_needed(folder, kind, part):
    path = folder / 'lib' / 'category' / 'numbers' / 'induction.chyp'
    text = path.read_text()
    wires = ' * id' * (4 if kind == 'list' else 3)
    if part == 'base':
        new = text.replace(f'run * run * {kind}.steps ; eq * id ; mul', f'run * run * {kind}.steps ; del * del * id')
    elif part == 'step of h':
        new = re.sub(rf'(?m)^def {kind}\.steps = .*$', f'def {kind}.steps = del{wires} ; {kind}.step', text)
    else:
        new = re.sub(rf'(?m)^def {kind}\.where = .*$', f'def {kind}.where = del * del * del * del * n.0', text)
    assert new != text
    path.write_text(new)
    assert differences(path, kind, 4000)[0] > 0


def test_the_example():
    r = check_file(str(EXAMPLES / 'sum_proof.chyp'))
    assert r.ok and not r.assumed and not r.warnings
    assert 'sum_is_formula' in {p.name for p in r.proofs}


def test_induction_about_a_program_that_may_not_end(folder):
    """The rule drops k and g on one side, and runs them on the other."""
    (folder / 'x.chyp').write_text("""import lib.category.numbers.induction
gen f : 1 -> 1
gen quote.f : 0 -> 1
def f = id * n.1 ; add ; f
let split = copy * copy * copy * copy ; sw[1, 3, 5, 0, 2, 4] * id * id ; copy * copy * id * nat.where * nat ; id * sw[1, 3, 4, 2, 0] * id ; id * id * id * nat * id * id * copy ; id * id * id * id * id * sw * id
rewrite u : id * quote.f * id * id ; id * del * del * nat ; run
  = id * quote.f * id * id ; split ; nat.holds * run * run ; ite by induction_nat
""")
    r = check_file(str(folder / 'x.chyp'))
    assert not r.ok
    assert any('induction_nat only holds for programs that end' in m for _, _, m in r.errors), r.errors


def test_also_in_an_imported_file(folder):
    """`check` forgets the diagrams of an imported proof once its steps hold. This question needs them."""
    split = """copy * copy * copy * copy ; sw[1, 3, 5, 0, 2, 4] * id * id ; copy * copy * id * nat.where * nat ; id * sw[1, 3, 4, 2, 0] * id"""
    split += " ; id * id * id * nat * id * id * copy ; id * id * id * id * id * sw * id ; nat.holds * run * run ; ite"
    left = 'id * quote.f * id * id'
    (folder / 'x.chyp').write_text(f"""import lib.category.numbers.induction
gen f : 1 -> 1
gen quote.f : 0 -> 1
def f = id * n.1 ; add ; f
rewrite u : {left} ; id * del * del * nat ; run
  = {left} ; {split} by induction_nat
  = {left} ; {split} by refl
""")
    (folder / 'y.chyp').write_text(f"import x\nrewrite v : {left} ; id * del * del * nat ; run\n  = {left} ; {split} by u\n")
    for name in 'x.chyp', 'y.chyp':
        r = check_file(str(folder / name))
        assert not r.ok and all(p.ok for p in r.proofs)
        assert any('induction_nat only holds for programs that end' in m for _, _, m in r.errors), r.errors
