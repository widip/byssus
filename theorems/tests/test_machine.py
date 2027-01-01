"""The laws of unification/machine.chyp, those of granted/presburger.chyp, and unification/texts/given.chyp are assumed. Here each one that is about values is tried on random numbers, symbols, pairs and lists
with what byssus runs. The rules about running a program, and the two inductions, are not tried here. Needs byssus: the folder above, or installed, and Chyp."""
import os
import random
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.dirname(HERE)]
pytest.importorskip('byssus')
parser = pytest.importorskip('chyp.parser')
from byssus import runtime                       # noqa: E402

TIMES = 3000
TEXT = ''
for file in ('unification/machine.chyp', 'granted/presburger.chyp'):
    with open(os.path.join(HERE, file)) as f: TEXT += f.read().replace('import unification.machine\n', '')
RULES = parser.parse(TEXT, os.path.join(HERE, 'machine.chyp')).rules          # with those of core/programs
num = runtime._num
BOX = {'ite': lambda c, x, y: y if type(c) is int and c == 0 else x, 'cons': lambda a, b: (a, b), 'fst': lambda x: x[0] if type(x) is tuple else 0,
       'snd': lambda x: x[1] if type(x) is tuple else 0, 'pairp': lambda x: int(type(x) is tuple), 'eq': runtime._eq, 'lt': lambda a, b: int(num(a) < num(b)),
       'add': lambda a, b: num(a) + num(b), 'sub': lambda a, b: num(a) - num(b), 'mul': lambda a, b: num(a) * num(b), 'n.0': lambda: 0, 'n.1': lambda: 1, 's.no': lambda: 'no'}


def values(g, given):
    val, todo = dict(zip(g.inputs(), given)), list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        if d.value == 'copy': val.update(dict.fromkeys(d.t, val[d.s[0]]))
        elif d.value != 'del': val[d.t[0]] = BOX[d.value](*(val[v] for v in d.s))
    return [val[v] for v in g.outputs()]


def some(r, deep=2):
    k = r.randrange(9)
    if k < 5 or not deep: return r.randrange(-3, 4) if k < 4 else r.choice((-1, 1)) * r.getrandbits(70)
    return r.choice(('no', 'a')) if k == 5 else (some(r, deep - 1), some(r, deep - 1))


KNOWN = {*BOX, 'copy', 'del'}
LAWS = [n for n, r in RULES.items() if not n.endswith('_def') and all(g.edge_data(e).value in KNOWN for g in (r.lhs, r.rhs) for e in g.edges())]


@pytest.mark.parametrize('law', LAWS)
def test_a_law_of_the_machine(law):
    r, rule = random.Random(law), RULES[law]
    n = len(rule.lhs.inputs())
    for _ in range(TIMES):
        given = [some(r) for _ in range(n)]
        if n > 1 and r.random() < .3: given[r.randrange(n)] = given[r.randrange(n)]
        assert values(rule.lhs, given) == values(rule.rhs, given), given


def test_the_boxes_here_are_those_of_byssus(tmp_path):
    from byssus.loader import load
    from byssus.specialize import PRELUDE
    os.symlink(PRELUDE, tmp_path / 'lib')
    inside = {'ite': 3, 'fst': 1, 'snd': 1, 'pairp': 1, 'cons': 2, 'eq': 2, 'lt': 2, 'add': 2, 'sub': 2, 'mul': 2}
    lines = [f"def try.{b} = {' * '.join(['id'] * n)} ; {b}" for b, n in inside.items()]
    (tmp_path / 'boxes.chyp').write_text('import lib.pure.boxes\nimport lib.machine.boxes\n' + '\n'.join(lines) + '\n')
    program = load(str(tmp_path / 'boxes.chyp'))
    assert not program.errors, program.errors
    rt, r = runtime.Runtime(program), random.Random(1)
    for b, n in inside.items():
        for _ in range(300):
            given = [some(r) for _ in range(n)]
            assert rt.call(f'try.{b}', given) == BOX[b](*given), (b, given)
