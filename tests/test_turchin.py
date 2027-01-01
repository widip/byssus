"""What Turchin's supercompiler has and a partial evaluator has not: it ends, it learns from tests, and it follows a call
together with what waits for its result."""
import itertools
import os
import random
import re
import shutil
from typing import Any

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE, specialize, with_supercompiler
from byssus.values import Name

from test_native import RECURSIVE, random_definitions
from test_supercompiler import left, value

GROWS = '''import lib.run
import lib.list
gen quote.up.more : 0 -> 1
gen quote.down.more : 0 -> 1
gen quote.pick : 0 -> 1
gen quote.never : 0 -> 1
gen quote.itself : 0 -> 1
gen up : 1 -> 1
gen down : 1 -> 1
gen never : 1 -> 1
def pick = fst
def up.more = unpair ; (id * n.1 ; add) * snd ; cons ; up
def up = copy ; ((snd ; pairp) * quote.up.more * quote.pick ; ite) * id ; run
def count = cons ; up                                          # (n, list) -> n + how many items
def down.more = unpair ; (id * n.1 ; sub) * snd ; cons ; down
def down = copy ; ((snd ; pairp) * quote.down.more * quote.pick ; ite) * id ; run
def less = cons ; down
def turned = sw ; cons ; list.turn.onto                        # the list grows
def never = copy ; (fst ; id * n.1 ; add) * snd ; cons ; never
def asks = cons ; copy ; ((snd ; pairp) * quote.never * quote.pick ; ite) * id ; run
def itself = copy ; fst * id ; run                             # (p . x) -> p(p . x)
def again = del * del ; quote.itself * n.0 ; cons ; itself
def sorts = cons ; list.merge
'''


@pytest.fixture(scope='module')
def grows(tmp_path_factory):
    folder = tmp_path_factory.mktemp('grows')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'grows.chyp').write_text(GROWS)
    rt = with_supercompiler(load(str(folder / 'grows.chyp')), whole=True)
    assert rt.prog.errors == []
    return rt


def items(xs: Any) -> Any:
    out: Any = 0
    for x in reversed(list(xs)):
        out = (x, out)
    return out


@pytest.mark.parametrize('whole', [False, True])
@pytest.mark.parametrize('name, known, most', [
    ('count', 0, 2), ('less', 5, 2), ('less', 300, 2), ('turned', 0, 6), ('sorts', items([1, 2, 3]), 80)])
def test_what_grows_becomes_an_input(grows, name, known, most, whole):
    p = deeply(lambda: specialize(grows, name, [known], whole=whole))
    assert left(p)[0] <= (most if not whole else 160)
    for n in 0, 1, 2, 7, 80:
        x = items(range(n)) if name != 'sorts' else (items(range(n % 9)), items([]))
        assert grows.run_code(p, x) == grows.call(name, [known, x])


@pytest.mark.parametrize('whole', [False, True])
def test_a_program_that_never_ends_can_be_specialized(grows, whole):
    p = deeply(lambda: specialize(grows, 'asks', [3], whole=whole))
    assert grows.run_code(p, 0) == 3
    deeply(lambda: specialize(grows, 'again', [3], whole=whole))
    if not whole:
        deeply(lambda: specialize(grows, 'asks', [3], runs=True))


def test_the_generalized_program_is_proved(tmp_path, capsys):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'p.chyp').write_text(GROWS[:GROWS.index('def turned')].replace('import lib.list\n', 'import lib.pure.wires\n')
                                     .replace('gen quote.never : 0 -> 1\n', '').replace('gen quote.itself : 0 -> 1\n', '').replace('gen never : 1 -> 1\n', ''))
    assert main(['specialize', str(tmp_path / 'p.chyp'), 'count', 'n.0', '--as', 'size']) == 0
    assert 'proved: size = n.0 * id ; count' in capsys.readouterr().out
    assert main(['specialize', str(tmp_path / 'p.chyp'), 'count', 'n.0', '--as', 'size2', '--whole', '--no-proof']) == 0
    made = Runtime(load(str(tmp_path / 'size2.chyp')))
    assert made.call('size2', [items('abc')]) == 3


def compared(rt, p, x):
    """The answer of a specialized program, and how many times it compared."""
    defs, (params, block) = p[1]
    table = {}
    while defs:
        (key, d), defs = defs
        table[key] = d
    eqs = 0

    def form(s, e):
        return s[1] if s[0] == 'S' else e[s[1]] if s[0] == 'D' else (form(s[1][0], e), form(s[1][1], e))

    def bind(s, v, e):
        if s[0] == 'D':
            e[s[1]] = v
        elif s[0] == 'P':
            a, b = v if type(v) is tuple else (0, 0)
            bind(s[1][0], a, e)
            bind(s[1][1], b, e)
        return e

    def run(b, e):
        nonlocal eqs
        steps, result = b
        todo = []
        while steps:
            step, steps = steps
            todo.append(step)
        for k, (tag, a) in reversed(todo):
            if tag == 'op':
                eqs += a[0] == 'eq'
                e[k] = rt.op(a[0], form(a[1], e))
            elif tag == 'call':
                ps, inner = table[a[0]]
                e[k] = run(inner, bind(ps, form(a[1], e), {}))
            else:
                e[k] = run(a[1][0] if form(a[0], e) != 0 else a[1][1][0], dict(e))
        return form(result, e)
    return run(block, bind(params, x, {})), eqs


def test_a_plain_search_becomes_morris_and_pratt(tmp_path):
    """The usual test for a supercompiler: match.chyp tries every position. With the pattern known, no item of the text is
    compared more than twice, whatever the pattern."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    shutil.copy(os.path.join(os.path.dirname(PRELUDE), '..', 'examples', 'basics', 'match.chyp'), tmp_path / 'match.chyp')
    rt = with_supercompiler(load(str(tmp_path / 'match.chyp')), whole=True)
    for pattern in [1, 1, 2], [1, 2, 1, 2, 3], [1] * 9 + [2]:
        text = (pattern[:1] * 30 + pattern[:-1] * 4 + [9]) * 3

        def both(whole):
            p = specialize(rt, 'match', [items(pattern)], whole=whole)
            return p, compared(rt, p, items(text))
        p, (answer, few) = deeply(lambda: both(True))
        _, (same, many) = deeply(lambda: both(False))
        assert answer == same == 0
        assert few <= 2 * len(text)
        assert len(pattern) < 10 or many > 6 * len(text)
        for x in itertools.product([1, 2, 3], repeat=5):
            xs = items([*pattern[:3], *x, *pattern[1:]])
            assert rt.run_code(p, xs) == rt.call('match', [items(pattern), xs])


def test_a_failed_test_is_not_repeated(tmp_path):
    """What a test that said no has shown. The word aab: after a letter that is neither b nor a, the search starts again and does not
    ask for a once more. This makes it the table `next` of Knuth, Morris and Pratt, not the simpler one of Morris and Pratt."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'm.chyp').write_text(open(os.path.join(os.path.dirname(PRELUDE), '..', 'examples', 'basics', 'match.chyp')).read())
    rt = with_supercompiler(load(str(tmp_path / 'm.chyp')), whole=True)
    p = deeply(lambda: specialize(rt, 'match', [items([1, 1, 2])], whole=True))
    assert compared(rt, p, items([1, 1, 3] * 10)) == (0, 40)
    assert compared(rt, p, items([1, 3] * 10)) == (0, 20)


PASSES = '''import lib.run
gen n.2 : 0 -> 1
gen n.3 : 0 -> 1
gen quote.second.half : 0 -> 1
gen quote.end : 0 -> 1
def end = del ; n.0
def second.half = snd
gen first.pass : 1 -> 1
gen quote.first.pass.more : 0 -> 1
def first.pass.more = copy ; ((copy ; (fst ; id * n.1 ; eq) * n.2 * fst ; ite) * (snd ; first.pass)) ; cons
def first.pass = copy ; (pairp * quote.first.pass.more * quote.end ; ite) * id ; run
gen second.pass : 1 -> 1
gen quote.second.pass.more : 0 -> 1
def second.pass.more = copy ; ((copy ; (fst ; id * n.2 ; eq) * n.3 * fst ; ite) * (snd ; second.pass)) ; cons
def second.pass = copy ; (pairp * quote.second.pass.more * quote.end ; ite) * id ; run
gen total : 1 -> 1
gen quote.total.more : 0 -> 1
def total.more = copy ; fst * (snd ; total) ; add
def total = copy ; (pairp * quote.total.more * quote.end ; ite) * id ; run
gen turned : 1 -> 1
gen quote.turned.more : 0 -> 1
def turned.more = copy ; (fst ; snd) * (copy ; (fst ; fst) * snd ; cons) ; cons ; turned
def turned = copy ; ((fst ; pairp) * quote.turned.more * quote.second.half ; ite) * id ; run
def two = del * id ; first.pass ; second.pass
def three = del * id ; first.pass ; second.pass ; total
def used.twice = del * id ; first.pass ; copy ; total * second.pass ; cons       # the list in between has two readers
def turned.first = del * id ; id * n.0 ; cons ; turned ; first.pass              # a list that grows as it is turned
def turned.last = del * id ; first.pass ; id * n.0 ; cons ; turned ; second.pass
'''


def functions(p):
    defs, count = p[1][0], 0
    while defs:
        count, defs = count + 1, defs[1]
    return count


@pytest.mark.parametrize('name, most', [('two', 1), ('three', 3), ('used.twice', 3), ('turned.first', 12), ('turned.last', 12)])
def test_two_passes_made_into_one(tmp_path, name, most):
    """Turchin's example of 1986: a pass that reads a list starts before the one that builds it, so one function is left for both."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'passes.chyp').write_text('' + PASSES)
    rt = with_supercompiler(load(str(tmp_path / 'passes.chyp')), whole=True)
    assert rt.prog.errors == []
    p = deeply(lambda: specialize(rt, name, [0], whole=True))
    assert functions(p) <= most
    for n in range(5):
        for xs in itertools.product([1, 2, 5], repeat=n):
            assert rt.run_code(p, items(xs)) == rt.call(name, [0, items(xs)])


@pytest.mark.parametrize('seed', range(2))
def test_random_programs(tmp_path, seed):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    rng = random.Random(seed)

    def compare():
        for _ in range(4):
            text = '\n'.join([*random_definitions(rng, 8), RECURSIVE])
            gens = [f'gen {w} : 0 -> 1' for w in sorted(set(re.findall(r'(?:quote|n|s)\.\w[\w.]*', text)))]
            path = tmp_path / 'random.chyp'
            path.write_text('\n'.join(['import lib.run', 'import lib.bits', 'import lib.interpreter', *gens, *(f'gen r{i} : 1 -> 1' for i in range(3)), text, '']))
            rt = with_supercompiler(load(str(path)), whole=True)
            assert rt.prog.errors == []
            for name in [*(f'f{i}' for i in range(8)), *(f'r{i}' for i in range(3))]:
                for _ in range(4):
                    known = value(rng, 2) if name[0] != 'r' else rng.choice([0, 1, 2, 4, 7, (1, (2, 0))])
                    p = specialize_code(rt, rt.quotes[name], known)
                    for x in [value(rng, 2) for _ in range(4)]:
                        want = rt.run_code(rt.quotes[name], (known, x))
                        assert rt.run_code(p, x) == rt.call('heap.run', [p, x]) == want, (name, known, x)
    deeply(compare)


def specialize_code(rt, code, known):
    return rt.run_code(('call', Name('supercompiler.smix.whole')), (code, known))


def test_the_laws_hold(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    shutil.copy(tmp_path / 'lib' / 'turchin_laws.chyp', tmp_path / 'laws.chyp')
    report = check_file(str(tmp_path / 'laws.chyp'))
    assert report.ok, report.errors
    assert len(report.proofs) == 8


BOTH = '''import lib.run
import lib.list
gen n.10 : 0 -> 1
gen quote.step : 0 -> 1
def step = copy ; fst * snd ; add                              # (key . number) -> number
def shifted = (quote.step * id ; pev) * id ; list.map
def line = id * n.10 ; list.add
def both = copy * id ; id * shifted ; id * copy ; sw * id ; line * (shifted ; line) ; list.join
'''


def fits(params, shape):
    if params[0] != 'P':
        return params[0] == 'D' or params == shape
    halves = shape[1] if shape[0] == 'P' else [('S', v) for v in shape[1]] if type(shape[1]) is tuple else None
    return halves is not None and fits(params[1][0], halves[0]) and fits(params[1][1], halves[1])


def linked(cells):
    while type(cells) is tuple:
        yield cells[0]
        cells = cells[1]


def calls(block):
    for _, (tag, arg) in linked(block[0]):
        if tag == 'call':
            yield arg
        elif tag != 'op':
            yield from calls(arg[1][0])
            yield from calls(arg[1][1][0])


def test_a_call_that_is_put_off_stays_whole_when_generalizing(tmp_path):
    """A wider key could take such a call to pieces, and pass its name on as data."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'both.chyp').write_text(BOTH)

    def run():
        rt = with_supercompiler(load(str(tmp_path / 'both.chyp')), whole=True)
        assert rt.prog.errors == []
        for known in (3, 0, (1, 2)):
            p = specialize(rt, 'both', [known], whole=True)
            table = {k: v for k, v in linked(p[1][0])}
            for block in [v[1] for v in table.values()] + [p[1][1][1]]:
                for key, shape in calls(block):
                    assert fits(table[key][0], shape), (known, key, shape)
            for x in (0, (1, 0), (1, (2, (3, 0))), (7, ((8, 9), 5))):
                assert rt.run_code(p, x) == rt.run_code(rt.quotes['both'], (known, x)), (known, x)
    deeply(run)
