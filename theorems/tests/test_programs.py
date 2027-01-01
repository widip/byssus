"""polynomials/texts, algebra/programs, terms, merging, sorting and powers against byssus itself: the texts are the lines of list.chyp and unify.chyp in byssus/prelude, and they give what byssus gives.

    PYTHONPATH=FOLDER_OF_CHYP:FOLDER_OF_BYSSUS python -m pytest tests/test_programs.py"""
import os
import random
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(HERE, 'tests'), os.path.join(HERE, 'tools'), os.path.dirname(HERE)]
pytest.importorskip('byssus')
import test_polynomials as model                  # noqa: E402
from byssus import runtime                        # noqa: E402
from byssus.loader import load                    # noqa: E402
from byssus.specialize import PRELUDE             # noqa: E402
from texts import power, sorting, texts, trees            # noqa: E402
from theories import CASES, written               # noqa: E402

POWER = os.path.join(os.path.dirname(HERE), 'examples', 'basics', 'power.chyp')
BOXES = {'fst': 1, 'snd': 1, 'pairp': 1, 'ite': 3, 'add': 2, 'run': 2, 'pev': 2, 'sub': 2, 'lt': 2, 'eq': 2, 'div': 2, 'mul': 2, 'mod': 2}
SPLIT = {1: '', 2: 'unpair ; ', 3: 'unpair ; id * unpair ; '}
LINES = {**CASES['algebra/programs'].equations, **CASES['algebra/terms'].equations, **CASES['algebra/merging'].equations, **CASES['algebra/sorting'].equations, **CASES['algebra/powers'].equations}
SHARED = {'goes.down', 'goes.both', 'rounds.of', 'tree.loop', 'with.loop', 'both.sides', 'with.sides', 'smaller', 'list.merge.test', 'list.sort.half'}


def text(name): return model.value((name,), {}, model.BOXES)


def whole(t):
    """a term with the lines that loops share written out"""
    t = (t[0], *(t[1:] if t[0] == 'v' else map(whole, t[1:])))
    if t[0] not in SHARED: return t
    fill = lambda x: t[1 + x[1]] if x[0] == 'v' else (x[0], *map(fill, x[1:]))
    return whole(fill(LINES[t[0]][1]))


def test_the_programs_are_the_lines_of_the_file():
    """tools/texts.py reads the files again, and writes a loop with its body"""
    theirs = dict([*texts(PRELUDE), *trees(PRELUDE), *sorting(PRELUDE), *power(PRELUDE)])
    for name, t in theirs.items():
        if not name.endswith('.body'): assert written(whole(LINES[name][1])) == t.replace(f'{name}.body', theirs.get(f'{name}.body', '')), name


@pytest.fixture(autouse=True)
def nothing_is_0(monkeypatch):
    """the theory doesn't say what the halves are of what is no pair. In byssus they are 0"""
    monkeypatch.setattr(model, 'NOTHING', 0)
    for f in (model.ended, model.at): f.cache_clear()
    yield
    for f in (model.ended, model.at): f.cache_clear()


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    d = tmp_path_factory.mktemp('lists'); os.symlink(PRELUDE, d / 'lib'); os.symlink(POWER, d / 'power.chyp')
    (d / 'all.chyp').write_text('import lib.list\nimport lib.unify\nimport power\n' + ''.join(f'gen quote.as.{b} : 0 -> 1\ndef as.{b} = {SPLIT[n]}{b}\ndef text.{b} = quote.as.{b}\n' for b, n in BOXES.items())
                                + 'gen quote.list.turn.onto : 0 -> 1\ndef the.loop = quote.list.turn.onto\ndef runs = run\n')
    return runtime.Runtime(load(str(d / 'all.chyp')))


def theirs(x, rt):
    """a value, or a text, as byssus has it"""
    k = model.kind(x)
    if k == 'pair': return theirs(x[1], rt), theirs(x[2], rt)
    if k == 'text.then': return 'seq', (theirs(x[1], rt), theirs(x[2], rt))
    if k == 'text.both': return 'fork', (theirs(x[1], rt), theirs(x[2], rt))
    if k == 'text.always': return 'const', theirs(x[1], rt)
    if k == 'text.same': return 'id', 0
    return rt.call(k, []) if k else x


def thing(r, deep=3):
    return r.randrange(-3, 9) if deep == 0 or r.random() < .4 else model.pair(thing(r, deep - 1), thing(r, deep - 1))


def program(r, deep=3):
    """a text that ends on everything"""
    if deep == 0 or r.random() < .2: return r.choice([('text.same',), ('text.fst',), ('text.snd',), ('text.pairp',), ('text.always', thing(r, 1))])
    a, b, c = (program(r, deep - 1) for _ in range(3))
    return r.choice([model.then(a, b), model.two(a, b), model.then(model.two(a, model.two(b, c)), ('text.ite',)), model.then(model.two(('text.pairp',), ('text.always', 2)), ('text.add',)),
                     model.then(model.two(('text.always', a), b), ('text.run',)), model.then(model.two(model.then(model.two(('text.always', a), b), ('text.pev',)), c), ('text.run',))])


def written_as_pairs(items):
    out = 0
    for x in reversed(items): out = model.pair(x, out)
    return out


def assert_same(name, what, rt):
    x = what[-1]
    for y in reversed(what[:-1]): x = model.pair(y, x)
    side, y = model.ended(text(name), x)
    assert side == 'left' and rt.call(name, [theirs(w, rt) for w in what]) == theirs(y, rt), what


def test_running_is_what_byssus_does(rt):
    r = random.Random(7)
    for _ in range(1500):
        p, x = program(r), thing(r)
        side, y = model.ended(p, x)
        assert side == 'left' and rt.call('runs', [theirs(p, rt), theirs(x, rt)]) == theirs(y, rt), (p, x)


@pytest.mark.parametrize('name', ['list.turn', 'list.size', 'list.join', 'list.map', 'list.keep', 'list.fold', 'list.each', 'list.add', 'list.skip', 'list.at', 'list.take'])
def test_they_give_what_byssus_gives(name, rt):
    r = random.Random(name)
    for _ in range(300):
        p, a, b = program(r), *(written_as_pairs([thing(r, 2) for _ in range(r.randrange(6))]) for _ in 'ab')
        what = {'list.turn': [a], 'list.size': [a], 'list.join': [a, b], 'list.map': [p, a], 'list.keep': [p, a], 'list.fold': [p, thing(r), a], 'list.each': [p, a, thing(r)],
                'list.add': [a, thing(r)], 'list.skip': [a, r.randrange(-1, 8)], 'list.at': [a, r.randrange(7)], 'list.take': [a, r.randrange(-1, 8)]}[name]
        assert_same(name, what, rt)


def test_list_merge(rt):
    r = random.Random(3)
    for _ in range(300):
        p, a, b, c = program(r), *([thing(r, 2) for _ in range(r.randrange(6))] for _ in 'abc')
        order = r.choice([p, ('text.lt',), ('text.pairp',), ('text.always', 0)])
        x = [written_as_pairs(a), written_as_pairs(b), order, written_as_pairs(c)]
        assert_same('list.merge', [model.pair(x[0], model.pair(x[1], model.pair(x[2], x[3])))], rt)


def test_list_sort(rt):
    r = random.Random(5)
    for i in range(300):
        items = [thing(r, 2) if i % 3 else r.randrange(-9, 9) for _ in range(r.randrange(9))]
        order = r.choice([program(r), ('text.pairp',), ('text.always', 0)]) if i % 3 else ('text.lt',)
        assert_same('list.sort', [order, written_as_pairs(items)], rt)
        if i % 3 == 0: assert model.ended(text('list.sort'), model.pair(order, written_as_pairs(items))) == ('left', written_as_pairs(sorted(items)))


def test_power(rt):
    for n in range(40):
        for x in (0, 1, -1, 2, -3, 10):
            if abs(x) ** n < 2 ** 63: assert rt.call('power', [n, x]) == x ** n == model.ended(text('power'), model.pair(n, x))[1]


def test_half_is_what_byssus_says(rt):
    for n in range(300):
        assert rt.call('as.div', [(n, 2)]) == n // 2 == model.ended(('text.div',), model.pair(n, 2))[1]


@pytest.mark.parametrize('name', ['term.look', 'term.count', 'term.least', 'term.apply', 'term.occurs', 'term.lower.from', 'term.fresh'])
def test_the_programs_on_terms_give_what_byssus_gives(name, rt):
    r = random.Random(name)
    for _ in range(300):
        a, b, v = thing(r), thing(r), r.randrange(-3, 3)
        filled = written_as_pairs([model.pair(r.randrange(-3, 0), thing(r, 2)) for _ in range(r.randrange(4))])
        what = {'term.look': [model.pair(filled, v)], 'term.count': [a], 'term.least': [a], 'term.apply': [filled, a], 'term.occurs': [v, a], 'term.lower.from': [model.pair(-r.randrange(5), a)], 'term.fresh': [a, b]}[name]
        assert_same(name, what, rt)
