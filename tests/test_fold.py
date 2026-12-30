"""lib/pure/fold.chyp and lib/machine/unique.chyp: the recursions against Python's, and what is taken on trust about them on random programs."""
import random
import re
from functools import reduce

import pytest

from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.values import Name

SHAPES = ['number', 'list', 'tree']
rules = dict(re.findall(r'^rule pure\.only_(\w+) : (.*\n  = .*)$', open(f'{PRELUDE}/machine/unique.chyp').read(), re.M))
FILE = 'import lib.machine.places\ngen n.7 : 0 -> 1\n' + ''.join(f'gen quote.{g} : 0 -> 1\n' for g in ('with.step', 'minus', 'keep', 'one', 'pairs', 'swap', 'planted', 'weird')) + '''
def yes = quote.pure.yes
def no = quote.pure.no
def zero = pure.zero
def next = pure.next
def same = pure.equal
def fold = pure.fold
def fold.of = pure.fold.of
def ran = run
def recr = pure.recr
def recr.fold = pure.recr.fold
def foldl = pure.foldl
def foldr = pure.foldr
def rebuilt = pure.type.of * id ; run
def induct = pure.induct
def recur = pure.recur
def place = pure.where
def with = quote.with.step * (cons) ; pev
def with.step = unpair ; (unpair) * unpair ; sw[0, 2, 3, 1] ; id * id * cons ; id * cons ; run
def minus = unpair ; sub
def keep = fst
def one = del ; n.1
def pairs = copy ; cons
def swap = unpair ; sw ; cons
def weird = copy ; pairp * id ; id * id * n.7 ; ite
'''
FILE += '''# ((h . (bad . junk)) . x) -> h(x), but junk at bad
def planted = copy ; copy * id ; (snd * (fst ; snd ; fst) ; eq) * (copy ; (fst ; snd ; snd) * (copy ; (fst ; fst) * snd ; run)) ; ite
def plant = quote.planted * (id * cons ; cons) ; pev
''' + ''.join(f'def left.{n} = {r.split(chr(10))[0]}\ndef right.{n} = {r.split("= ")[1]}\n' for n, r in rules.items())


@pytest.fixture(scope='module')
def call(tmp_path_factory):
    d = tmp_path_factory.mktemp('fold')
    (d / 'lib').symlink_to(PRELUDE)
    (d / 'a.chyp').write_text(FILE)
    prog = load(str(d / 'a.chyp'))
    assert not prog.errors, prog.errors[:3]
    return Runtime(prog).call


def quote(n): return ('call', Name(n))
def shape(n): return quote('pure.shape.' + n)


def value(rng, kind, size, item):
    """A Python value, and how to write it: numbers are ints, lists are lists, trees are None or (left, item, right)."""
    if kind == 'number': return rng.randrange(size + 1)
    if kind == 'list': return [item() for _ in range(rng.randrange(size + 1))]
    return None if not size or rng.random() < .3 else (value(rng, kind, size - 1, item), item(), value(rng, kind, size - 1, item))


def made(call, kind, v):
    empty = call('zero', []); more = lambda x: call('next', [x])
    if kind == 'number': return reduce(lambda x, _: more(x), range(v), empty)
    if kind == 'list': return reduce(lambda x, a: more((a, x)), reversed(v), empty)
    return empty if v is None else more((made(call, kind, v[0]), (v[1], made(call, kind, v[2]))))


def fold(kind, z, g, v, see=lambda part, result: result):
    """What pure.fold does. `see` says what g gets for a smaller value: its result, or a pair of the value and the result for recr."""
    go = lambda p: see(p, fold(kind, z, g, p, see))
    if kind == 'number': return z if v == 0 else g(go(v - 1))
    if kind == 'list': return z if not v else g((v[0], go(v[1:])))
    return z if v is None else g((go(v[0]), (v[1], go(v[2]))))


def num(x): return x if type(x) is int else 0
PROGRAMS = {'minus': lambda x: num(x[0]) - num(x[1]) if type(x) is tuple else 0, 'one': lambda x: 1, 'pairs': lambda x: (x, x),
            'swap': lambda x: (x[1], x[0]) if type(x) is tuple else (0, 0), 'keep': lambda x: x[0] if type(x) is tuple else 0,
            'weird': lambda x: 7 if type(x) is not tuple else x}


@pytest.mark.parametrize('kind', SHAPES)
def test_fold_and_recr(call, kind):
    rng = random.Random(1)
    for _ in range(60):
        v = value(rng, kind, 4, lambda: rng.randrange(-5, 9)); x = made(call, kind, v); z = rng.randrange(9)
        g = rng.choice(sorted(PROGRAMS)); py = PROGRAMS[g]
        assert call('rebuilt', [shape(kind), x]) == x
        assert call('fold', [shape(kind), z, quote(g), x]) == fold(kind, z, py, v)
        want_recr = fold(kind, z, py, v, lambda p, r: (made(call, kind, p), r))
        assert call('recr', [shape(kind), z, quote(g), x]) == want_recr
        assert call('recr.fold', [shape(kind), z, quote(g), x]) == want_recr


def test_foldl(call):
    rng = random.Random(2)
    for _ in range(60):
        v = value(rng, 'list', 7, lambda: rng.randrange(-5, 9)); s = rng.randrange(9)
        for g in PROGRAMS:
            if g == 'pairs' and len(v) > 5: continue
            assert call('foldl', [quote(g), s, made(call, 'list', v)]) == reduce(lambda a, b: PROGRAMS[g]((a, b)), v, s)
            assert call('foldr', [s, quote(g), made(call, 'list', v)]) == reduce(lambda a, b: PROGRAMS[g]((b, a)), reversed(v), s)


def junk(rng, depth=3):
    """Any value, not only numbers, lists and trees."""
    if depth == 0 or rng.random() < .35: return rng.choice([0, 1, 5, 'a', quote('pure.yes'), quote('pure.no')])
    return (rng.choice([quote('pure.yes'), quote('pure.no'), quote('pure.no'), junk(rng, depth - 1)]), junk(rng, depth - 1))


def cases(call, kind, rng, n):
    """z, g, h, x, where h is the fold, or differs from it at one value, or is something else."""
    for _ in range(n):
        x = junk(rng, 4) if rng.random() < .5 else made(call, kind, value(rng, kind, 3, lambda: junk(rng, 1)))
        z, g = rng.randrange(3), quote(rng.choice(sorted(PROGRAMS)))
        of = call('fold.of', [shape(kind), z, g]); y = call('rebuilt', [shape(kind), x])
        part = y
        while type(part) is tuple and rng.random() < .5: part = part[1]
        h = rng.choice([of, call('plant', [of, part, 77]), call('plant', [of, y, 77]), call('fold.of', [shape(kind), z + 1, g]), quote(rng.choice(sorted(PROGRAMS)))])
        yield z, g, h, x, of, y


@pytest.mark.parametrize('kind', SHAPES)
def test_a_recursion_has_one_solution(call, kind):
    """The rule that is taken on trust, on random programs."""
    different = found = 0
    for z, g, h, x, of, y in cases(call, kind, random.Random(3), 400):
        assert call('left.' + kind, [z, g, h, x]) == call('right.' + kind, [z, g, h, x])
        differ = call('ran', [h, y]) != call('ran', [of, y]); different += differ
        found += call('place', [shape(kind), z, g, h, x]) != 0
    assert different > 50 and found > 50, (different, found)       # the rule had something to refuse


@pytest.mark.parametrize('kind', SHAPES)
def test_every_question_is_needed(call, kind, tmp_path):
    """Without one of the two questions, or without looking for the place, the rule is false, and these cases show it."""
    (tmp_path / 'lib').symlink_to(PRELUDE)
    line = next(l for l in open(f'{PRELUDE}/machine/unique.chyp') if l.startswith('def pure.holds'))
    right = FILE.split(f'def right.{kind} = ')[1].split('\n')[0]
    assert line.count('pure.and') == 1 and right.count('pure.where') == 1
    body = line.split(' = ')[1].strip()
    broken = {'first': body.replace('pure.and', 'fst.of'), 'second': body.replace('pure.and', 'snd.of'), 'place': None}
    for name, b in broken.items():
        r = right.replace('pure.holds', 'broken.holds') if b else right.replace('pure.where', 'broken.where')
        extra = f'def fst.of = id * del\ndef snd.of = del * id\ndef broken.where = del * del * del * del * del ; n.0\ndef broken.holds = {b or "del * del * del * del * del ; n.0"}\ndef broken = {r}\n'
        (tmp_path / 'a.chyp').write_text(FILE + extra)
        prog = load(str(tmp_path / 'a.chyp')); assert not prog.errors, prog.errors[:3]
        run = Runtime(prog).call
        assert any(run('left.' + kind, [z, g, h, x]) != run('broken', [z, g, h, x]) for z, g, h, x, _, _ in cases(run, kind, random.Random(3), 400)), name


def test_the_books_recursions(call):
    rng = random.Random(4)
    for _ in range(40):
        n, b, x = made(call, 'number', rng.randrange(6)), rng.randrange(5), rng.randrange(5)
        g, h = quote(rng.choice(sorted(PROGRAMS))), quote(rng.choice(sorted(PROGRAMS)))
        assert call('induct', [b, h, n]) == call('fold', [shape('number'), b, h, n])
        assert call('recur', [g, h, n, x]) == call('recr.fold', [shape('number'), call('ran', [g, x]), call('with', [h, x]), n])
