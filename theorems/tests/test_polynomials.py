"""polynomials/, algebra/lists, logic/choices and categories/initial: every law and every theorem on real values, and laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_polynomials.py

A value is a number, a couple, something tagged, or a node: what `node` made for a shape. The world is some 60 of them, also ones that fit no shape. Functions and
programs are data that `value` and `answer` read, and two functions are the same if they agree on the whole world. A sequence is known by its values at numbers."""
import ast
import functools
import os
import random
import re
import sys
import zlib

import pytest

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools')]
import test_core as core                                                                            # noqa: E402
from theories import CASES                                                                          # noqa: E402

NOTHING, YES, NO = 'absent', 'holds', 'fails'
DOT, STILL, SPOT = NOTHING, ('kept.still',), ('gap',)
either, both = (lambda s, t: ('one.of', s, t)), (lambda s, t: ('both.of', s, t))
NUMBER, LIST, TREE = either(DOT, SPOT), either(DOT, both(STILL, SPOT)), either(STILL, both(SPOT, SPOT))
SHAPES = [DOT, STILL, SPOT, NUMBER, LIST, TREE, either(SPOT, STILL), both(SPOT, SPOT), both(STILL, either(DOT, SPOT)), 7]
kind = lambda x: x[0] if isinstance(x, tuple) and x else None
half = lambda i: lambda x: x[i] if kind(x) == 'couple' else NOTHING
couple = lambda x, y: ('couple', x, y)
left, part = (lambda x: YES if kind(x) == 'left' else NO), (lambda x: x[1] if kind(x) in ('left', 'right') else NOTHING)
choice = lambda c, x, y: x if c == YES else y
tagged = lambda c, x, y: ('left', x) if c == YES else ('right', y)


def flat_content(s):
    """something of the shape s without a place in it, or None"""
    if kind(s) == 'gap': return None
    if kind(s) == 'one.of':
        for tag, t in zip(('left', 'right'), s[1:]):
            if flat_content(t) is not None: return tag, flat_content(t)
        return None
    if kind(s) == 'both.of': return None if None in (x := [flat_content(t) for t in s[1:]]) else couple(*x)
    return NOTHING


data = lambda s: NUMBER if flat_content(s) is None else s
node = lambda s, u: ('node', s, u)
opened = lambda s, x: x[2] if kind(x) == 'node' and x[1] == s else flat_content(data(s))


def lift(s, f, u):
    k = kind(s)
    if k == 'kept.still': return u
    if k == 'gap': return at(f, u)
    if k == 'one.of': return ('left', lift(s[1], f, part(u))) if left(u) == YES else ('right', lift(s[2], f, part(u)))
    if k == 'both.of': return couple(lift(s[1], f, half(1)(u)), lift(s[2], f, half(2)(u)))
    return NOTHING


def every(s, p, u):
    k = kind(s)
    if k == 'gap': return at(p, u)
    if k == 'one.of': return every(s[1 if left(u) == YES else 2], p, part(u))
    if k == 'both.of': return choice(every(s[1], p, half(1)(u)), every(s[2], p, half(2)(u)), NO)
    return YES


none, following = node(NUMBER, ('left', NOTHING)), lambda n: node(NUMBER, ('right', n))
nil, put_on = node(LIST, ('left', NOTHING)), lambda x, l: node(LIST, ('right', couple(x, l)))
leaf, fork = (lambda x: node(TREE, ('left', x))), (lambda l, r: node(TREE, ('right', couple(l, r))))
rng = random.Random(1)
NUMBERS, LISTS, TREES = [none], [nil], [leaf(3)]
for _ in range(4): NUMBERS.append(following(NUMBERS[-1]))
for i in range(9): LISTS.append(put_on(couple(i % 4, 5) if i % 2 else i % 4, rng.choice(LISTS)))
for i in range(9): TREES.append(fork(rng.choice(TREES), rng.choice(TREES)) if i % 3 else leaf(i))
ALIENS = [0, 1, 5, NOTHING, YES, NO, couple(1, 2), couple(NUMBERS[2], LISTS[3]), ('left', 4), ('right', NUMBERS[1]), ('right', couple(2, LISTS[2])), ('left', NOTHING), ('right', couple(TREES[1], TREES[2])), following(5), put_on(1, 7),
          ('pair', 3, 4), ('pair', ('pair', 1, 2), 0), ('pair', ('text.fst',), ('pair', 5, 0)), -1, fork(leaf(-1), leaf(3)), put_on(('pair', -1, 6), nil), couple(couple(LISTS[3], LISTS[5]), LISTS[2]), couple(couple(LISTS[4], nil), nil), couple(couple(LISTS[7], LISTS[6]), LISTS[9])]
WORLD = [*ALIENS, *NUMBERS, *LISTS, *TREES]
anything = lambda *x: WORLD[zlib.crc32(repr(x).encode()) % len(WORLD)]


# operations: free is words, where a word of one letter is that letter
def with_(k, x, y):
    if k == 'free':
        w = (*(x[1] if kind(x) == 'word' else (x,)), *(y[1] if kind(y) == 'word' else (y,)))
        return w[0] if len(w) == 1 else ('word', w)
    return {'first': x, 'last': y, 'most': max(x, y, key=lambda v: (v != 'least', repr(v)))}[k]


full, turning, unit = (lambda k: k if k in ('free', 'most') else 'most'), (lambda k: 'most'), (lambda k: ('word', ()) if k == 'free' else 'least')
OPERATIONS = ['free', 'first', 'last', 'most']


@functools.lru_cache(200_000)
def at(f, x):
    k = kind(f)
    if k == 'rec': return does(f[2], lift(f[1], f, opened(f[1], x)), x)
    if k == 'gives': return f[1]
    if k == 'running': return ended(f[1], x)
    if k == 'effect': return part(ended(sure(f[1]), x))
    if k == 'adding': return number(half(1)(x)) + number(half(2)(x))
    if k == 'conses': return pair(half(1)(x), half(2)(x))
    if k == 'begun': return at(('rec', f[1], ('cases', ('gives', half(1)(x)), f[2])), half(2)(x))
    if k == 'cases': return does(f[1 if left(half(1)(x)) == YES else 2], part(half(1)(x)), half(2)(x))
    if k == 'tagging': return tagged(half(1)(x), half(1)(half(2)(x)), half(2)(half(2)(x)))
    if k == 'lefts': return left(x)
    if k == 'parts': return part(x)
    if k == 'lifting': return lift(half(1)(x), f[1], half(2)(x))
    if k == 'everywhere': return every(half(1)(x), f[1], half(2)(x))
    if k == 'making': return node(f[1], x)
    if k == 'nodes': return node(f[1], half(1)(x))
    if k == 'opening': return opened(f[1], x)
    if k == 'joined': return with_(f[1], half(1)(x), half(2)(x))
    if k == 'getting': return get(f[1], x)
    if k == 'putting': return put(f[1], half(2)(x), half(1)(x))
    if k == 'puts': return put_on(*map(lambda i: half(i)(half(1)(x)), (1, 2)))
    if k == 'appends': return at(('rec', LIST, ('cases', ('gives', half(2)(half(1)(x))), ('puts',))), half(1)(half(1)(x)))
    if k == 'as.is': return x
    if k == 'composed': return at(f[2], at(f[1], x))
    if k == 'agrees': return YES if same(at(f[1], x), at(f[2], x)) else NO
    if k == 'pairing': return couple(at(f[1], x), at(f[2], x))
    if k == 'ones': return half(1)(x)
    if k == 'others': return half(2)(x)
    if k == 'told': return entry(f[1], x)
    if k == 'worst': return worst_at(f[1], f[2], x)
    if k == 'often': return YES if zlib.crc32(repr((f, x)).encode()) % 8 else NO
    return anything('value', f, x)


# programs as texts (polynomials/texts). One that goes on for 200 rounds deep is taken to go on for ever
STUCK = ('right', NOTHING)
pair, side = (lambda x, y: ('pair', x, y)), (lambda i: lambda x: x[i] if kind(x) == 'pair' else 0 if (i, x) == (2, 0) else NOTHING)
number = lambda x: x if type(x) is int else 0
halved, rest = (lambda x, y: number(x) // number(y) if number(y) else 0), (lambda x, y: number(x) % number(y) if number(y) else 0)
TEXTS = {'text.same': lambda x: x, 'text.fst': side(1), 'text.snd': side(2), 'text.pairp': lambda x: int(kind(x) == 'pair'), 'text.ite': lambda x: side(2 if side(1)(x) == 0 else 1)(side(2)(x)),
         'text.pev': lambda x: ('text.then', ('text.both', ('text.always', side(2)(x)), ('text.same',)), side(1)(x)), 'text.add': lambda x: number(side(1)(x)) + number(side(2)(x)),
         'text.sub': lambda x: number(side(1)(x)) - number(side(2)(x)), 'text.lt': lambda x: int(number(side(1)(x)) < number(side(2)(x))), 'text.div': lambda x: halved(side(1)(x), side(2)(x)), 'text.mul': lambda x: number(side(1)(x)) * number(side(2)(x)), 'text.mod': lambda x: rest(side(1)(x), side(2)(x)), 'text.eq': lambda x: int(same(side(1)(x), side(2)(x)))}


@functools.lru_cache(200_000)
def ended(q, x, deep=200):
    k = kind(q)
    if k in TEXTS: return 'left', TEXTS[k](x)
    if k == 'text.always': return 'left', q[1]
    if deep == 0: return STUCK
    go = lambda q, x: ended(q, x, deep - 1)
    if k == 'text.then': return go(q[2], y[1]) if (y := go(q[1], x))[0] == 'left' else STUCK
    if k == 'text.both': return ('left', pair(y[1], z[1])) if (y := go(q[1], x))[0] == 'left' and (z := go(q[2], x))[0] == 'left' else STUCK
    if k == 'text.rec': return go(q[1], pair(q, x))
    if k == 'text.run': return go(side(1)(x), side(2)(x))
    return STUCK


@functools.lru_cache(None)
def sure(p): return p if all(ended(p, x)[0] == 'left' for x in WORLD) else ('text.same',)


def does(a, u, w): return at(a, couple(u, w))


tidy = functools.lru_cache(None)(lambda x: at(('rec', NUMBER, ('nodes', NUMBER)), x))
entry = lambda f, x: at(f[1], tidy(x)) if kind(f) == 'row.of' else anything('entry', f, tidy(x))          # the entry of a sequence


# maps between polynomials. A lens is one of the two halves of a couple
get, put = (lambda l, x: half(1 + l % 2)(x)), (lambda l, d, x: couple(x := half(1)(x) if l % 2 else d, d) if l % 2 else couple(d, half(2)(x)))


def breaks_shape(p):
    """a shape and a value where the claim p fails though it holds at their parts, if there are any: both halves of the shape, and the value"""
    s, x = next(((s, x) for s in PARTS for x in WORLD if at(p, couple(s, x)) != YES), (NOTHING, NOTHING))
    while kind(s) in ('one.of', 'both.of'):
        inside = [(s[i], part(x) if kind(s) == 'one.of' else half(i)(x)) for i in (1, 2)]
        lower = next((y for y in inside if at(p, couple(*y)) != YES), None)
        if lower is None: return s[1], s[2], x
        s, x = lower
    return s, s, x


breaks_shape = functools.lru_cache(5_000)(breaks_shape)
PARTS = []
for s in SHAPES: PARTS += [t for t in (s, *(s[1:] if kind(s) in ('one.of', 'both.of') else ())) if t not in PARTS]
FUNCTION = {'running', 'effect', 'adding', 'conses', 'begun', 'gives', 'cases', 'tagging', 'lefts', 'parts', 'lifting', 'everywhere', 'making', 'opening', 'joined', 'getting', 'putting', 'appends', 'rec', 'once', 'told', 'as.is', 'composed', 'agrees', 'pairing', 'ones', 'others', 'by.right', 'seen.by', 'often', 'some', 'worst'}
same = lambda a, b: a == b or kind(a) in FUNCTION and kind(b) in FUNCTION and all(at(a, x) == at(b, x) for x in WORLD) or kind(a) == kind(b) == 'row.of' and all(entry(a, x) == entry(b, x) for x in WORLD)


@functools.lru_cache(20_000)
def lowest(s, p):
    """a value of the world where p fails though it holds at all places below, if there is one"""
    s = data(s)
    return next((x for x in WORLD if at(p, x) != YES and every(s, p, opened(s, x)) == YES), WORLD[0])


def unwritten(x):
    """the list that is written as pairs, if x is one"""
    if kind(x) == 'pair' and (rest := unwritten(x[2])) is not None: return put_on(x[1], rest)
    return nil if x == 0 and type(x) is int else None


def given_by(f, x):
    """what the functions inside f give on x: where worst looks besides the world"""
    if isinstance(f, tuple):
        if kind(f) in FUNCTION: yield from (y := at(f, x), part(y), unwritten(part(y)))
        for g in f[1:]: yield from given_by(g, x)


@functools.lru_cache(20_000)
def worst_at(f, g, n):
    """an X for which f and g differ on (n, X), if one is found"""
    return next((x for x in [*WORLD, *given_by(f, n), *given_by(g, n)] if x is not None and not same(at(f, couple(n, x)), at(g, couple(n, x)))), NOTHING)


made = lambda k: lambda *x: (k, *x)
CONSTRUCTORS = ('kept.still', 'gap', 'one.of', 'both.of')
BOXES = {**{k: made(k) for k in ('as.is', 'composed', 'pairing', 'gives', 'agrees', 'cases', 'ones', 'others', 'tagging', 'lefts', 'parts', 'lifting', 'everywhere', 'kept.still', 'gap', 'one.of', 'both.of', 'making', 'opening', 'joined',
                                 'appends', 'told', 'worst', 'row.of', 'running', 'effect', 'adding', 'conses', 'text.then', 'text.both', 'text.always', 'text.rec', 'text.run', *TEXTS)},
         'sure': sure, 'pairp': TEXTS['text.pairp'], 'cons': pair, 'fst': side(1), 'snd': side(2), 'run': lambda q, x: part(ended(q, x)), 'sub': lambda x, y: number(x) - number(y), 'lt': lambda x, y: int(number(x) < number(y)), 'n.0': lambda: 0, 'n.1': lambda: 1, 'n.2': lambda: 2, 'div': halved, 'mod': rest, 'mul': lambda x, y: number(x) * number(y),
         'value': at, 'couple': couple, 'absent': lambda: NOTHING, 'atom': lambda n: NOTHING if kind(n) in CONSTRUCTORS else n, 'low.left': lambda p: breaks_shape(p)[0], 'low.right': lambda p: breaks_shape(p)[1],
         'low.at': lambda p: breaks_shape(p)[2], 'holds': lambda: YES, 'fails': lambda: NO, 'choice': choice, 'alike': lambda x, y: YES if same(x, y) else NO,
         'apart': lambda f, g: next((x for x in WORLD if entry(f, x) != entry(g, x)), none), 'data': data, 'rec': lambda s, a: ('rec', data(s), a), 'begun': lambda s, a: ('begun', data(s), a), 'low.of': lowest, 'with': with_, 'full': full, 'turning': turning,
         'unit': unit, 'a.lens': lambda x: couple(('getting', x), ('putting', x)), 'lensing': lambda x: couple(('getting', x), ('putting', x)), 'getter': lambda x: ('getting', x), 'putter': lambda x: ('putting', x), 'get': get, 'put': put,
         'outer': lambda p: p % 2, 'inner': lambda p: p // 2 % 2, 'within_get': lambda p, x: get(p // 2 % 2, get(p % 2, x)), 'within_put': lambda p, d, x: put(p % 2, put(p // 2 % 2, d, get(p % 2, x)), x)}

FUNCTIONS = [('some', 1), ('some', 2), ('some', 3), ('as.is',), ('ones',), ('composed', ('some', 1), ('others',)), ('often', 1), ('often', 2)]
PROGRAMS = [('some', 1), ('some', 2), ('some', 3), ('puts',), ('ones',), ('composed', ('ones',), ('making', LIST)), ('cases', ('gives', 4), ('some', 5)), ('gives', nil)]
then, two = (lambda p, q: ('text.then', p, q)), (lambda p, q: ('text.both', p, q))
RUN = [('text.same',), ('text.fst',), ('text.snd',), ('text.pairp',), ('text.always', 0), ('text.always', 4), then(('text.fst',), ('text.pairp',)), two(('text.snd',), ('text.fst',)), then(two(('text.snd',), ('text.always', 1)), ('text.add',)),
       ('text.run',), ('text.rec', ('text.run',)), ('text.rec', ('text.snd',)), 3, then(two(('text.snd',), two(('text.fst',), ('text.same',))), ('text.ite',))]
MAPS = [couple(('some', 1), ('some', 2)), couple(('some', 3), ('some', 1)), BOXES['a.lens'](1), couple(('as.is',), ('others',)), 5]
SEQUENCES = [('row.of', ('some', 1)), ('row.of', ('some', 2)), ('row.of', ('as.is',)), ('row.of', ('rec', NUMBER, ('cases', ('gives', none), ('some', 1))))]
F, A, S, K, M, P, Q = 'function', 'program', 'shape', 'operation', 'map', 'lens', 'sequence'
R = 'text'
KINDS = {R: RUN, F: FUNCTIONS, A: PROGRAMS, S: SHAPES, K: OPERATIONS, M: MAPS, P: [0, 1, 2, 3], Q: SEQUENCES, None: WORLD}
PLACES = {(b, i): k for b, ks in {
    'value': [F], 'composed': [F, F], 'agrees': [F, F], 'pairing': [F, F], 'lift': [S, F], 'all.at': [S, F], 'one.of': [S, S], 'both.of': [S, S], 'data': [S], 'node': [S], 'open': [S], 'rec': [S, A], 'low.of': [S, F],
    'atom': [S], 'lifting': [F], 'everywhere': [F], 'making': [S], 'opening': [S], 'joined': [K], 'low.left': [F], 'low.right': [F], 'low.at': [F], 'step.holds': [F], 'step.at': [F, S, S], 'one.step': [F, S, S], 'both.step': [F, S, S],
    'leaf.step': [F], 'twice': [F, F], 'known': [F, F], 'held': [F], 'one.or': [F, F, F], 'ones.back': [F, F], 'others.back': [F, F], 'lifts': [S, F], 'in.half': [S, F], 'whole.in': [S], 'with.last': [K],
    'answer': [A], 'cases': [A, A], 'nodes': [S], 'split': [S, A, A], 'with.whole': [S, A], 'joins': [K], 'kept.by': [F, A], 'carries': [K, F], 'moves': [F], 'meets': [K],
    'with': [K], 'full': [K], 'turning': [K], 'unit': [K], 'onward': [M], 'backward': [M], 'then.map': [M, M], 'near': [M, M], 'stepping': [M], 'seen.by': [M], 'back.then': [F, F, F], 'each.half': [F, F],
    'a.lens': [P], 'lensing': [P], 'getter': [P], 'putter': [P], 'get': [P], 'put': [P], 'outer': [P], 'inner': [P], 'within_get': [P], 'within_put': [P], 'fuses': [S, A, F, A], 'meeting': [S, A, F, A], 'obeys': [S, A, F], 'asked': [S, A, F], 'tidy': [S],
    'once': [A], 'told': [Q], 'row.of': [F], 'rounds': [A], 'fed': [A, Q], 'back': [Q], 'apart': [Q, Q], 'at': [Q], 'does': [A], 'loop': [A], 'loops': [A], 'goes': [A, Q], 'breaks': [A, Q], 'whole.of': [Q], 'later': [Q],
    'past': [Q], 'listed': [None, A], 'counted': [None, A], 'treed': [A, A], 'fold.list': [K], 'fold.tree': [K], 'each': [F], 'again': [F], 'ran': [M], 'imitates': [M, None, F, M], 'begun': [S, A], 'right.list': [F], 'left.list': [F], 'keep.list': [F], 'keeping.if': [F, A], 'on.first': [F], 'both.tests': [F, F],
    'passing': [F, F], 'running': [R], 'sure': [R], 'effect': [R], 'text.then': [R, R], 'text.both': [R, R], 'text.rec': [R], 'text.with': [None, R], 'going': [F], 'goes.down': [R, R], 'goes.both': [R], 'rounds.of': [R, R, R], 'gets': [R], 'of.a': [F], 'of.b': [F], 'second.waits': [R], 'weaves': [R], 'merges': [R], 'items': [K, None], 'woven': [R, None], 'merged': [R, None, None, None], 'then.both': [R], 'tree.loop': [R, R], 'with.loop': [R, R], 'folded': [F, F], 'countdown': [F], 'met': [F], 'asks': [R, F], 'run': [R], 'steps': [F], 'lefts.of': [F], 'enters': [R, F],
    'worst': [F, F], 'tests': [F], 'such': [F], 'against': [F], 'with.such': [F], 'with.against': [F], 'sorts': [R], 'sorted.list': [R, None], 'joint': [R], 'ready': [F], 'ends': [R], 'first.of': [R], 'same.items': [R, K], 'folds': [K, None], 'folds.to': [K, None], 'halved': [F], 'halves.on': [F], 'sorts.to': [R, F],
    'grows': [F], 'grown': [F], 'climbs': [F], 'climbs.heir': [F], 'heaped': [F, None], 'handed': [F], 'hands': [F], 'follows': [F], 'follow.test': [F], 'minding': [F], 'state': [F], 'ordered': [F], 'kept': [F], 'guided': [R, F], 'fair': [R, F], 'says': [R],
    'states': [F], 'chains': [F], 'both.chained': [F], 'takes.fine.a': [F], 'takes.fine.b': [F], 'a.before': [F], 'b.before': [F], 'stays': [R, F], 'passes': [F], 'through': [F], 'far.off': [F], 'tail.ok': [F], 'in.order': [F],
    'carried': [R]}.items() for i, k in enumerate(ks)}


def kinds(t, out, here=None):
    if t[0] == 'v': out[t[1]] = out.get(t[1]) or here
    else:
        for i, x in enumerate(t[1:]): kinds(x, out, PLACES.get((t[0], i)))
    return out


THEORIES = ['logic/choices', 'polynomials/shapes', 'polynomials/data', 'polynomials/operations', 'polynomials/lists', 'polynomials/numbers', 'polynomials/sequences', 'polynomials/trees', 'polynomials/maps', 'polynomials/wired', 'algebra/lists', 'polynomials/texts', 'algebra/programs', 'algebra/terms', 'algebra/merging', 'polynomials/anything', 'algebra/halves', 'algebra/every', 'algebra/order', 'algebra/sorting', 'algebra/powers']
DEFINED = {b: (len(l) - 1, r) for t in ['core/texts', 'core/programs', *THEORIES] for l, r in (CASES[t].equations[b] for b in CASES[t].boxes if b in CASES[t].equations) for b in [l[0]]}


def value(t, env, boxes):
    if t[0] == 'v': return env[t[1]]
    x = [value(y, env, boxes) for y in t[1:]]
    return boxes[t[0]](*x) if t[0] in boxes else value(DEFINED[t[0]][1], dict(enumerate(x)), boxes)


def fails_at(sides, boxes=BOXES, times=60):
    """values for which the two sides differ, or None. Small choices of shapes, functions and programs, and any values of the world"""
    what = kinds(sides[1], kinds(sides[0], {}))
    for _ in range(times):
        env = {v: random.choice(KINDS[k]) for v, k in what.items()}
        if not same(value(sides[0], env, boxes), value(sides[1], env, boxes)) and not missed(sides, env): return env


def missed(sides, env):
    """through(R) says "R goes through", and worst looks for three things where it does not. It looks in the world only, so it may miss them: then R has to be looked at whole"""
    r = re.search(r"\('through', \('v', ([^)]+)\)\)", repr(sides))
    if not r: return False
    says = {(x, y): at(env[ast.literal_eval(r[1])], couple(x, y)) == YES for x in WORLD for y in WORLD}
    return any(says[x, y] and says[y, z] and not says[x, z] for x in WORLD for y in WORLD for z in WORLD)


@pytest.mark.parametrize('theory', THEORIES)
def test_all_that_is_assumed_and_said(theory):
    random.seed(theory)
    assert CASES[theory].equations
    for name, sides in CASES[theory].equations.items():
        assert fails_at(sides, times=60 if name in CASES[theory]['axioms'] else 4 if theory == 'algebra/order' else 25) is None, name


def test_the_world_is_what_it_says():
    assert [data(s) == s for s in SHAPES] == [True, True, False, True, True, True, True, False, True, True]
    assert len(set(map(repr, WORLD))) > 25 and all(at(('rec', LIST, ('nodes', LIST)), x) == x for x in LISTS)
    assert {at(f, x) for f in (('often', 1),) for x in WORLD} == {YES, NO}


@pytest.mark.parametrize('theory, law, box, wrong', [
    ('polynomials/shapes', 'shape_induct', 'low.at', lambda p: WORLD[0]), ('polynomials/shapes', 'lift_atom', 'atom', lambda n: n),
    ('polynomials/shapes', 'tagged_is', 'tagging', lambda: ('some', 1)), ('polynomials/shapes', 'lift_known', 'everywhere', lambda p: ('gives', YES)), ('polynomials/shapes', 'lift_composed', 'lifting', lambda f: ('some', f)),
    ('polynomials/data', 'induct', 'low.of', lambda s, p: WORLD[0]), ('polynomials/data', 'open_node', 'opening', lambda s: ('gives', NOTHING)), ('polynomials/data', 'node_tagged', 'tagging', lambda: ('some', 1)),
    ('polynomials/trees', 'fold_mirror', 'turning', lambda k: k), ('polynomials/trees', 'fold_leaves', 'unit', lambda k: 3), ('polynomials/maps', 'imitate', 'low.of', lambda s, p: WORLD[0]),
    ('polynomials/wired', 'series_run', 'feeds', lambda: ('couple', ('others',), ('pairing', ('composed', ('ones',), ('ones',)), ('others',)))),
    ('algebra/lists', 'begun_couple', 'begun', lambda s, a: ('rec', data(s), a)), ('algebra/lists', 'turn_put', 'begun', lambda s, a: ('gives', nil)),
    ('polynomials/texts', 'running_sure', 'sure', lambda p: p), ('algebra/programs', 'map_program', 'list.map.end', lambda: then(('text.snd',), ('text.snd',))),
    ('algebra/programs', 'join_program', 'list.turn', lambda: ('text.same',)), ('algebra/programs', 'fold_program', 'turned.round', lambda: ('as.is',)),
    ('algebra/merging', 'merge_program', 'list.merge.left', lambda: then(('text.snd',), ('text.snd',))), ('algebra/merging', 'merge_items', 'takes.a', lambda: ('as.is',)), ('algebra/merging', 'merge_program', 'left.over', lambda: ('gives', none)),
    ('polynomials/anything', 'worst_law', 'worst', lambda f, g: ('gives', WORLD[21])), ('algebra/halves', 'low_high', 'one.more', lambda: ('as.is',)), ('algebra/sorting', 'sort_items', 'list.sort.one', lambda: ('text.same',)),
    ('algebra/sorting', 'sort_program', 'list.sort.half', lambda: then(then(('text.snd',), ('text.snd',)), ('text.fst',))), ('algebra/sorting', 'sort_items', 'ones', lambda: ('others',)),
    ('algebra/every', 'every_list', 'hands', lambda g: YES), ('algebra/order', 'merge_ordered', 'fair', lambda p, r: YES), ('algebra/order', 'ordered_far', 'ordered', lambda r, l: YES),
    ('algebra/sorting', 'sort_ordered', 'fair', lambda p, r: YES), ('algebra/sorting', 'halving', 'halves.on', lambda g: YES),
    ('algebra/powers', 'power_program', 'power.even', lambda: ('text.always', 1)), ('algebra/powers', 'raised_squared', 'mul', lambda x, y: number(x) - number(y)),
    ('algebra/terms', 'occurs_program', 'term.occurs.rest', lambda: ('text.always', 0)), ('algebra/terms', 'pairp_plain', 'plains', lambda: ('as.is',)), ('algebra/terms', 'apply_look', 'term.look.none', lambda: ('text.fst',)),
    ('polynomials/sequences', 'only_loop', 'low.of', lambda s, p: WORLD[21]), ('polynomials/sequences', 'places_make', 'apart', lambda f, g: none)])
def test_no_box_can_be_left_out(theory, law, box, wrong):
    random.seed(1)
    assert fails_at(CASES[theory].equations[law], {**BOXES, box: wrong}, 4000)


# ------------------------------------------------------------ folds in any category: in chains, where an algebra is a thing that F doesn't raise, and in a group, where it is any arrow
N = core.N


@functools.lru_cache(None)
def algebras(c):
    """15 is no arrow in the categories that have more than one thing"""
    return [a for a in N if core.start(c[0], a) == c[2][core.end(c[0], a)] and (a < 15 or core.one_of(c[0]) is not None)]


@functools.lru_cache(None)
def folds(c, b, a):
    k = c[0]
    return [h for h in N if core.start(k, h) == core.end(k, b) and k[b][h] == k[c[2][h]][a]]


@functools.lru_cache(None)
def initial(c):
    if core.functor(c) != c or c[0] != c[1]: return None
    return next((b for b in algebras(c) if all(len(folds(c, b, a)) == 1 for a in algebras(c))), None)


TIMES_6 = (core.ADD, core.ADD, tuple(a * 6 % 16 for a in N))
ALONG = [(core.UP, core.UP, core.along(w, core.WAYS, core.WAYS)) for w in ([0, 0, 2, 3, 3], [1, 2, 2, 4, 4], [2, 2, 2, 3, 4])]
FUNCTORS = [f for f in (TIMES_6, *ALONG, *core.FUNCTORS)]


@functools.lru_cache(None)
def built(c): return c if initial(c) is not None else TIMES_6


def algebra(c, a): return a if a in algebras(built(c)) else initial(built(c))
def fold(c, a): return (folds(built(c), initial(built(c)), a) or [0])[0]


@functools.lru_cache(None)
def between(c, m):
    """an arrow and the algebras that it goes between, as one number up to 16 ** 3"""
    c = built(c); k, (a, b, h) = c[0], (m // 256, m // 16 % 16, m % 16)
    good = {a, b} <= set(algebras(c)) and core.start(k, h) == core.end(k, a) and k[a][h] == k[c[2][h]][b]
    return (a, b, h) if good else (initial(c), initial(c), core.end(k, initial(c)))


IN_CATEGORIES = {**core.BOXES, 'built.by': built, 'build': lambda c: initial(built(c)), 'algebra': algebra, 'fold.of': fold,
                 'comes.from': lambda c, m: between(c, m)[0], 'goes.to': lambda c, m: between(c, m)[1], 'between.algebras': lambda c, m: between(c, m)[2]}


def fails_in_categories(sides, boxes=IN_CATEGORIES, times=200):
    names, defined = kinds(sides[1], kinds(sides[0], {})), {l[0]: r for b in CASES['categories/initial'].boxes if b in CASES['categories/initial'].equations for l, r in [CASES['categories/initial'].equations[b]]}
    maps, functors = set(), set()

    def look(t):
        if t[0] == 'v': return
        if t[0] in ('between.algebras', 'comes.from', 'goes.to'): maps.add(t[2][1])
        if t[0] in ('built.by', 'build', 'algebra', 'fold.of', 'over', 'lifted', 'go', 'starts', 'ends', 'unbuild', 'between.algebras', 'comes.from', 'goes.to'): functors.add(t[1][1])
        for x in t[1:]: look(x)
    for t in sides: look(t)

    def find(t, env):
        if t[0] == 'v': return env[t[1]]
        x = [find(y, env) for y in t[1:]]
        return boxes[t[0]](*x) if t[0] in boxes else find(defined[t[0]], dict(enumerate(x)))
    for c in FUNCTORS:
        good = [a * 256 + b * 16 + h for a in N for b in N for h in N if between(c, a * 256 + b * 16 + h) == (a, b, h)]
        for _ in range(times):
            env = {v: c if v in functors else random.choice(good) if v in maps and random.random() < .9 else random.randrange(16) for v in names}
            if find(sides[0], env) != find(sides[1], env): return env


def test_folds_in_categories():
    random.seed(2)
    assert sum(built(c) == c for c in FUNCTORS) >= 5
    for name, sides in CASES['categories/initial'].equations.items(): assert fails_in_categories(sides) is None, name


@pytest.mark.parametrize('law, box, wrong', [('fold_only', 'when', lambda a, b, c, d: c), ('algebra_starts', 'algebra', lambda c, a: a), ('fold_build', 'fold.of', lambda c, a: a), ('fold_fuse', 'between.algebras', lambda c, m: m % 16)])
def test_folds_need_each_box(law, box, wrong):
    random.seed(3)
    assert fails_in_categories(CASES['categories/initial'].equations[law], {**IN_CATEGORIES, box: wrong}, 400)
