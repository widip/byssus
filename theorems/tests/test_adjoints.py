"""The laws and theorems of categories/fitting, adjoints, kleisli and yoneda, tried on real finite categories of 15 arrows and "nothing".

    PYTHONPATH=/tmp/chyp python -m pytest tests/test_adjoints.py

Everything is tried on the sets with 0, 1 and 2 elements and all their functions, on chains, and on things that are all the same. It is no proof, but a wrong law shows here."""
import functools
import itertools
import os
import random
import sys

import pytest

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import test_core as C                                                                            # noqa: E402
from test_core import CASES, N, start, end, typed                                                 # noqa: E402

# arrows are (thing, thing, function). The sets 0, 1, 2 have 11 functions; lone things fill up to 15
SETS = [(a, b, f) for a in range(3) for b in range(3) for f in itertools.product(range(b), repeat=a)]
lone = lambda *names: [(n, n, None) for n in names]
def made(arrows):
    assert len(arrows) == 15
    then = lambda f, g: (f[0], g[1], f[2] if g[2] is None else g[2] if f[2] is None else tuple(g[2][i] for i in f[2]))
    return C.table(lambda f, g: arrows.index(then(arrows[f], arrows[g])) if f < 15 > g and arrows[f][1] == arrows[g][0] else 15)
here, there = SETS + lone('p', 'a', 'b', 'c'), lone('q') + SETS + lone('a', 'b', 'c')
HERE, THERE = made(here), made(there)
sure = lambda arrows, x, y: next(i for i, a in enumerate(arrows) if a[:2] == (x, y) and (x != y or a[2] is None or a[2] == tuple(range(x))))
# all sets go to the one thing q, and the thing p goes to the empty set. Back: q goes to the set with 1 element, and all sets go to p
LEFT = tuple(sure(there, 'q', 'q') if a in SETS else sure(there, 0, 0) if a[0] == 'p' else there.index(a) for a in here) + (15,)
RIGHT = tuple(here.index(a) if a[0] in ('a', 'b', 'c') else sure(here, 1, 1) if a[0] == 'q' else sure(here, 'p', 'p') for a in there) + (15,)
def found(c, d, left, right):
    """the adjunction of two functors, with the unit and the counit that are searched for, or None"""
    things = lambda k: [x for x in N if start(k, x) == x]
    def all_of(k, a, b): return [x for x in N if start(k, x) == a and end(k, x) == b]
    enter, leave = {}, {}
    def good():
        e, l = (lambda x: enter[start(c, x)]), (lambda y: leave[start(d, y)])
        return (all(c[x][e(end(c, x))] == c[e(x)][right[left[x]]] for x in N) and all(d[left[right[y]]][l(end(d, y))] == d[l(y)][y] for y in N)
                and all(d[left[e(x)]][l(left[x])] == left[start(c, x)] for x in N) and all(c[e(right[y])][right[l(y)]] == right[start(d, y)] for y in N))
    ways = [all_of(c, a, right[left[a]]) for a in things(c)], [all_of(d, left[right[b]], b) for b in things(d)]
    for one in itertools.product(*ways[0]):
        enter.update(zip(things(c), one))
        for two in itertools.product(*ways[1]):
            leave.update(zip(things(d), two))
            if good(): return ((c, d, left), (d, c, right), tuple(enter[start(c, x)] for x in N), tuple(leave[start(d, y)] for y in N))
SAME = tuple(N)
turned = C.along([1, 2, 0, 3, 4, 5], C.PAIRS, C.PAIRS)
up, down = C.along([0, 2, 2, 4, 4], C.WAYS, C.WAYS), C.along([0, 0, 2, 2, 4], C.WAYS, C.WAYS)
ADJ = [found(HERE, THERE, LEFT, RIGHT), found(C.UP, C.UP, up, down), found(C.BESIDE, C.BESIDE, SAME, SAME), found(C.BESIDE, C.BESIDE, SAME, turned), found(C.BESIDE, C.BESIDE, turned, SAME)]
NONE = ((C.MIN, C.MIN, SAME), (C.MIN, C.MIN, SAME), (15,) * 16, (15,) * 16)


def adj(t): return t if t in ADJ else NONE
def leaving(k, a, f): return f if start(k, f) == start(k, a) else start(k, a)


# a functor to sets is (category, places, moves): 16 values, each at a thing, and what every arrow makes of it. Value 15 is "nothing"
def arrows_from(k, b):
    """the arrows that start at b"""
    ok = lambda x: start(k, x) == b
    return (k, tuple(end(k, x) if ok(x) else 15 for x in N), tuple(tuple(k[x][f] if ok(x) else x for f in N) for x in N))
def pieces():
    """a set for each of 0, 1, 2: S goes to S x {0, 1, 2}, which has 0, 3 and 6 elements"""
    values = [(s, x, i) for s in (1, 2) for x in range(s) for i in range(3)]
    def move(v, f):
        if v >= len(values): return v
        s, x, i = values[v]
        return values.index((here[f][1], here[f][2][x], i)) if f < 15 and here[f][0] == s else 15
    return (HERE, tuple(sure(here, values[v][0], values[v][0]) if v < len(values) else 15 for v in N), tuple(tuple(move(v, f) for f in N) for v in N))
ACTS = [pieces(), arrows_from(HERE, sure(here, 1, 1)), arrows_from(HERE, sure(here, 2, 2)), arrows_from(C.BESIDE, 0)]
@functools.lru_cache(None)
def works(p):
    if not (isinstance(p, tuple) and len(p) == 3 and isinstance(p[0], tuple) and isinstance(p[0][0], tuple) and typed(p[0]) == p[0]): return False
    k, place, move = p
    return all(move[x][place[x]] == x and start(k, place[x]) == place[x] for x in N) and all(move[x][k[f][g]] == move[move[x][f]][g] for x in N for f in N for g in N)
ITSELF = (C.MIN, (15,) * 16, C.MIN)
def acting(p): return p if works(p) else ITSELF
MONOIDS = [k for k in C.OPERATIONS if C.full(k) == k]
def homs(k, b):
    k = typed(k)
    return (k, (C.one_of(k),) * 16, k) if C.one_of(k) is not None else arrows_from(k, start(k, b))
# a natural map is ('map', P, X), known by its value: all natural maps of these functors were searched for, see test_all_natural_maps
def natural(p, h): return h if isinstance(h, tuple) and h[:2] == ('map', acting(p)) else ('map', acting(p), 15)
def natural_maps():
    return [('map', p, x) for p in ACTS for x in N]

lower, upper = (lambda t: adj(t)[0][0]), (lambda t: adj(t)[0][1])
BOXES = {**C.BOXES, 'left.adjoint': lambda t: adj(t)[0], 'right.adjoint': lambda t: adj(t)[1], 'unit.to': lambda t, x: adj(t)[2][x], 'counit.to': lambda t, y: adj(t)[3][y],
         'rival': lambda t, s: s if adj(s)[0] == adj(t)[0] else t,
         'acting': acting, 'acted.by': lambda p: acting(p)[0], 'acted': lambda p, x, f: p[2][x][f], 'place.of': lambda p, x: p[1][x],
         'natural': natural, 'from.place': lambda p, h: p[1][h[2]], 'map.at': lambda p, h, f: p[2][h[2]][f],
         'by.value': lambda p, x: ('map', p, x), 'homs': homs}


def defined(theory):
    """the boxes that the theories define, from their own text"""
    rules = {}
    for t in ('categories/fitting', theory) if theory != 'categories/kleisli' else ('categories/fitting', 'categories/adjoints', theory):
        for n, (l, r) in CASES[t].equations.items():
            if n in CASES[t].boxes: rules[n] = [x[1] for x in l[1:]], r
    return rules


def value(t, env, boxes, rules):
    if t[0] == 'v': return env[t[1]]
    args = [value(x, env, boxes, rules) for x in t[1:]]
    if t[0] in boxes: return boxes[t[0]](*args)
    names, body = rules[t[0]]
    return value(body, dict(zip(names, args)), boxes, rules)


def names_in(t, out):
    if t[0] == 'v': return out
    for i, x in enumerate(t[1:]):
        if x[0] == 'v': out.setdefault(x[1], set()).add((t[0], i))
        else: names_in(x, out)
    return out


WHERE = {'categories/fitting': {'k': C.CATEGORIES}, 'categories/adjoints': {'t': ADJ + [NONE, 3]}, 'categories/kleisli': {'t': ADJ + [NONE, 3]}, 'categories/yoneda': {}}
def kinds(theory, sides):
    """what stands for each variable: the first variable of these theories is the category, the adjunction or the functor"""
    uses = {}
    for s in sides: names_in(s, uses)
    out = {}
    for v, at in uses.items():
        boxes = {b for b, _ in at}
        first = {b for b, i in at if i == 0}
        if theory == 'categories/yoneda':
            out[v] = ([h for h in natural_maps()] if any(b in ('natural', 'key', 'from.there') and i == 1 for b, i in at) else MONOIDS if 'full' in first else C.CATEGORIES if first & {'homs', 'category', 'leaving'}
                      else ACTS + [3] if first & {'acting', 'acted.by', 'natural', 'key', 'from.there'} else N)
        else:
            out[v] = WHERE[theory][{'categories/fitting': 'k'}.get(theory, 't')] if first and first - {'with'} else ADJ if ('rival', 1) in at or any(b in ('swap.over', 'swap.back') and i == 1 for b, i in at) else N
    return out


def holds(theory, sides, boxes=BOXES, times=60):
    what, rules = kinds(theory, sides), defined(theory)
    big = [v for v in what if what[v] is not N]
    for some in itertools.product(*(what[v] for v in big)):
        for _ in range(times):
            env = {**dict(zip(big, some)), **{v: random.randrange(16) for v in what if v not in big}}
            if value(sides[0], env, boxes, rules) != value(sides[1], env, boxes, rules): return False
    return True


@pytest.mark.parametrize('theory', list(WHERE))
def test_all_that_is_assumed_and_said(theory):
    random.seed(1); text = ''.join(open(os.path.join(C.ROOT, theory, f)).read() for f in ('given.chyp', 'says.chyp'))
    mine = [n for n in CASES[theory].equations if f'rule {n} :' in text]                          # not the granted ones, which tests/test_primes.py tries
    assert len(mine) >= 8
    for name in mine: assert holds(theory, CASES[theory].equations[name]), name


def test_the_examples_are_what_they_say():
    assert None not in ADJ and all(typed(k) == k and C.one_of(k) is None for k in (HERE, THERE))
    assert ADJ[2][0] == ADJ[3][0] and ADJ[2][1] != ADJ[3][1]                                      # one left functor with two right ones
    assert all(works(p) for p in ACTS) and len(MONOIDS) >= 3


def test_all_natural_maps():
    """every natural map to these functors is known by one value: a search of all of them, without the lemma"""
    for p in ACTS[:3]:
        k, place, move = p
        for a in (sure(here, 1, 1), sure(here, 2, 2)):
            out = [f for f in N if start(k, f) == a]
            ways = [[x for x in N if place[x] == end(k, f) != 15] for f in out]
            maps = 0
            def grow(i, h):
                nonlocal maps
                if i == len(out): maps += 1; return
                for x in ways[i]:
                    h[out[i]] = x
                    if all(h[k[f][g]] == move[h[f]][g] for f in h for g in N if k[f][g] in h): grow(i + 1, h)
                    del h[out[i]]
            grow(0, {})
            assert maps == sum(place[x] == a for x in N)


@pytest.mark.parametrize('theory, law, box, wrong', [
    ('categories/adjoints', 'enter_past', 'unit.to', lambda t, x: start(lower(t), x)), ('categories/adjoints', 'lift_triangle', 'counit.to', lambda t, y: start(upper(t), y)),
    ('categories/adjoints', 'drop_triangle', 'unit.to', lambda t, x: 0), ('categories/adjoints', 'rival_left', 'rival', lambda t, s: s),
    ('categories/adjoints', 'move_back', 'rival', lambda t, s: s),
    ('categories/yoneda', 'sends_after', 'map.at', lambda p, h, f: h[2]), ('categories/yoneda', 'act_place', 'place.of', lambda p, x: 15),
    ('categories/yoneda', 'act_two', 'acted', lambda p, x, f: p[2][f][x]), ('categories/yoneda', 'yoneda_back', 'from.place', lambda p, h: 15),
    ('categories/fitting', 'fit_ends', 'end.of', start)])
def test_wrong_boxes_are_found(theory, law, box, wrong):
    random.seed(2)
    assert not holds(theory, CASES[theory].equations[law], {**BOXES, box: wrong})
