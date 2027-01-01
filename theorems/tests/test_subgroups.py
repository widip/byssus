"""core/subgroups: every law and every theorem, on groups with 24 elements, their subgroups and the maps between them, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_subgroups.py"""
import itertools
import os
import random
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
from theories import CASES                                                                          # noqa: E402

N = range(24)
MOVES = list(itertools.permutations(range(4)))                                                      # the first one is the unit
def table(f): return tuple(tuple(f(a, b) for b in N) for a in N)


MOVING = table(lambda a, b: MOVES.index(tuple(MOVES[a][i] for i in MOVES[b])))                      # the changes of places of four things: not commutative
ROUND = table(lambda a, b: (a + b) % 24)
SPLIT = table(lambda a, b: (a % 12 + b % 12) % 12 + 12 * (a // 12 ^ b // 12))                       # Z/12 x Z/2
LEAST = table(min)                                                                                  # no group
GROUPS = [MOVING, ROUND, SPLIT]
grouped = lambda k: k if k in GROUPS else ROUND
unit = lambda k: 0
inverse = lambda k, x: k[x].index(0)


def made(k, some):
    """the subgroup that these elements make"""
    out = {0}; new = {0}
    while new:
        new = {k[a][b] for a in new for b in some} - out; out |= new
    return frozenset(out)


def is_subgroup(k, s): return 0 in s and all(k[a][b] in s for a in s for b in s)
def is_normal(k, s): return is_subgroup(k, s) and all(k[k[y][h]][inverse(k, y)] in s for h in s for y in N)
def is_map(c): return c[0] in GROUPS and c[1] in GROUPS and all(c[2][c[0][a][b]] == c[1][c[2][a]][c[2][b]] for a in N for b in N)


random.seed(0)
SETS = list({made(k, random.sample(N, n)) for k in GROUPS for n in (0, 1, 1, 1, 2) for _ in range(12)}) + [frozenset({0, 5}), frozenset({3, 4}), frozenset()]
def powers(k, x, n=24):
    out = [0]
    while len(out) < n: out.append(k[out[-1]][x])
    return tuple(out)


def along(a, b, sent):
    """the map that sends these elements so, or None"""
    f, todo = {0: 0}, [0]
    while todo:
        x = todo.pop()
        for g, h in sent.items():
            y, z = a[x][g], b[f[x]][h]
            if y not in f: f[y] = z; todo.append(y)
            elif f[y] != z: return None
    return (a, b, tuple(f[x] for x in N)) if len(f) == 24 else None


SWAP, TURN = MOVES.index((1, 0, 2, 3)), MOVES.index((1, 2, 3, 0))
FOUND = {along(MOVING, b, {SWAP: g, TURN: h}) for b in GROUPS for g in N for h in N} | {along(ROUND, b, {1: g}) for b in GROUPS for g in N} | {along(SPLIT, b, {1: g, 12: h}) for b in GROUPS for g in N for h in N}
MAPS = random.sample(sorted(FOUND - {None}), 60) + [along(MOVING, MOVING, {SWAP: SWAP, TURN: TURN}), (MOVING, SPLIT, (0,) * 24)]
NO_MAPS = [(ROUND, ROUND, tuple(a * a % 24 for a in N)), (MOVING, ROUND, tuple(N)), (LEAST, LEAST, tuple(N))]
between = lambda c: c if is_map(c) else (ROUND, ROUND, (0,) * 24)


def class_of(k, s, x):
    if not is_subgroup(k, s): return 0
    return min(k[x][h] for h in s)                                                                  # 0 is the unit, so it stands for the subgroup


def back_to(c, y): return min((x for x in N if c[2][x] == y), default=7)
def from_of(c, y): return back_to(c, c[1][inverse(c[1], class_of(c[1], frozenset(c[2]), y))][y])


BOXES = {'with': lambda k, x, y: k[x][y], 'unit': unit, 'inverse': inverse, 'grouped': grouped, 'send': lambda c, x: c[2][x], 'source': lambda c: c[0], 'target': lambda c: c[1], 'between': between,
         'sum.of': lambda k: k, 'ring': lambda k: k if k in (ROUND, SPLIT) else ROUND, 'class.of': class_of, 'normal': lambda k, s: s if is_normal(k, s) else frozenset(N),
         'kernel': lambda c: frozenset(x for x in N if c[2][x] == 0), 'image.of': lambda c: frozenset(c[2]), 'back.to': back_to, 'from.of': from_of}
BOXES['rest.of'] = lambda k, s, x: k[inverse(k, class_of(k, s, x))][x]
KINDS = {**{(b, 0): GROUPS for b in ('with', 'inverse', 'class.of', 'rest.of')}, ('grouped', 0): [*GROUPS, LEAST], ('ring', 0): [*GROUPS, LEAST], ('class.of', 1): SETS, ('rest.of', 1): SETS, ('normal', 1): SETS, ('between', 0): MAPS + NO_MAPS, ('send', 0): MAPS, ('back.to', 0): MAPS}


def kinds(t, out):
    if t[0] == 'v': return out
    for i, x in enumerate(t[1:]):
        if x[0] == 'v' and (t[0], i) in KINDS: out[x[1]] = KINDS[t[0], i]
        elif x[0] == 'v': out.setdefault(x[1], N)
        else: kinds(x, out)
    return out


def value(t, env, boxes): return env[t[1]] if t[0] == 'v' else boxes[t[0]](*(value(x, env, boxes) for x in t[1:]))


def holds(sides, boxes=BOXES, times=1500):
    what = kinds(sides[1], kinds(sides[0], {}))
    for _ in range(times):
        env = {v: random.choice(w) for v, w in what.items()}
        if value(sides[0], env, boxes) != value(sides[1], env, boxes): return False
    return True


def test_the_examples():
    assert all(map(is_map, MAPS)) and not any(map(is_map, NO_MAPS))
    assert sum(is_subgroup(MOVING, s) and not is_normal(MOVING, s) for s in SETS) >= 5
    assert {len(frozenset(c[2])) for c in MAPS} >= {1, 2, 24} and any(c[0] == c[1] == MOVING and len(set(c[2])) == 6 for c in FOUND if c)


def test_all_that_is_assumed_and_said():
    random.seed(1); laws = {n: s for n, s in CASES['core/subgroups'].equations.items()}
    assert len(laws) >= 27
    for n, s in laws.items(): assert holds(s), n


@pytest.mark.parametrize('law, box, wrong', [
    ('class_goes', 'class.of', lambda k, s, x: min([k[x][h] for h in s], default=0)),               # a set that is no subgroup
    ('class_goes', 'class.of', lambda k, s, x: min(k[h][x] for h in s) if is_subgroup(k, s) else 0),  # cosets on the other side
    ('class_unit', 'class.of', lambda k, s, x: max(k[x][h] for h in s) if is_subgroup(k, s) else 0),
    ('normal_goes', 'normal', lambda k, s: s), ('kernel_class', 'kernel', lambda c: frozenset({0})), ('back_there', 'back.to', lambda c, y: y),
    ('image_class', 'image.of', lambda c: frozenset({0})), ('image_part', 'image.of', lambda c: frozenset(N)), ('kernel_class', 'between', lambda c: c)])
def test_false_laws(law, box, wrong):
    random.seed(2)
    boxes = {**BOXES, box: wrong}
    if law == 'image_part': boxes['from.of'] = lambda c, y: back_to(c, y)
    assert not holds(CASES['core/subgroups'].equations[law], boxes)
