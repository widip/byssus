"""core/: every law and every theorem, on real operations, maps, rings and lattices with 16 elements, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_core.py

An operation is a table. A box such as full or ring does what the head of its theory says: it gives back what is such a thing already, and one fixed thing for all others."""
import functools
import itertools
import math
import os
import random
import re
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
from theories import CASES                                                                          # noqa: E402

N = range(16)
table = lambda f: tuple(tuple(f(a, b) for b in N) for a in N)
bits = lambda x: (x >> 3 & 1, x >> 2 & 1, x >> 1 & 1, x & 1)
number = lambda b: b[0] << 3 | b[1] << 2 | b[2] << 1 | b[3]


def squares(plus):
    """the product of two 2x2 matrices of bits, with a given sum of bits"""
    def f(a, b):
        a, b = bits(a), bits(b)
        return number((plus(a[0] & b[0], a[1] & b[2]), plus(a[0] & b[1], a[1] & b[3]), plus(a[2] & b[0], a[3] & b[2]), plus(a[2] & b[1], a[3] & b[3])))
    return table(f)


def turns(a, b):
    """the turns and mirrorings of a polygon with 8 corners"""
    (m, i), (n, j) = divmod(a, 8), divmod(b, 8)
    return (m ^ n) * 8 + ((j - i if n else j + i) % 8)


XOR, AND, OR, MIN, MAX = table(lambda a, b: a ^ b), table(lambda a, b: a & b), table(lambda a, b: a | b), table(min), table(max)
ADD, MUL, EVEN, ODD = table(lambda a, b: (a + b) % 16), table(lambda a, b: a * b % 16), squares(lambda a, b: a ^ b), squares(lambda a, b: a | b)
NIL, TURNS, FIRST, ROAD = table(lambda a, b: 0), table(turns), table(lambda a, b: a), table(lambda a, b: min(a + b, 15))
OPERATIONS = [XOR, AND, OR, MIN, MAX, ADD, MUL, EVEN, ODD, NIL, TURNS, FIRST, ROAD]


def one_of(k):
    return next((e for e in N if all(k[e][x] == x == k[x][e] for x in N)), None)


turned = lambda k: all(k[a][b] == k[b][a] for a in N for b in N)
same = lambda k: all(k[a][a] == a for a in N)
group = lambda k: one_of(k) is not None and all(any(k[b][a] == one_of(k) == k[a][b] for b in N) for a in N)
known = {}


def box(test, other):
    def f(k):
        if (test, k) not in known: known[test, k] = k if test(k) else other
        return known[test, k]
    return f


turning, settled, full, grouped = box(turned, MIN), box(same, MIN), box(lambda k: one_of(k) is not None, MIN), box(group, XOR)
inverse = lambda k, x: next((b for b in N if k[b][x] == one_of(k)), 0)
# a map is (from, to, what it gives)
endo = lambda k, c: c if c[0] == c[1] == k else (k, k, tuple(N))
between = lambda c: c if group(c[0]) and group(c[1]) else (XOR, XOR, (0,) * 16)
MAPS = [(XOR, XOR, tuple(a & 5 for a in N)), (ADD, ADD, tuple(a * 6 % 16 for a in N)), (ADD, XOR, tuple(a & 1 for a in N)), (AND, OR, tuple(15 - a for a in N)), (MIN, MAX, tuple(15 - a for a in N)),
        (TURNS, ADD, tuple(a // 8 * 8 for a in N)), (FIRST, FIRST, tuple(a * 7 % 5 for a in N)), (TURNS, TURNS, tuple(turns(turns(3, a), 5) for a in N)), (MUL, MUL, tuple(a * a % 16 for a in N))]
# a ring is (sum, product)
STONE = XOR, AND
RINGS = [STONE, (ADD, MUL), (XOR, EVEN), (OR, ODD), (MAX, MIN), (MIN, ROAD), (ADD, NIL), (OR, AND), (AND, OR), (XOR, NIL)]
ring, one_in, commuting = box(lambda r: group(r[0]), STONE), box(lambda r: one_of(r[1]) is not None, STONE), box(lambda r: turned(r[1]), STONE)
stone = box(lambda r: group(r[0]) and same(r[1]), STONE)


def lattice(below):
    """from the pairs a, b with a at most b and nothing between them: (join, meet)"""
    le = {(a, a) for a in N} | set(below)
    while le != (more := le | {(a, d) for a, b in le for c, d in le if b == c}): le = more
    best = lambda what, way: next(c for c in what if all(way(c, d) for d in what))
    return (table(lambda a, b: best([c for c in N if (a, c) in le and (b, c) in le], lambda c, d: (c, d) in le)),
            table(lambda a, b: best([c for c in N if (c, a) in le and (c, b) in le], lambda c, d: (d, c) in le)))


chain = lambda a, b: [(i, i + 1) for i in range(a, b)]
CHAIN = lattice(chain(0, 15))
LATTICES = [CHAIN, (OR, AND), lattice([(0, i) for i in range(1, 15)] + [(i, 15) for i in range(1, 15)]), lattice([(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)] + chain(4, 15))]
even = box(lambda l: all(l[1][a][l[0][b][c]] == l[0][l[1][a][b]][l[1][a][c]] for a in N for b in N for c in N), CHAIN)


def category(arrows):
    """15 arrows, each a pair of things, and nothing, which is 15"""
    assert len(arrows) == 15 and all((a, d) in arrows for a, b in arrows for c, d in arrows if b == c)
    return table(lambda f, g: arrows.index((arrows[f][0], arrows[g][1])) if f < 15 > g and arrows[f][1] == arrows[g][0] else 15)


# ways up a chain of 5 things, and 3 things all the same next to a chain of 3
WAYS = [(a, b) for a in range(5) for b in range(a, 5)]
PAIRS = [(a, b) for a in range(3) for b in range(3)] + [(a, b) for a in range(3, 6) for b in range(a, 6)]
UP, BESIDE = category(WAYS), category(PAIRS)
CATEGORIES = [*OPERATIONS, UP, BESIDE]


@functools.lru_cache(None)
def ends(k):
    """(the starts, the ends) of the arrows of a category, or None"""
    if one_of(k) is not None: return ((one_of(k),) * 16,) * 2
    still = [e for e in N if k[e][e] == e and all(k[e][x] in (x, 15) and k[x][e] in (x, 15) for x in N)]
    if not all(k[15][x] == 15 == k[x][15] for x in N): return None
    start, end = (tuple(next((e for e in still if way(e, x) == x), None) if x < 15 else 15 for x in N) for way in (lambda e, x: k[e][x], lambda e, x: k[x][e]))
    return None if None in start or None in end else (start, end)


typed = box(lambda k: ends(k) is not None, MIN)
start, end = (lambda k, x: (ends(k) or ends(MIN))[0][x]), (lambda k, x: (ends(k) or ends(MIN))[1][x])
undoing = lambda k, x: next((b for b in N if k[x][b] == start(k, x) and k[b][x] == end(k, x) and start(k, b) == end(k, x) and end(k, b) == start(k, x)), None)
iso, undo = (lambda k, x: start(k, x) if undoing(k, x) is None else x), (lambda k, x: start(k, x) if undoing(k, x) is None else undoing(k, x))
along = lambda f, a, b: tuple(b.index((f[a[i][0]], f[a[i][1]])) if i < 15 else 15 for i in N)
FUNCTORS = [*MAPS, (UP, UP, along([0, 0, 2, 3, 3], WAYS, WAYS)), (UP, BESIDE, along([3, 3, 4, 5, 5], WAYS, PAIRS)), (BESIDE, BESIDE, along([1, 2, 0, 0, 1, 1], PAIRS, PAIRS)), (UP, BESIDE, (15,) * 16)]
functor = box(lambda c: all(ends(k) for k in c[:2]) and all(c[2][start(c[0], x)] == start(c[1], c[2][x]) and c[2][end(c[0], x)] == end(c[1], c[2][x]) for x in N), (MIN, MIN, (15,) * 16))
# an order is the pairs a, b with a at most b. EQUAL stands for what is no order
order = lambda f: frozenset((a, b) for a in N for b in N if f(a, b))
EQUAL, STEPS, INSIDE = order(lambda a, b: a == b), order(lambda a, b: a <= b), order(lambda a, b: a & b == a)
ORDERS = [EQUAL, STEPS, INSIDE, order(lambda a, b: (b + 1) % (a + 1) == 0), order(lambda a, b: a // 2 <= b // 2), order(lambda a, b: b in (a, (a + 1) % 16))]
partial = box(lambda p: EQUAL <= p and all(a == b or (b, a) not in p for a, b in p) and all((a, d) in p for a, b in p for c, d in p if b == c), EQUAL)
total = box(lambda p: partial(p) == p and all((a, b) in p or (b, a) in p for a in N for b in N), STEPS)
ADJOINT = [(STEPS, STEPS, tuple((a + 1) // 2 for a in N), tuple(min(2 * a, 15) for a in N)), (INSIDE, INSIDE, tuple(a & 5 for a in N), tuple(a | 10 for a in N)), (STEPS, STEPS, tuple(N), (0,) * 16),
           (INSIDE, frozenset((b, a) for a, b in INSIDE), tuple(15 - a for a in N), tuple(15 - a for a in N))]
adjoint = box(lambda g: all(((g[2][a], b) in g[1]) == ((a, g[3][b]) in g[0]) for a in N for b in N), (EQUAL, EQUAL, tuple(N), tuple(N)))
from_above = lambda p: frozenset((b, a) for a, b in p)
flipped = lambda g: (from_above(g[1]), from_above(g[0]), g[3], g[2]) if adjoint(g) == g else g
BOXES = {'with': lambda k, x, y: k[x][y], 'turning': turning, 'settled': settled, 'full': full, 'unit': lambda k: 15 if one_of(k) is None else one_of(k), 'grouped': grouped, 'inverse': inverse,
         'send': lambda c, x: c[2][x], 'source': lambda c: c[0], 'target': lambda c: c[1], 'endo': endo, 'between': between,
         'sum.of': lambda r: r[0], 'product.of': lambda r: r[1], 'ring': ring, 'one.in': one_in, 'commuting': commuting, 'stone': stone,
         'by.left': lambda r, x: (r[0], r[0], r[1][x]), 'by.right': lambda r, x: (r[0], r[0], tuple(r[1][y][x] for y in N)),
         'join.of': lambda l: l[0], 'meet.of': lambda l: l[1], 'opposite': lambda l: (l[1], l[0]), 'even': even,
         'category': typed, 'start.of': start, 'end.of': end, 'iso': iso, 'undo': undo, 'carried': lambda c, x: functor(c)[2][x], 'carried.from': lambda c: functor(c)[0], 'carried.to': lambda c: functor(c)[1], 'when': lambda a, b, c, d: c if a == b else d,
         'all': lambda: 15, 'or': lambda a, b: a | b, 'and': lambda a, b: a & b, 'not': lambda a: 15 - a,
         'at.most': lambda p, a, b: 15 * ((a, b) in partial(p)), 'chain.of': total, 'dual': lambda p: frozenset((b, a) for a, b in partial(p)),
         'order.of': lambda l: order(lambda a, b: l[0][a][b] == b),
         'left.side': lambda g: adjoint(g)[0], 'right.side': lambda g: adjoint(g)[1], 'left.map': lambda g, a: adjoint(g)[2][a], 'right.map': lambda g, a: adjoint(g)[3][a], 'flipped': flipped}
PLACES = {**{(b, 0): OPERATIONS for b in ('with', 'turning', 'settled', 'full', 'unit', 'grouped', 'inverse', 'endo')}, **{(b, 0): MAPS for b in ('send', 'source', 'target', 'between')}, ('endo', 1): MAPS,
          **{(b, 0): RINGS for b in ('sum.of', 'product.of', 'ring', 'one.in', 'commuting', 'stone', 'by.left', 'by.right')}, **{(b, 0): LATTICES for b in ('join.of', 'meet.of', 'even', 'order.of', 'opposite')},
          **{(b, 0): CATEGORIES for b in ('category', 'start.of', 'end.of', 'iso', 'undo')}, **{(b, 0): FUNCTORS for b in ('carried', 'carried.from', 'carried.to')}, **{(b, 0): ORDERS for b in ('at.most', 'chain.of', 'dual')},
          **{(b, 0): ADJOINT for b in ('left.side', 'right.side', 'left.map', 'right.map', 'flipped')}}


def kinds(t, out, here=N):
    if t[0] == 'v': out.setdefault(t[1], here)
    for i, x in enumerate(t[1:] if t[0] != 'v' else ()): kinds(x, out, PLACES.get((t[0], i), N))
    return out


def value(t, env, boxes):
    return env[t[1]] if t[0] == 'v' else boxes[t[0]](*(value(x, env, boxes) for x in t[1:]))


def holds(sides, boxes=BOXES, times=300):
    left, right = sides
    what = kinds(right, kinds(left, {}))
    big = [v for v in what if what[v] is not N]
    for some in itertools.product(*(what[v] for v in big)):
        for _ in range(times):
            env = {**dict(zip(big, some)), **{v: random.randrange(16) for v in what if v not in big}}
            if value(left, env, boxes) != value(right, env, boxes): return False
    return True


@pytest.mark.parametrize('theory', ['core/operations', 'core/maps', 'core/rings', 'core/lattices', 'core/categories', 'core/orders'])
def test_all_that_is_assumed_and_said(theory):
    random.seed(theory)
    assert len(CASES[theory].equations) >= 10
    for name, sides in CASES[theory].equations.items():
        assert holds(sides), name


def test_the_examples_are_what_they_say():
    of_three = lambda k: all(k[k[a][b]][c] == k[a][k[b][c]] for a in N for b in N for c in N)
    assert all(map(of_three, OPERATIONS)) and all(of_three(k) for x in (*RINGS, *LATTICES) for k in x)
    assert [sum(f(k) == k for k in OPERATIONS) for f in (turning, settled, full, grouped)] == [9, 5, 11, 3]
    assert [sum(f(r) == r for r in RINGS) for f in (ring, one_in, commuting, stone)] == [5, 8, 8, 1]
    assert [even(l) == l for l in LATTICES] == [True, True, False, False]
    assert sum(typed(k) == k for k in CATEGORIES) == 13 and [functor(c) == c for c in FUNCTORS].count(True) >= 8
    assert [partial(p) == p for p in ORDERS] == [True, True, True, True, False, False]
    assert [adjoint(g) == g for g in ADJOINT] == [True, True, False, True]


@pytest.mark.parametrize('theory, law, box, wrong', [
    ('core/operations', 'turning_turns', 'turning', lambda k: k), ('core/operations', 'unit_left', 'full', lambda k: k), ('core/operations', 'inverse_right', 'grouped', full),
    ('core/maps', 'send_unit', 'between', lambda c: c), ('core/rings', 'stone_turn', 'stone', ring), ('core/rings', 'one_full', 'one.in', lambda r: r), ('core/rings', 'times_minus', 'ring', lambda r: r),
    ('core/lattices', 'even_join', 'even', lambda l: l),
    ('core/categories', 'carry_two', 'when', lambda a, b, c, d: c), ('core/categories', 'start_with', 'category', lambda k: k), ('core/categories', 'carry_start', 'carried', lambda c, x: c[2][x]), ('core/categories', 'iso_undo', 'iso', lambda k, x: x),
    ('core/orders', 'chain_all', 'chain.of', lambda p: p), ('core/orders', 'below_through', 'at.most', lambda p, a, b: 15 * ((a, b) in p)), ('core/orders', 'left_right', 'right.map', lambda g, a: g[3][a]),
    ('core/orders', 'flipped_twice', 'flipped', lambda g: flipped(adjoint(g))), ('core/orders', 'order_opposite', 'opposite', lambda l: l), ('core/lattices', 'join_opposite', 'opposite', lambda l: (l[1], l[1])),
    ('core/orders', 'chain_dual', 'chain.of', lambda p: total(p) if (0, 1) in p else STEPS)])
def test_no_box_can_be_left_out(theory, law, box, wrong):
    random.seed(1)
    assert not holds(CASES[theory].equations[law], {**BOXES, box: wrong})


NUMBERS = {**BOXES, 'le': lambda p, x, y: 15 * (p * x <= p * y), 'down': lambda p: -p, 'choose': lambda t, x, y: x if t == 15 else y, 'larger': lambda p, x, y: max(x, y) if p > 0 else min(x, y),
           'smaller': lambda p, x, y: min(x, y) if p > 0 else max(x, y), 'rise': lambda p, c, x: x + c, 'fall': lambda p, c, x: c - x,
           'at.most': lambda p, x, y: 15 * (p * x <= p * y), 'chain.of': lambda p: p, 'dual': lambda p: -p}


def test_larger_and_smaller_of_whole_numbers():
    """order/choice, with whole numbers in their order (p = 1), and in the same read from above (p = -1)"""
    random.seed(4); rules = {n: r for n, r in CASES['order/choice'].equations.items() if '_when' not in n}; assert len(rules) >= 23          # the others are tried in tests/test_primes.py
    def ways(t): return {t[1][1]} if t[0] in ('le', 'down', 'larger', 'smaller', 'rise', 'fall', 'chain.of') and t[1][0] == 'v' else set()
    def all_ways(t): return ways(t) | set().union(*map(all_ways, t[1:])) if t[0] != 'v' else set()
    def names(t): return {t[1]} if t[0] == 'v' else set().union(*map(names, t[1:]))
    def right(sides, boxes=NUMBERS):
        up, all_ = all_ways(sides[0]) | all_ways(sides[1]), names(sides[0]) | names(sides[1])
        for _ in range(400):
            env = {v: random.choice((1, -1)) if v in up else random.randint(-6, 6) for v in all_}
            if value(sides[0], env, boxes) != value(sides[1], env, boxes): return False
        return True
    for name, sides in rules.items(): assert right(sides), name
    assert not right(rules['smaller_larger'], {**NUMBERS, 'smaller': NUMBERS['larger']}) and not right(rules['fall_larger'], {**NUMBERS, 'fall': lambda p, c, x: x + c})


# core/functions and core/pairs need more than 16 values: here a value is any whole number from 0 on
bend = lambda f: 2 * f if f >= 0 else -2 * f - 1                                                    # whole numbers with a sign, as numbers from 0 on
line = lambda n: -(n + 1) // 2 if n % 2 else n // 2
#   'one': 0 gives back what it gets, and N + 1 gives N for all.      'shift': 2 T is "T for all", and 2 T + 1 adds T, with T and what goes in read as numbers with a sign
WAYS_TO_READ = {
    'one': (lambda f, x: f - 1 if f else x, lambda x: x + 1, lambda f, g: f if f else g, 0),
    'shift': (lambda f, x: bend(line(f // 2) + line(x)) if f % 2 else f // 2, lambda x: 2 * x,
              lambda f, g: f if f % 2 == 0 else 2 * bend(line(f // 2) + line(g // 2)) + g % 2, 1)}
two = lambda x, y: (x + y) * (x + y + 1) // 2 + y                                                   # Cantor's pairs
half = lambda z: next((n - z + n * (n + 1) // 2, z - n * (n + 1) // 2) for n in [(math.isqrt(8 * z + 1) - 1) // 2])
VALUES = {'value.at': lambda v, f, x: WAYS_TO_READ[v][0](f, x), 'constant': lambda v, x: WAYS_TO_READ[v][1](x), 'chaining': lambda v: WAYS_TO_READ[v][2:], 'chained': lambda v, f, g: WAYS_TO_READ[v][2](f, g),
          'still': lambda v: WAYS_TO_READ[v][3], 'with': lambda k, x, y: k[0](x, y), 'unit': lambda k: k[1], 'when': lambda a, b, x, y: x if a == b else y,
          'apart.at': lambda v, f, g: next((x for x in range(40) if WAYS_TO_READ[v][0](f, x) != WAYS_TO_READ[v][0](g, x)), 0),
          'entry.at': lambda v, f, x: WAYS_TO_READ[v][0](f, x), 'entry.all': lambda v, x: WAYS_TO_READ[v][1](x),
          'pair.of': lambda p, x, y: two(x, y), 'left.of': lambda p, z: half(z)[0], 'right.of': lambda p, z: half(z)[1], 'tidy.of': lambda p, z: two(*half(z))}
VALUES['entry.apart'] = VALUES['apart.at']


def tried(sides, boxes=VALUES):
    what = kinds(sides[1], kinds(sides[0], {}))
    for way in WAYS_TO_READ:
        for _ in range(1500):
            env = {v: random.randrange(random.choice((3, 12, 40))) for v in what}
            env[0] = way                                                                          # the way to read is always the first input
            if value(sides[0], env, boxes) != value(sides[1], env, boxes): return False
    return True


@pytest.mark.parametrize('theory', ['core/functions', 'core/pairs'])
def test_functions_and_pairs(theory):
    random.seed(theory)
    assert len(CASES[theory].equations) >= 5
    for name, sides in CASES[theory].equations.items():
        assert tried(sides), name


@pytest.mark.parametrize('theory, law, box, wrong', [
    ('core/functions', 'value_apart', 'apart.at', lambda v, f, g: 0), ('core/functions', 'value_chained', 'chaining', lambda v: (lambda f, g: WAYS_TO_READ[v][2](g, f), 0)),
    ('core/functions', 'value_constant', 'constant', lambda v, x: x), ('core/pairs', 'right_of_pair', 'pair.of', lambda p, x, y: two(y, x))])
def test_false_laws_of_functions_and_pairs(theory, law, box, wrong):
    random.seed(2)
    assert not tried(CASES[theory].equations[law], {**VALUES, box: wrong})


def test_tables_have_no_one_after_another():
    """A sequence or an array is read with entry.at, and no law may say what "one after another" (chaining) does there: with the laws of algebra/sums all values
    would be the same. R = with(chaining(some_sequences), up, own) has at(R, N) = next(at(N, N)) for each N, so next(T) = T for T = at(R, R)."""
    for where, _, files in os.walk(ROOT):
        for file in {'given.chyp', 'says.chyp'} & set(files):
            for name, rule in re.findall(r'^rule (\S+) :(.*?)(?=^#|^rule |^gen |^def |\Z)', open(os.path.join(where, file)).read(), re.S | re.M):
                boxes = set(re.findall(r'[\w.]+', rule))
                assert not (boxes & {'entry.at', 'some_sequences', 'some_arrays'} and boxes & {'chaining', 'chained', 'still'}), (where, name)


# core/recursion: a value is a number from 0 to 4, a sequence is its first 40 of them, and a program (a, b, c) makes a X X + b X + c I of X in round I, all modulo 5
def loop(g, s, n):
    for i in range(n): s = does(g, s, i)
    return s


does = lambda g, x, i: (g[0] * x * x + g[1] * x + g[2] * i) % 5
LOOPS = {'none': lambda: 0, 'next': lambda n: n + 1, 'at': lambda f, i: f[i], 'does': does, 'loop': loop, 'loops': lambda g, s: tuple(loop(g, s, i) for i in range(40)),
         'goes': lambda g, h, i: h[i + 1] == does(g, h[i], i), 'breaks': lambda g, h: next((i for i in range(39) if h[i + 1] != does(g, h[i], i)), 0), 'choice': lambda c, x, y: x if c else y,
         'some_sequences': lambda: None, 'entry.at': lambda v, f, i: f[i], 'alike': lambda x, y: x == y}


def rounds(sides, boxes=LOOPS):
    """what each input is, a program, a sequence, a number of rounds or a value, is read off from where it goes in"""
    where = {('loop', 0): 'g', ('loops', 0): 'g', ('does', 0): 'g', ('goes', 0): 'g', ('breaks', 0): 'g', ('at', 0): 'f', ('entry.at', 1): 'f', ('goes', 1): 'f', ('breaks', 1): 'f'}
    def look(t, out):
        for i, x in enumerate(t[1:] if t[0] != 'v' else ()): out.update({x[1]: where[t[0], i]} if x[0] == 'v' and (t[0], i) in where else {}); out.setdefault(x[1], 'x') if x[0] == 'v' else look(x, out)
        return out
    what = look(sides[1], look(sides[0], {}))
    for _ in range(500):
        g, env = tuple(random.randrange(5) for _ in range(3)), {}
        for v, k in what.items():
            row = [*boxes['loops'](g, random.randrange(5))]
            if random.random() < .5: row[random.randrange(40)] = random.randrange(5)
            env[v] = {'g': g, 'f': tuple(row), 'x': random.randrange(5)}[k]
        if value(sides[0], env, boxes) != value(sides[1], env, boxes): return False
    return True


def test_recursion():
    random.seed(5); rules = CASES['core/recursion'].equations
    assert {'loop_none', 'loop_next', 'at_loops', 'only_loop'} <= {*rules}
    for name, sides in rules.items(): assert rounds(sides), name
    assert not rounds(rules['loop_next'], {**LOOPS, 'does': lambda g, x, i: does(g, x, i + 1)})
    assert not rounds(rules['only_loop'], {**LOOPS, 'breaks': lambda g, h: 0}) and not rounds(rules['loop_none'], {**LOOPS, 'loop': lambda g, s, n: loop(g, s, n + 1)})


def test_sums_and_jagged_arrays_stay_apart():
    """arrays/jagged puts one sequence after another: at(picked(F, table(G)), N) = at(F, at(G, N)). With "the value at a place" as a map, which algebra/sums has, all values would very likely be the same.
    So no theory may have both below it"""
    below = {}

    def rests_on(theory):
        if theory not in below:
            below[theory] = set()
            folder = os.path.join(ROOT, theory)
            files = [os.path.join(folder, f) for f in os.listdir(folder)] if os.path.isdir(folder) else [folder + '.chyp']
            for file in files:
                for name in re.findall(r'(?m)^import ([\w.]+)', open(file).read()) if file.endswith('.chyp') else []:
                    name = re.sub(r'\.(given|says|proof)$', '', name).replace('.', '/')
                    if name != theory: below[theory] |= {name} | rests_on(name)
        return below[theory]

    given = [os.path.relpath(at, ROOT) for at, _, files in os.walk(ROOT) if 'given.chyp' in files]
    assert 'algebra/sums' in rests_on('matrices/three') and 'arrays/jagged' in rests_on('arrays/loops')
    assert not [t for t in given if {'algebra/sums', 'arrays/jagged'} <= rests_on(t) | {t}]
