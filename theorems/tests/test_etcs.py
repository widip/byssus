"""Lawvere's axioms and what follows from them (core/limits, core/fixed_points, etcs/), tried on real sets and maps: every law and theorem, read from the files. A finite set is its size, a map is
a table, and "nowhere" is None. The numbers are a set of their own, and maps from them are compared on the first 20. Needs Chyp in PYTHONPATH."""
import os
import random
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(HERE, 'tools')]
pytest.importorskip('chyp.parser')
from theories import CASES                      # noqa: E402

N = 'N'


def elements(a): return range(a) if isinstance(a, int) else range(20) if a == N else [(x, y) for x in list(elements(a[1]))[:5] for y in list(elements(a[2]))[:5]]


class Map:
    def __init__(self, a, b, f): self.a, self.b, self.f = a, b, f; self.same = (a, b, tuple(map(f, elements(a))))
    def __eq__(self, other): return isinstance(other, Map) and self.same == other.same
    def __hash__(self): return hash(self.same)
    def __repr__(self): return f'{self.a}->{self.b}{list(self.same[2])}'


def real(f): return lambda *maps: None if any(m is None for m in maps) else f(*maps)
def still(a): return Map(a, a, lambda x: x)
def point(a, x): return Map(1, a, lambda _: x)


ONE = still(1)
follow = real(lambda f, g: Map(f.a, g.b, lambda x: g.f(f.f(x))) if f.b == g.a else None)
start, end = real(lambda f: still(f.a)), real(lambda f: still(f.b))


class OutOfReach(Exception):
    """a set that these tests don't have, such as the maps from the numbers"""


def plus(a, b):
    if isinstance(a, int) and isinstance(b, int): return a + b
    raise OutOfReach


def power(b, a):
    if isinstance(a, int) and isinstance(b, int) and b ** a < 3000: return b ** a
    raise OutOfReach


# products, and the part where two maps are the same
def times(a, b): return a * b if isinstance(a, int) and isinstance(b, int) else ('x', a, b)
def halves(a, b, z): return divmod(z, b) if isinstance(times(a, b), int) else z
def whole(a, b, x, y): return x * b + y if isinstance(times(a, b), int) else (x, y)


def agreeing(f, g):
    at = [x for x in elements(f.a) if f.f(x) == g.f(x)]
    if isinstance(f.a, int) or not at or f.a == N and max(at) < 10: return at
    raise OutOfReach


def agreeing_set(f, g): return still(f.a) if f.same == g.same else Map(len(agreeing(f, g)), f.a, lambda i: agreeing(f, g)[i])
def beside(f, g): return f.a == g.a and f.b == g.b


def through(h, f, g):
    if not beside(f, g) or h.b != f.a: return None
    if f.same == g.same: return h
    at = agreeing(f, g)
    return Map(h.a, len(at), lambda x: at.index(h.f(x))) if all(h.f(x) in at for x in elements(h.a)) else None


SETS = {'with': follow, 'start.of': start, 'end.of': end, 'one.of': lambda: ONE, 'to.one': real(lambda f: Map(f.a, 1, lambda x: 0)),
        'first.of': real(lambda a, b: Map(times(a.a, b.a), a.a, lambda z: halves(a.a, b.a, z)[0])), 'second.of': real(lambda a, b: Map(times(a.a, b.a), b.a, lambda z: halves(a.a, b.a, z)[1])),
        'pairing': real(lambda f, g: Map(f.a, times(f.b, g.b), lambda x: whole(f.b, g.b, f.f(x), g.f(x))) if f.a == g.a else None),
        'equal.part': real(lambda f, g: agreeing_set(f, g) if beside(f, g) else None), 'through.part': real(through)}


# the same read backwards: sums, and two maps glued together
def glued(f, g):
    if not isinstance(f.a, int) or not isinstance(f.b, int): raise OutOfReach
    to = list(elements(f.b))
    for x in elements(f.a):
        p, q = to[f.f(x)], to[g.f(x)]; to = [q if t == p else t for t in to]
    return [sorted(set(to)).index(t) for t in to]


def from_glued(h, f, g):
    if not beside(f, g) or h.a != f.b or follow(f, h) != follow(g, h): return None
    to = glued(f, g); return Map(len(set(to)), h.b, lambda i: h.f(to.index(i)))


SUMS = {'with': lambda f, g: follow(g, f), 'start.of': end, 'end.of': start, 'one.of': lambda: still(0), 'to.one': real(lambda f: Map(0, f.b, lambda x: x)),
        'first.of': real(lambda a, b: Map(a.a, plus(a.a, b.a), lambda x: x)), 'second.of': real(lambda a, b: Map(b.a, plus(a.a, b.a), lambda x: a.a + x)),
        'pairing': real(lambda f, g: Map(plus(f.a, g.a), f.b, lambda z: f.f(z) if z < f.a else g.f(z - f.a)) if f.b == g.b else None),
        'equal.part': real(lambda f, g: Map(f.b, len(set(glued(f, g))), lambda x: glued(f, g)[x]) if beside(f, g) else None), 'through.part': real(from_glued)}


# the boxes of etcs/axioms
def curried(c, a, g): return Map(c.a, power(g.b, a.a), lambda x: sum(g.f(whole(c.a, a.a, x, i)) * g.b ** i for i in range(a.a))) if g.a == times(c.a, a.a) else None
def apart(f, g): return next((point(f.a, x) for x in elements(f.a) if f.f(x) != g.f(x)), ONE) if f and g and beside(f, g) else ONE


def sequence(a, f):
    if a.a != 1 or not a.b == f.a == f.b: return None

    def at(n):
        x = a.f(0)
        for _ in range(n): x = f.f(x)
        return x
    return Map(N, a.b, at)


def back(f):
    if f.a == 0 and f.b != 0: return None
    first = {}
    for x in elements(f.a): first.setdefault(f.f(x), x)
    return Map(f.b, f.a, lambda y: first.get(y, 0))


def part(k):
    def one(x, a, b):
        if x.a != 1 or x.b != plus(a.a, b.a): return None
        z = x.f(0); return [point(a.a, z), None][z >= a.a] if k == 0 else point(b.a, z - a.a) if z >= a.a else None
    return real(one)


BOXES = {'when': lambda x, y, z, w: z if x == y else w, 'functions': real(lambda a, b: still(power(b.a, a.a))), 'calling': real(lambda a, b: Map(power(b.a, a.a) * a.a, b.a, lambda z: z // a.a // b.a ** (z % a.a) % b.a)),
         'curried': real(curried), 'nat.zero': lambda: point(N, 0), 'nat.next': lambda: Map(N, N, lambda n: n + 1), 'sequence': real(sequence), 'apart.in': apart, 'back.of': real(back),
         'some.of': real(lambda f: point(f.a, 0) if f.a != 0 else None), 'to.empty': real(lambda f: still(0) if f.a == 0 else None), 'left.part': part(0), 'right.part': part(1),
         'this.one': lambda: point(3, 0), 'that.one': lambda: point(3, 2)}


def matched(f, g, way):
    """the map that Cantor and Bernstein's theorem gives, or the map back. Go back from x along g, then f, and so on: if that ends in the set where f starts, take f, and if not, back along g"""
    if N in (f.a, f.b, g.a, g.b) or not all(isinstance(s, int) for s in (f.a, f.b, g.a, g.b)): raise OutOfReach
    if (f.a, f.b) != (g.b, g.a): return f           # the theorem says nothing about it
    there, back = pairs(f.f, g.f, range(f.a), range(f.b), None); return Map(f.a, f.b, there.get) if way else Map(f.b, f.a, back.get)


def pairs(f, g, a, b, top):
    from_f, from_g, there = {f(x): x for x in a}, {g(y): y for y in b}, {}
    for x in a if top is None else range(top):
        at, seen = x, set()
        while at in from_g and at not in seen:
            seen.add(at); y = from_g[at]
            if y not in from_f: there[x] = from_g[x]; break
            at = from_f[y]
        else: there[x] = f(x)
    return there, {y: x for x, y in there.items()}


BOXES['matching'], BOXES['matching.back'] = real(lambda f, g: matched(f, g, 1)), real(lambda f, g: matched(f, g, 0))
# a category is a value too
KIND = {'sets': lambda: SETS, 'limits': lambda k: k, 'category': lambda k: k, 'backwards': lambda k: SUMS if k is SETS else SETS}
OF_A_KIND = set(SETS) | {'nothing', 'product.set', 'own.value', 'row.of', 'bent'}


def value(t, given, box, known):
    if t[0] == 'v': return given[t[1]]
    args = [value(x, given, box, known) for x in t[1:]]
    if any(isinstance(m, Map) and isinstance(m.a, int) and m.a > 3000 for m in args): raise OutOfReach
    if t[0] in KIND: return KIND[t[0]](*args)
    if t[0] == 'nothing': return None
    if t[0] in SETS: return args[0][t[0]](*args[1:])
    if t[0] in box: return box[t[0]](*args)
    return value(known[t[0]], args, box, known)


def any_map():
    if random.random() < .06: return None
    a, b = random.choice([0, 1, 1, 1, 2, 2, 3]), random.choice([0, 1, 1, 2, 2, 3])
    if a and not b: b = 1
    if random.random() < .3: return still(a)
    if random.random() < .08: return random.choice([point(N, random.randrange(4)), BOXES['nat.next'](), still(N), Map(N, 2, lambda n: n % 2), Map(N, 2, lambda n: int(n < 3)), Map(N, 2, lambda n: 0)])
    to = [random.randrange(b) for _ in range(a)]; return Map(a, b, lambda x: to[x])


def fitting(names):
    """maps that fit in the laws about exponentials: a is a set, and one of the others is a map from a product or to a set of maps"""
    given = [any_map() for _ in names]
    if random.random() < .5 and len(given) >= 2:
        a, b, c = random.choice([0, 1, 2]), random.choice([1, 2]), random.choice([0, 1, 2]); i = random.randrange(len(given))
        kinds = random.choice([(c * a, b), (c, b ** a), (a * a, 2), (1, a or 1)]); to = [random.randrange(kinds[1]) for _ in range(kinds[0])]
        given = [still(random.choice([a, b, c])) for _ in given]; given[i] = Map(*kinds, lambda x: to[x])
    return given


def definitions(theory, seen):
    if theory in seen: return {}
    seen.add(theory); case = CASES[theory]; out = {}
    for below in case['on']: out.update(definitions(below, seen))
    out.update({b: case.equations[b][1] for b in case.boxes if b in case.equations and case.equations[b][0][0] == b})
    return out


def boxes(t): return {t[0]}.union(*map(boxes, t[1:])) if t[0] != 'v' else set()


def size(t): return t[1] + 1 if t[0] == 'v' else max([0, *map(size, t[1:])])
def kinds(t, out):
    if t[0] == 'v': return out
    if t[0] in OF_A_KIND | {'limits', 'backwards', 'category'} and t[1][0] == 'v': out.add(t[1][1])
    for x in t[1:]: kinds(x, out)
    return out


def tried(theory, rule, box=BOXES, times=400):
    """how often the two sides are the same, and are something; False if they once differ"""
    left, right = CASES[theory].equations[rule]; known = definitions(theory, set()); n = max(size(left), size(right)); of = kinds(right, kinds(left, set())); real = 0
    for i in range(times):
        given = fitting(range(n))
        for k in of: given[k] = [SETS, SUMS][i % 2 if theory == 'core/limits' else 0]
        try: a, b = value(left, given, box, known), value(right, given, box, known)
        except OutOfReach: continue
        if a != b: return False
        real += a is not None
    return real or True


THEORIES = ['core/limits', 'core/fixed_points', 'etcs/axioms', 'etcs/sets', 'etcs/truth', 'etcs/cantor', 'etcs/numbers', 'etcs/induction', 'etcs/adding', 'etcs/subsets', 'etcs/power', 'etcs/commuting', 'etcs/names', 'etcs/images', 'etcs/one_to_one', 'etcs/same_size']


@pytest.mark.parametrize('theory', THEORIES)
def test_all_that_is_assumed_and_said(theory):
    random.seed(theory)
    # granted/function_of_choice speaks of the boxes of other theories too
    others = {'less', 'factor', 'sigma', 'core', 'mers', 'whole', 'on', 'add', 'mod', 'rise', 'fall', 'cofactor', 'most', 'minus', 'factorial', 'totient', 'r.exp', 'tested', 'real', 'inverse.in', 'at', 'lim', 'seq.sums', 'prime_weight', 'r.log', 'seq.products', 'send', 'in.part', 'product', 'plus', 'power', 'gcd', 'over', 'square'}
    rules = [r for r, (a, b) in CASES[theory].equations.items() if r not in CASES[theory].boxes and not r.startswith(('dup.', 'drop.')) and not boxes(a) & others]
    assert len(rules) >= 6
    for r in rules: assert tried(theory, r) is not False, r


@pytest.mark.parametrize('law, box, wrong', [
    ('curried_call', 'curried', lambda c, a, g: c and a and g and curried(c, a, g) and Map(c.a, power(g.b, a.a), lambda x: sum(g.f(whole(c.a, a.a, x, i)) * g.b ** (a.a - 1 - i) for i in range(a.a)))), ('apart_differ', 'apart.in', lambda f, g: ONE), ('choice_back', 'back.of', lambda f: f), ('call_curried', 'curried', real(lambda c, a, g: c)),
    ('sequence_next', 'sequence', real(lambda a, f: f)), ('some_or_none', 'some.of', lambda f: None), ('two_parts', 'right.part', lambda x, a, b: None), ('this_or_that', 'that.one', lambda: point(3, 0))])
def test_a_wrong_box_is_seen(law, box, wrong):
    random.seed(3)
    assert tried('etcs/axioms', law, times=2000) is not False and tried('etcs/axioms', law, {**BOXES, box: wrong}, times=2000) is False


def test_a_law_that_was_false():
    """without its condition, curried_call says that 2 x 0 = 1 x 0 makes 2 and 1 the same: it was assumed so at first"""
    a, b, g = still(0), still(3), still(2)
    known = definitions('etcs/axioms', set())
    left = ('curried', ('from.set', ('v', 0)), ('from.set', ('v', 1)), ('follow', ('beside', ('from.set', ('v', 0)), ('v', 0), ('from.set', ('v', 1))), ('calling', ('from.set', ('v', 1)), ('from.set', ('v', 2)))))
    assert value(left, [g, a, b], BOXES, known) is not None and end(g) != BOXES['functions'](a, b)


def test_cantor_on_every_table():
    """each of the 16 tables of yes and no with two rows lacks the bent diagonal"""
    known = definitions('etcs/cantor', set())
    for k in range(16):
        table = Map(4, 2, lambda x: k >> x & 1); bent = value(('bent.by', ('v', 0), ('v', 1), ('other.one',)), [still(2), table], BOXES, known)
        rows = [value(('row.at', ('v', 0), ('v', 1)), [point(2, x), table], BOXES, known) for x in range(2)]
        assert None not in (bent, *rows) and bent not in rows


def test_image_of_every_small_map():
    """image(f) says yes for the elements that f reaches, and no for the others, for every map f from a set of 1, 2 or 3 elements"""
    known = definitions('etcs/images', set())
    for a in (1, 2, 3):
        for b in (1, 2, 3):
            for k in range(b ** a):
                f = Map(a, b, lambda x: k // b ** x % b); said = value(('image', ('v', 0)), [f], BOXES, known)
                reached = [f.f(x) for x in range(a)]; yes, no = (value((w,), [], BOXES, known).f(0) for w in ('says.yes', 'says.no'))
                assert yes != no and said == Map(b, 2, lambda y: yes if y in reached else no)


def test_cantor_and_bernstein():
    """the granted theorem, on every two maps between sets of up to 3 elements, and on one-to-one maps from the numbers to the numbers that miss some, where neither map is the answer"""
    known = definitions('etcs/one_to_one', set()); laws = CASES['etcs/same_size'].equations; seen = 0
    maps = [Map(a, b, lambda x, k=k, b=b: k // b ** x % b) for a in range(4) for b in range(4) if b or not a for k in range(b ** a)]
    for f in maps:
        for g in maps:
            if (f.a, f.b) != (g.b, g.a): continue
            for law in ('match_there', 'match_back'):
                left, right = (value(side, [f, g], BOXES, known) for side in laws[law]); assert left == right; seen += left is not None
    assert seen > 500
    wrong = {**BOXES, 'matching.back': lambda f, g: f}; swap, three = Map(3, 3, lambda x: (x + 1) % 3), still(3)
    assert value(laws['match_there'][0], [swap, three], wrong, known) != value(laws['match_there'][1], [swap, three], wrong, known)
    for f, g in ((lambda n: n + 1, lambda n: n + 1), (lambda n: 2 * n, lambda n: 2 * n + 1), (lambda n: 3 * n + 2, lambda n: n + 4)):
        there, back = pairs(f, g, range(2000), range(2000), 200)
        assert len(back) == 200 and set(range(40)) <= set(back)         # one to one, and it misses none of the first 40


def test_one_to_one_is_right():
    """met.left(f) = met.right(f) exactly for the maps f that are one to one"""
    known = definitions('etcs/one_to_one', set()); half = lambda w, f: value((w, ('v', 0)), [f], BOXES, known)
    for a in range(4):
        for b in range(1, 4):
            for k in range(b ** a):
                f = Map(a, b, lambda x: k // b ** x % b); assert (half('met.left', f) == half('met.right', f)) == (len({f.f(x) for x in range(a)}) == a)
