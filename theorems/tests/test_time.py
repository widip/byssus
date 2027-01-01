"""computer/time: polynomial time for any computer. Its rules are computed for both cases, byssus's programs and lists of clauses, with traces made here in Python. And computer/counts, computer/evaluator and
computer/overhead: their counts are compared with real derivations. Tested, not proved.
Needs Chyp in PYTHONPATH."""
import functools
import itertools
import random
import re
from pathlib import Path

import pytest

pytest.importorskip('chyp.parser')
import test_complexity as programs      # noqa: E402
import test_computer as clauses         # noqa: E402
from test_complexity import FAILS, HOLDS, NO, SAME, YES, at, after, both, rules, size, stated, summed, then, truth, value      # noqa: E402
from test_computer import V, full, lst, number, unify      # noqa: E402


HERE = Path(__file__).resolve().parent.parent


# ------------------------------------------------------------ byssus's programs. A trace is (program, input, answer, effort, the traces of the parts)
def history(p, x, left=None):
    """the one trace of p on x"""
    left = left or [300]
    left[0] -= 1
    if left[0] < 0 or type(p) is not tuple: raise programs.Endless
    name, part = p
    if name == 'run': parts = [history(*programs.halves(x), left)]
    elif name == 'then' and type(part) is tuple:
        first = history(part[0], x, left)
        parts = [first, history(part[1], first[2], left)]
    elif name == 'both' and type(part) is tuple: parts = [history(q, x, left) for q in part]
    else: parts = []
    y, e = programs.work(p, x)
    return p, x, y, e, parts


FST, SND, RUN = YES, NO, ('run', 'run')
# ((P . Q) . x) -> Q on what P gives on x
AFTER = then(both(then(FST, SND), then(both(then(FST, FST), SND), RUN)), RUN)
def always(v): return ('always', v)
def pev(p, x): return then(both(always(x), SAME), p)


class Programs:
    """comp is that of computer/laws: pev(then.text, (P . Q)), where then.text is a program that runs both"""
    WORLD = [x for x in programs.WORLD if size(x) < 12]
    PROGRAMS = programs.PROGRAMS
    BOUNDS = programs.BOUNDS

    @staticmethod
    def comp(p, q): return pev(AFTER, (p, q))

    @staticmethod
    @functools.cache
    def traces(p, x):
        try: return [history(p, x)]
        except programs.Endless: return []

    @staticmethod
    def answer(w): return w[2]
    @staticmethod
    def time(w): return size(w[2]) + w[3]
    @staticmethod
    def is_trace(p, x, w): return type(w) is tuple and w[:2] == (p, x)

    @staticmethod
    def first(w):
        try: return w[4][1][4][0][4][1][4][1][4][0]
        except (IndexError, TypeError): return 'no trace'
    @staticmethod
    def second(w):
        try: return w[4][1][4][1][4][0]
        except (IndexError, TypeError): return 'no trace'
    @staticmethod
    def cost(p, q): return [20 * (size(p) + size(q)) + 40, 40]


class Texts:
    """the case that is used most: the text p.then(q)"""
    comp = staticmethod(then)
    cost = staticmethod(lambda p, q: [1])
    first = staticmethod(lambda w: w[4][0] if w[4:] and w[4] else 'no trace')
    second = staticmethod(lambda w: w[4][1] if w[4:] and w[4][1:] else 'no trace')


for n in ('WORLD', 'PROGRAMS', 'BOUNDS', 'traces', 'answer', 'time', 'is_trace'):
    setattr(Texts, n, Programs.__dict__[n])


# ------------------------------------------------------------ lists of clauses. A trace is a derivation: (number of the clause, things for its variables, the goal, the traces of its goals)
def said(t, s):
    """what the text t says, if s is the list of things for the variables"""
    kind, t = t
    if kind == 'thing': return t
    if kind == 'pair': return said(t[0], s), said(t[1], s)
    while t != 'zero': t, s = t[1], s[1]
    return s[0]


def listing(x):
    while type(x) is tuple:
        yield x[0]
        x = x[1]


@functools.cache
def variables(t):
    if t[0] == 'thing': return 0
    if t[0] == 'pair': return max(variables(t[1][0]), variables(t[1][1]))
    n, t = 1, t[1]
    while t != 'zero': n, t = n + 1, t[1]
    return n


def derive(p, goal, at_, trail):
    for i, c in enumerate(p):
        s = lst(*(V() for _ in range(variables(c))))
        head, goals = said(c, s)
        mark = len(trail)
        if unify(head, goal, at_, trail):
            for parts in derive_all(p, goals, at_, trail): yield i, s, goal, parts
        while len(trail) > mark: del at_[trail.pop()]


def derive_all(p, goals, at_, trail):
    goals = clauses.walk(goals, at_)
    if goals == 'nil': yield ()
    elif type(goals) is tuple:
        for w in derive(p, goals[0], at_, trail):
            for ws in derive_all(p, goals[1], at_, trail): yield (w, *ws)


def filled(w, at_): return w[0], full(w[1], at_, lambda: 'nil'), full(w[2], at_, lambda: 'nil'), tuple(filled(v, at_) for v in w[3])


def right(p, w):
    """the check of a derivation, from the words above and nothing else"""
    i, s, goal, parts = w
    return i < len(p) and said(p[i], s) == (goal, lst(*(v[2] for v in parts))) and all(right(p, v) for v in parts)


@functools.cache
def goal_size(x): return size(x)
def weight(w): return goal_size(w[2]) + goal_size(w[1]) + sum(map(weight, w[3]))


def text(*made): return lst(*map(clauses.text, made))
THEN = lambda P, Q, X, Y, Z: (('then', (P, Q), X, Z), [('prove', P, ('go', (X, Y))), ('prove', Q, ('go', (Y, Z)))])      # noqa: E731
EVAL = [c for n, cs in clauses.EVALUATOR.items() if n != 'run' for c in cs]
SPLIT = text(lambda X, Y, Z: (('go', Z, (X, Y)), [('append', X, Y, Z)]), *clauses.APPEND)      # many answers
GLUE = text(lambda X, Y, Z: (('go', (X, Y), Z), [('append', X, Y, Z)]), *clauses.APPEND)
TURN = text(lambda X, Y: (('go', (X, Y), (Y, X)), []))                                         # none, if the input isn't a pair
ONE = text(lambda X, Y: (('go', (X, Y), X), []), lambda X, Y: (('go', (X, Y), Y), []))
TWICE = text(lambda X: (('go', X, (X, X)), []))
AGAIN = text(lambda X: (('go', X, X), []), lambda X: (('go', X, X), []))                       # two traces, one answer


class Clauses:
    """comp is the list of clauses that runs P and then Q with the evaluator, which is made of clauses too: go(X, Z) :- then((P . Q), X, Z)."""
    WORLD = ['nil', 'a', lst('a'), lst('a', 'b'), (lst('a'), lst('b')), (('a', 'b'), 'c')]
    PROGRAMS = [SPLIT, GLUE, TURN, ONE, TWICE, AGAIN, 'nil']
    BOUNDS = [[1], [30, 5], [400, 60], [900, 100, 9]]

    @staticmethod
    @functools.cache
    def comp(p, q): return text(lambda X, Z: (('go', X, Z), [('then', (p, q), X, Z)]), THEN, *EVAL)

    @staticmethod
    @functools.cache
    def traces(p, x):
        at_, y = {}, V()
        return [filled(w, at_) for w in itertools.islice(derive(list(listing(p)), ('go', (x, y)), at_, []), 6)]

    @staticmethod
    def answer(w): return w[2][1][1]
    time = staticmethod(functools.cache(lambda w: weight(w)))
    @staticmethod
    @functools.cache
    def is_trace(p, x, w):
        return type(w) is tuple and len(w) == 4 and type(w[0]) is int and w[2][0] == 'go' and w[2][1][0] == x and right(list(listing(p)), w)

    @staticmethod
    def inner(w):
        """a trace of the evaluator, prove(P, G), as the trace of P that it is about"""
        found, inst, rest = w[3]
        i, parts = 0, []
        while found[3]: i, found = i + 1, found[3][0]
        while rest[3]: parts, rest = [*parts, rest[3][0]], rest[3][1]
        return i, inst[2][1][0][0], inst[2][1][1][0], tuple(map(Clauses.inner, parts))

    @staticmethod
    def part(w, k):
        if type(w) is tuple and len(w) == 4 and len(w[3]) == 1 and w[3][0][2][0] == 'then': return Clauses.inner(w[3][0][3][k])
        return 'no trace'
    first = staticmethod(lambda w: Clauses.part(w, 0))
    second = staticmethod(lambda w: Clauses.part(w, 1))
    @staticmethod
    def cost(p, q): return [0, 40 * (size(p) + size(q))]


CASES = {'programs': Programs, 'text.then': Texts, 'clauses': Clauses}


# ------------------------------------------------------------ the boxes of computer/time, for each case. "For every" is for every x in WORLD and each of their traces
def boxes(L):
    def got(p, x, w): return L.answer(w) if L.is_trace(p, x, w) else 'a'
    def spent(p, x, w): return L.time(w) if L.is_trace(p, x, w) else 1
    runs = functools.cache(lambda p: [(x, w) for x in L.WORLD for w in L.traces(p, x)])
    def late(p, k): return next((r for r in runs(p) if spent(p, *r) > at(k, size(r[0]))), (L.WORLD[0], 'no trace'))
    def ended(p, x): return truth(bool(L.traces(p, x)))
    def stuck(p): return next((x for x in L.WORLD if not L.traces(p, x)), L.WORLD[0])
    def in_time(p, k): return (lambda r: spent(p, *r) <= at(k, size(r[0])))(late(p, k))
    idle = (next(p for p in L.PROGRAMS if p != 'nil' and all(L.traces(p, x) for x in L.WORLD)), [100, 100])
    def honest(m): return m if type(m) is tuple and len(m) == 2 and type(m[1]) is list and in_time(*m) else idle
    def quick(m): return honest(m)[0]
    def bound(m): return honest(m)[1]
    def time_together(p, q, x, w):
        a = L.first(w)
        s = spent(p, x, a) + spent(q, got(p, x, a), L.second(w))
        return s + at(L.cost(p, q), s)
    return {**programs.BOX, 'got': got, 'spent': spent, 'rest': lambda *a: spent(*a) - size(got(*a)), 'late': lambda p, k: list(late(p, k)), 'ended': ended, 'stuck': stuck, 'quick': quick, 'bound': bound,
            'idle': lambda: idle, 'pack': lambda p, k: (p, k), 'spare': lambda m, x, w: at(bound(m), size(x)) - spent(quick(m), x, w), 'comp': L.comp, 'cost': L.cost, 'first.part': L.first,
            'second.part': L.second, 'slack': lambda p, q, x, w: time_together(p, q, x, w) - spent(L.comp(p, q), x, w),
            'sure': lambda m: m if type(m) is tuple and len(m) == 2 and honest(m) is m and ended(m[0], stuck(m[0])) == HOLDS else idle, 'sure.pack': lambda p, k: (p, k)}


def same(rule, given, box, known): return value(rule.lhs, list(given), box, known) == value(rule.rhs, list(given), box, known)


@pytest.fixture(scope='module')
def known(): return rules('computer.time.given', 'computer.time.says')


def some(L, r):
    """a program, an input, and mostly a trace of it"""
    p, x = r.choice(L.PROGRAMS), r.choice(L.WORLD)
    return p, x, r.choice([*L.traces(p, x), *L.traces(p, x), *L.traces(r.choice(L.PROGRAMS), x), 'no trace'])


@pytest.mark.parametrize('case', CASES)
def test_the_rules_about_one_program(case, known):
    L, r = CASES[case], random.Random(case)
    box = boxes(L)
    packs = [(p, k) for p in L.PROGRAMS for k in L.BOUNDS]
    seen = {n: set() for n in ('quick', 'sure', 'trace')}
    for _ in range(150):
        p, x, w = some(L, r)
        assert box['rest'](p, x, w) >= 0 and same(known['size_got'], (p, x, w), box, known)
        seen['trace'].add(L.is_trace(p, x, w))
    for m in packs:
        for x in L.WORLD:
            for w in [*L.traces(box['quick'](m), x), 'no trace']:
                assert box['spare'](m, x, w) >= 0 and same(known['quick_in_time'], (m, x, w), box, known)
            assert L.traces(box['quick'](box['sure'](m)), x)                                # sure_ends
        assert same(known['quick_pack'], m, box, known) and same(known['sure_pack'], m, box, known)
        seen['quick'].add(box['quick'](m) == m[0])
        seen['sure'].add(box['sure'](m) == m)
    assert all(s == {True, False} for s in seen.values())


@pytest.mark.parametrize('case', CASES)
def test_one_after_the_other(case, known):
    """spent_comp, and that the traces of `comp` are those of the two, one after the other. Then the theorems"""
    L = CASES[case]
    box, count, many = boxes(L), 0, 0
    few = L.PROGRAMS if case == 'clauses' else L.PROGRAMS[:3] + L.PROGRAMS[4:6] + L.PROGRAMS[9:13]
    for p, q in itertools.product(few, few):
        for x in L.WORLD:
            found = L.traces(L.comp(p, q), x)
            answers = {L.answer(w) for w in found}
            wanted = {L.answer(b) for a in L.traces(p, x) for b in L.traces(q, L.answer(a))}
            assert answers == wanted or len(found) == 6 and answers <= wanted
            many += len(answers) > 1
            for w in [*found, 'no trace']:
                assert box['slack'](p, q, x, w) >= 0 and same(known['spent_comp'], (p, q, x, w), box, known)
                if w == 'no trace': continue
                assert L.is_trace(p, x, L.first(w)) and L.is_trace(q, L.answer(L.first(w)), L.second(w))
                assert L.answer(L.second(w)) == L.answer(w)
                count += 1
    assert count > 60 and (many > 10) == (case == 'clauses')
    sure = [m for m in itertools.product(few, L.BOUNDS) if box['quick'](m) == m[0]]
    r = random.Random(1)
    for m, n in [(r.choice(sure), r.choice(sure)) for _ in range(12)]:
        for x in L.WORLD:
            for w in L.traces(L.comp(m[0], n[0]), x):
                spent, allowed = box['spent'](L.comp(m[0], n[0]), x, w), at(value(known['bound.then_def'].rhs, [m, n], box, known)[0], size(x))
                assert L.answer(L.first(w)) not in L.WORLD or spent <= allowed              # the bound of n is only known to hold in WORLD


def test_putting_clauses_together_costs_the_same_factor_for_long_inputs():
    """the evaluator is slower than the clauses that it runs, by a factor that doesn't grow with the input: C(s) = a s + b"""
    L, factors = Clauses, []
    for n in (1, 2, 4, 6):
        x = lst(*'ab' * n)
        w = L.traces(L.comp(SPLIT, GLUE), x)[-1]
        assert L.is_trace(L.comp(SPLIT, GLUE), x, w)
        factors.append(L.time(w) / (L.time(L.first(w)) + L.time(L.second(w))))
    assert factors[-1] < 1.2 * factors[0]


@pytest.mark.parametrize('name, box', [('size_got', {'size': lambda x: size(x) + 1}), ('spent_comp', {'cost': lambda p, q: [0]}), ('quick_in_time', {'quick': lambda m: m[0]}),
                                       ('quick_pack', {'late': lambda p, k: ['a', 'no trace']})])
def test_a_wrong_box_is_seen(name, box, known):
    L, right_ = Clauses, boxes(Clauses)
    wrong = {**right_, **box}
    given = {'size_got': [(p, x, w) for p in L.PROGRAMS for x in L.WORLD for w in L.traces(p, x)], 'quick_pack': [(p, k) for p in L.PROGRAMS for k in L.BOUNDS],
             'quick_in_time': [((p, [1]), x, w) for p in L.PROGRAMS for x in L.WORLD for w in L.traces(p, x)],
             'spent_comp': [(p, TURN, x, w) for p in L.PROGRAMS for x in L.WORLD for w in L.traces(L.comp(p, TURN), x)]}[name]
    assert not all(same(known[name], g, wrong, known) for g in given)


# ------------------------------------------------------------ computer/counts, computer/evaluator and computer/overhead: how long clauses take
# The empty list of goals takes 1, and each goal 1 more than what its own goals take together. prove.n(P, G, n) is true if some derivation of G from P takes n at most
def takes(w): return 1 + sum(1 + takes(v) for v in w[3])
def inferences(w): return 1 + sum(map(inferences, w[3]))


@functools.cache
def quickest(p, goal):
    """what the quickest derivation takes, or None if there is none"""
    return min((takes(filled(w, at_)) for at_ in [{}] for w in itertools.islice(derive(list(listing(p)), goal, at_, []), 40)), default=None)


def proves(p, goal, n): return (q := quickest(p, goal)) is not None and q <= n
def proves_all(p, goals, n):
    some = [quickest(p, g) for g in listing(goals)]
    return None not in some and 1 + sum(1 + q for q in some) <= n


def reads(n): return 2 + reads(n[1]) if type(n) is tuple else 1
def reading(t):
    """what it takes to say what a text says. Of what isn't a text, nothing is asked"""
    kind, x = t if type(t) is tuple else (t, t)
    if kind == 'variable': return 2 + reads(x)
    return 3 + reading(x[0]) + reading(x[1]) if kind == 'pair' and type(x) is tuple else 1


def length(p): return 1 + 2 * len(list(listing(p)))
def most(p): return max(map(reading, listing(p)), default=1)
def price(p): return length(p) + most(p) + 7


class Nothing(Exception):
    """this box gives no answer"""


def apart(x):
    if type(x) is not tuple: raise Nothing
    return list(x)


def what_it_says(s, t):
    try: return said(t, s)
    except (ValueError, TypeError, IndexError) as e: raise Nothing from e


def only(b):
    if not b: raise Nothing
    return []


SAID = {**{n: (lambda c=c: [c]) for n, c in clauses.CONSTANT.items()}, 'pair': lambda a, b: [(a, b)], 'apart': apart, 'split': lambda x: [x, x], 'stop': lambda x: [], 'inst': lambda s, t: [what_it_says(s, t)],
        'in': lambda c, p: only(c in listing(p)), 'prove': lambda p, g: only(quickest(p, g) is not None), 'prove.n': lambda *a: only(proves(*a)), 'all.n': lambda *a: only(proves_all(*a)),
        'any': lambda: [10 ** 9], 'join': lambda a, b: only(a == b) or [a], 'unbend': lambda a, b: only(a == b), 'n_1': lambda: [1], 'add': lambda a, b: [a + b], 'max': lambda a, b: [max(a, b)], 'reads': lambda n: [reads(n)],
        'reading': lambda x: [reading(x)], 'len': lambda p: [length(p)], 'most': lambda p: [most(p)], 'pay': lambda p, n: [price(p) * n], 'clauses': lambda i: [clauses.TABLE[i][0]],
        'name': lambda i: [clauses.TABLE[i][1]], 'later.i': lambda: ['i.later']}


def comes_out(g, given, known, box=SAID):
    """what comes out of a diagram, or None if something in it isn't true"""
    val, todo = dict(zip(g.inputs(), given, strict=True)), list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        args = [val[v] for v in d.s]
        try: out = box[d.value](*args) if d.value in box else comes_out(known[d.value + '_def'].rhs, args, known, box)
        except Nothing: return None
        if out is None: return None
        val.update(zip(d.t, out, strict=True))
    return [val[v] for v in g.outputs()]


OWN = clauses.TABLE['i.later'][0]
NAMES = 'later prove all_none all_more in_first in_more inst_variable inst_thing inst_pair at_zero at_next'.split()


@pytest.fixture(scope='module')
def counted(): return rules('computer.overhead.given', 'computer.overhead.says', 'computer.evaluator.says', 'computer.own_text.says', 'computer.counts.says')


@functools.cache
def uses():
    """for each of the eleven clauses, derivations that start with it: all that the evaluator does for a few programs and inputs"""
    found = {n: [] for n in range(len(NAMES))}
    def walk(w):
        found[w[0]].append(w)
        for v in w[3]: walk(v)
    for p in (SPLIT, GLUE, TURN, AGAIN):
        for x in Clauses.WORLD:
            for w in Clauses.traces(p, x)[:2]:
                at_ = {}
                walk(filled(next(derive(list(listing(OWN)), ('prove', (p, w[2])), at_, [])), at_))
                if type(x) is tuple: walk(filled(next(derive(list(listing(OWN)), ('later', (((p, x[0]), x[1]), w[2][1][1])), at_ := {}, [])), at_))
    return found


def near(r, n): return max(1, n + r.choice([0, 0, 0, 1, 5, -1, -n // 2]))


def one_clause(r, k=None, n=None):
    """things for the variables of a clause, the clause, its list, and what its goals take"""
    w = r.choice(uses()[n] if n is not None else [w for ws in uses().values() for w in ws[:50] if len(w[3]) == k])
    return w[1], list(listing(OWN))[w[0]], OWN, [near(r, takes(v)) for v in w[3]], r.randrange(1, 4)


def goal_of(r):
    """a program, a goal that mostly follows, and about what it takes"""
    p, x = r.choice(Clauses.PROGRAMS[:-1]), r.choice(Clauses.WORLD)
    w = Clauses.traces(p, x)
    goal = r.choice(w)[2] if w and r.random() < .9 else ('go', (x, r.choice(Clauses.WORLD)))
    return p, goal, near(r, quickest(p, goal) or 5)


def goals_of(r):
    p, goal, n = goal_of(r)
    more = [g for g in (goal, ('go', ('a', 'a')), goal) if r.random() < .5]
    return p, goal, lst(*more), n, near(r, 1 + sum(1 + (quickest(p, g) or 5) for g in more))


def in_turn(r, some=Clauses.PROGRAMS):
    """two programs, x, y and z, where mostly the first gives y for x, and the second z for y"""
    while True:
        p, q, x = r.choice(some), r.choice(some), r.choice(Clauses.WORLD)
        for w in Clauses.traces(p, x)[:2]:
            for v in Clauses.traces(q, Clauses.answer(w))[:1]: return p, q, x, Clauses.answer(w), Clauses.answer(v), near(r, takes(w)), near(r, takes(v))


def number_(r): return r.randrange(1, 30)
def a_text(r): return clauses.some_text(r)
def program(r): return r.choice(Clauses.PROGRAMS)
def first_input(r):
    """a program and an input that is a pair, in parts"""
    while True:
        p, x = r.choice((GLUE, TURN, ONE)), r.choice(Clauses.WORLD)
        for w in Clauses.traces(p, x)[:1]: return p, *x, Clauses.answer(w), near(r, takes(w))


NUMBERS = 'add_one add_some n_1_one n_1_some tick_one tick_some max_one max_some max_turn max_group max_same'.split()
GIVEN = {'prove_counted': lambda r: goal_of(r)[:2], 'counted_prove': goal_of, 'prove.n_most': lambda r: (*goal_of(r), number_(r)), 'prove.n_more': lambda r: (r.choice([p[0] for p in Clauses.PROGRAMS[:-1]]), *goal_of(r)),
         'all.n_none': lambda r: (program(r), number_(r)), 'all.n_more': goals_of,
         'prove.n_clause': lambda r: (lambda s, c, p, ns, n: (s, c, p, n + sum(1 + m for m in ns)))(*one_clause(r, r.randrange(4))),
         **{f'clause_{k}': lambda r, k=k: (lambda s, c, p, ns, n: (s, c, p, *ns, n))(*one_clause(r, k)) for k in (1, 2, 3)},
         **{f'own.{n}_in': lambda r, i=i: (lambda s, c, p, ns, n: (*listing(s), *ns, n))(*one_clause(r, n=i)) for i, n in enumerate(NAMES)},
         'finds_fast': goal_of, 'pev_fast': first_input, 'then_fast': in_turn, 'comp_fast': lambda r: in_turn(r, (TURN, TWICE, AGAIN)),
         'reads_zero': lambda r: (), 'reads_next': lambda r: (number(r.randrange(4)),), 'reads_one': lambda r: (number(r.randrange(4)),), 'reads_some': lambda r: (number(r.randrange(4)),),
         'reading_variable': lambda r: (number(r.randrange(4)),), 'reading_pair': lambda r: (a_text(r), a_text(r)), **{n: lambda r: (a_text(r),) for n in ('reading_thing', 'reading_one', 'reading_some')},
         'len_more': lambda r: (a_text(r), program(r)), 'most_more': lambda r: (a_text(r), program(r)), **{n: lambda r: (program(r),) for n in ('len_one', 'len_some', 'most_one', 'most_some', 'pay_first')},
         'pay_add': lambda r: (program(r), number_(r), number_(r)), 'pay_one': lambda r: (program(r), number_(r)), 'pay_some': lambda r: (program(r), number_(r))}


def test_every_rule_with_a_count_is_tried(counted):
    """the rules on c.fast only say what that set is, and those of wires are in tests/test_mirror.py"""
    files = ['computer.counts.given', 'computer.counts.says', 'computer.evaluator.given', 'computer.evaluator.says', 'computer.overhead.given', 'computer.overhead.says', 'granted.maximum']
    names = {n for f in files for n in stated(f)} | {n for n in stated('computer.own_text.says') if n.startswith('own.') and n.endswith('_in')}
    assert names - set(GIVEN) - set(NUMBERS) == {n for n in names if n.startswith('fast_')} | {'later_one', 'later_some', 'later_clauses', 'later_name', 'later_means', 'finds', 'right', 'slide', 'slide_right',
                                                                                              'open_one', 'open_two'}


@pytest.mark.parametrize('name', [*GIVEN, *NUMBERS])
def test_the_rules_with_a_count(name, counted):
    """on real derivations: both sides are true for the same things, and that is often"""
    r, rule, true = random.Random(name), counted[name], 0
    for _ in range(12 if name in ('comp_fast', 'pev_fast', 'then_fast') else 40):
        given = list(GIVEN[name](r)) if name in GIVEN else [number_(r) for _ in rule.lhs.inputs()]
        a, b = comes_out(rule.lhs, given, counted), comes_out(rule.rhs, given, counted)
        assert a == b, given
        true += a is not None
    assert true > 3


@pytest.mark.parametrize('name, box', [('finds_fast', {'pay': lambda p, n: [1]}), ('all.n_more', {'n_1': lambda: [0]}), ('comp_fast', {'pay': lambda p, n: [n]}),
                                       ('prove.n_most', {'max': lambda a, b: [min(a, b)]}), ('clause_2', {'n_1': lambda: [0]})])
def test_a_wrong_count_is_seen(name, box, counted):
    r, rule = random.Random(1), counted[name]
    given = [list(GIVEN[name](r)) for _ in range(40)]
    assert any(comes_out(rule.lhs, g, counted, {**SAID, **box}) != comes_out(rule.rhs, g, counted, {**SAID, **box}) for g in given)


def test_what_a_derivation_takes_is_less_than_two_for_each_inference():
    for p in Clauses.PROGRAMS:
        for x in Clauses.WORLD:
            for w in Clauses.traces(p, x): assert takes(w) == 2 * inferences(w) - 1


# ------------------------------------------------------------ computer/traces and computer/composition: a trace of clauses is an answer, and its time that of its quickest derivation
@pytest.fixture(scope='module')
def traces(): return rules('computer.traces.given', 'computer.traces.says', 'computer.composition.says')


def leaves(x): return sum(map(leaves, x)) if type(x) is tuple else 1
def part_of(k): return lambda x: [x[k] if type(x) is tuple and len(x) == 2 else 'nil']
SHORT = [TURN, TWICE, AGAIN, ONE]                                                               # noqa: E305
FROM = {}                                                                                       # comp(P, Q) -> P and Q, which can be read from it


def joined(p, q, known):
    """comp(P, Q), made as computer/overhead makes it"""
    c, = comes_out(known['comp_def'].rhs, [p, q], known)
    assert FROM.setdefault(c, (p, q)) == (p, q)
    return c


def traces_of(p, x): return [(p, (x, Clauses.answer(w))) for w in Clauses.traces(p, x)]
def between(p, q, x, z):
    """mid: a y that P gives for x and Q takes to z, and any value if there is none"""
    return next((y for _, (_, y) in traces_of(p, x) if proves(q, ('go', (y, z)), 10 ** 9)), 'nil')


def is_it(p, x, w): return type(w) is tuple and w[0] == p and type(w[1]) is tuple and w[1][0] == x and proves(p, ('go', w[1]), 10 ** 9)
def first_part(w):
    if type(w) is tuple and w[0] in FROM and type(w[1]) is tuple: return (FROM[w[0]][0], (w[1][0], between(*FROM[w[0]], *w[1])))
    return 'nil'
def second_part(w):                                                                             # noqa: E302
    if type(w) is tuple and w[0] in FROM and type(w[1]) is tuple: return (FROM[w[0]][1], (between(*FROM[w[0]], *w[1]), w[1][1]))
    return 'nil'


def in_r(z):
    (p,), (rest,) = part_of(0)(z), part_of(1)(z)
    return is_it(p, part_of(0)(rest)[0], part_of(1)(rest)[0])


TRACE = {**SAID, 'left': part_of(0), 'right': part_of(1), 'if': lambda b, x, y: [x if b == 'yes' else y], 'yes': lambda: ['yes'], 'no': lambda: ['no'], 'counts': lambda p, g: [(p, g)],
         'counted': lambda c, n: only(proves(*c, n)), 'least': lambda c: [quickest(*c) or 7], 'size.more': lambda x: [leaves(x) - 1], 'no.time': lambda: [0], 'minus': lambda a, b: [max(0, a - b)],
         'is.trace': lambda *a: only(is_it(*a)), 'r.trace': lambda: ['r.trace'], 'in.set': lambda r, z: only(in_r(z)), 'test': lambda r, z: ['yes' if in_r(z) else 'no'], 'mid': lambda *a: [between(*a)],
         'first.part': lambda w: [first_part(w)], 'second.part': lambda w: [second_part(w)], 'cost': lambda p, q: [(p, q)], 'f.join': lambda: ['f.join'], 'c.join.time': lambda: ['c.join.time'],
         'prove.i': lambda: ['i.prove']}
TRACE['clauses'] = lambda i: [OWN if i == 'i.prove' else clauses.TABLE[i][0]]
TRACE['name'] = lambda i: ['prove' if i == 'i.prove' else clauses.TABLE[i][1]]


@pytest.fixture(scope='module')
def box_(traces):
    """the boxes, where poly.at, seen and claim are what the file says that they are"""
    def by(name, *given): return comes_out(traces[name].rhs, list(given), traces, TRACE)
    return TRACE | {'poly.at': lambda k, s: by('cost_at', *k, s), 'seen': lambda f, u: by('join_seen', u), 'claim': lambda c, b, u: by('claim_is', b, u)}


def trace_of(r):
    """P, x and w: mostly a trace"""
    p, x = r.choice(SHORT), r.choice(Clauses.WORLD)
    return p, x, r.choice([*traces_of(p, x), *traces_of(p, x), *traces_of(r.choice(SHORT), x), (p, (x, 'b')), 'nil', ('a', 'b')])


def together_(r, known):
    """P, Q, x and w, where w is mostly a trace of comp(P, Q) on x"""
    p, q, x, _, z, *_ = in_turn(r, SHORT[:3])
    c = joined(p, q, known)
    return p, q, x, (c, (x, z)) if r.random() < .8 else r.choice([(c, (x, 'b')), (c, ('b', z)), 'nil', (p, (x, z)), (c, 'a')])


SEEN = {'size_got': lambda r, k: trace_of(r), 'spent_comp': together_, 'size_nil': lambda r, k: (), 'no.time_none': lambda r, k: (), 'trace_is': lambda r, k: ((lambda p, x, w: (p, (x, w)))(*trace_of(r)),),
        'test_yes': lambda r, k: ('r.trace', (lambda p, x, w: (p, (x, w)))(*trace_of(r))), 'least_in': lambda r, k: (goal_of(r)[:2], number_(r)), 'least_most': lambda r, k: (goal_of(r)[:2], number_(r)),
        'counts_are': lambda r, k: goal_of(r), 'add_minus': lambda r, k: (number_(r), number_(r)), 'max_add': lambda r, k: (number_(r), r.randrange(20)), 'add_max': lambda r, k: (number_(r), number_(r), number_(r)),
        'left_pair': lambda r, k: ('a', 'b'), 'right_pair': lambda r, k: ('a', 'b'), 'if_yes': lambda r, k: ('a', 'b'), 'if_no': lambda r, k: ('a', 'b'), 'prove.i_clauses': lambda r, k: (),
        'prove.i_name': lambda r, k: (), 'first_is': lambda r, k: (lambda p, q, x, y, z, *_: (joined(p, q, k), (p, q, x, z))[1])(*in_turn(r, SHORT[:3])),
        'second_is': lambda r, k: (lambda p, q, x, y, z, *_: (joined(p, q, k), (p, q, x, z))[1])(*in_turn(r, SHORT[:3]))}


@pytest.mark.parametrize('name', SEEN)
def test_the_rules_about_traces(name, traces, box_):
    r, true, by_hand = random.Random(name), 0, name == 'prove.i_name'
    for _ in range(1 if not traces[name].lhs.inputs() else 12 if 'comp' in name or name.endswith('_is') else 60):
        given = list(SEEN[name](r, traces))
        a, b = comes_out(traces[name].lhs, given, traces, box_), comes_out(traces[name].rhs, given, traces, box_)
        assert a == b and not by_hand or a == b == ['prove'], (given, a, b)
        true += a is not None
    assert true > 3 or not traces[name].lhs.inputs()


def test_every_other_rule_about_traces_is_known_here(traces):
    """What is left: what can be copied and erased, and the rules below, that speak of chosen places or only say what a name stands for"""
    names = {n for f in ('computer.traces.given', 'computer.traces.says', 'computer.composition.given', 'granted.least_number', 'granted.limited_difference', 'granted.by_cases') for n in stated(f)}
    assert {n for n in names - set(SEEN) if not n.endswith(('_one', '_some'))} == {'place_there', 'cases', 'mid_is', 'cost_at', 'join_seen', 'claim_is', 'run_trace'}


def test_the_thing_between(traces, box_):
    """mid_is: there is a y exactly if there is one at mid(P, Q, x, z). And the time of a trace is that of the quickest derivation (run_trace: a run is a trace, and its answer)"""
    r, seen = random.Random(2), set()
    for _ in range(60):
        p, q, x, z = r.choice(SHORT), r.choice(SHORT), r.choice(Clauses.WORLD), r.choice(Clauses.WORLD)
        some_ = any(proves(q, ('go', (y, z)), 10 ** 9) for _, (_, y) in traces_of(p, x))
        assert (comes_out(traces['mid_is'].rhs, [p, q, x, z], traces, box_) is not None) == some_
        seen.add(some_)
        assert sorted(map(str, (comes_out(traces['got_def'].rhs, [p, x, w], traces, box_)[0] for w in traces_of(p, x)))) == sorted(str(Clauses.answer(w)) for w in Clauses.traces(p, x))
    assert seen == {True, False}


def test_the_cost_is_a_polynomial(traces, box_):
    """cost_at: comp.cost(P, Q, s, s) is a + b s"""
    for p in SHORT[:2]:
        for q in SHORT[:2]:
            at_ = [box_['poly.at']((p, q), s)[0] for s in range(1, 9)]
            assert len({b - a for a, b in itertools.pairwise(at_)}) == 1 and at_[0] > 0 and at_[1] > at_[0]


def test_the_laws_are_those_of_computer_time():
    """spent_comp, run_trace and size_got are the laws of computer/time, letter by letter, with split for copy and stop for del"""
    def read(theory, part):
        t = re.sub(r'#.*', '', (HERE / theory / f'{part}.chyp').read_text())
        return {n: ' '.join(re.sub(r'(?<![\w.])copy(?![\w.])', 'split', re.sub(r'(?<![\w.])del(?![\w.])', 'stop', law)).split()) for n, law in re.findall(r'^rule (\S+) :((?:.*\n)(?:  .*\n)*)', t, re.M)}
    time_, here = read('computer/time', 'given'), read('computer/traces', 'says')
    for n in ('spent_comp', 'run_trace', 'size_got'): assert time_[n] == here[n]
    assert time_['spent_comp'] != here['size_got']


def test_proof_by_cases():
    """place_there and cases of granted/by_cases, for all sets of two things, all functions from three things and all claims about them. With any place where f(u) is in the set, `cases` is false"""
    wrong = 0
    for r, f in itertools.product([set(), {0}, {1}, {0, 1}], itertools.product((0, 1), repeat=3)):
        for yes, no in itertools.product(itertools.product((False, True), repeat=3), repeat=2):
            inside = [u for u in range(3) if f[u] in r]
            at_ = next((u for u in inside if not yes[u]), (inside or [0])[0])
            out = next((u for u in range(3) if not no[u]), 0)
            assert all(f[at_] in r for u in inside)
            true = all((yes if f[u] in r else no)[u] for u in range(3))
            assert true or not (yes[at_] and no[out])
            wrong += yes[(inside or [0])[0]] and no[out] and not true
    assert wrong


@pytest.mark.parametrize('name, box', [('spent_comp', {'cost': lambda p, q: [None], 'poly.at': lambda k, s: [0]}), ('least_most', {'max': lambda a, b: [min(a, b)]}), ('size_got', {'size.more': lambda x: [leaves(x)], 'no.time': lambda: [1]}),
                                       ('max_add', {'max': lambda a, b: [a]}), ('first_is', {'mid': lambda *a: ['a']})])
def test_a_wrong_box_about_traces_is_seen(name, box, traces, box_):
    r = random.Random(1)
    given = [list(SEEN[name](r, traces)) for _ in range(12)]
    def both(g): return [comes_out(side, g, traces, {**box_, **box}) for side in (traces[name].lhs, traces[name].rhs)]
    if name == 'size_got': assert all(a == b for a, b in map(both, given))                      # it holds for any size, as it says what `rest` is
    else: assert any(a != b for a, b in map(both, given))


def reaches(theory, root):
    """The files that the three files of a theory import, and what those import."""
    seen, left = set(), [root / theory / f'{part}.chyp' for part in ('given', 'says', 'proof')]
    while left:
        file = left.pop()
        if file in seen or not file.exists():
            continue
        seen.add(file)
        left += [root / (name.replace('.', '/') + '.chyp') for name in re.findall(r'^import (\S+)', file.read_text(), re.M)]
    return seen


# A bound is within(a, b), for numbers from 0 on. With subtraction there are numbers below 0, and the two together prove that every number is at most every other
def together(theory, root):
    files = {str(file.relative_to(root)) for file in reaches(theory, root)}
    return {'complexity/polynomials/given.chyp', 'granted/whole_numbers.chyp'} <= files


def test_no_theory_has_bounds_and_subtraction():
    theories = [str(file.parent.relative_to(HERE)) for file in HERE.glob('*/**/proof.chyp')]
    assert len(theories) > 150
    assert [theory for theory in theories if together(theory, HERE)] == []


def test_bounds_with_subtraction_are_seen(tmp_path):
    (tmp_path / 'granted').mkdir()
    (tmp_path / 'granted/whole_numbers.chyp').write_text('')
    for name, imports in (('complexity/polynomials', []), ('one', ['complexity.polynomials.given']), ('two', ['one.given', 'granted.whole_numbers'])):
        (tmp_path / name).mkdir(parents=True)
        (tmp_path / name / 'given.chyp').write_text(''.join(f'import {i}\n' for i in imports))
    assert not together('one', tmp_path) and together('two', tmp_path)
