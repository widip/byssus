"""computer/time: polynomial time for any computer. Its rules are computed for both cases, byssus's programs and lists of clauses, with traces made here in Python. And computer/overhead: its count of what
the evaluator of clauses does is compared with real derivations. Tested, not proved.
Needs Chyp in PYTHONPATH."""
import functools
import itertools
import random

import pytest

pytest.importorskip('chyp.parser')
import test_complexity as programs      # noqa: E402
import test_computer as clauses         # noqa: E402
from test_complexity import FAILS, HOLDS, NO, SAME, YES, at, after, both, rules, size, stated, summed, then, truth, value      # noqa: E402
from test_computer import V, full, lst, number, unify      # noqa: E402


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


# ------------------------------------------------------------ computer/overhead: inferences. A derivation as in that theory is 'leaf' or (i, k, r)
def forest(ws): return (ws[0][0] + 1, forest(ws[0][3]), forest(ws[1:])) if ws else 'leaf'
def inferences(w): return 1 + sum(map(inferences, w[3]))
def steps(w): return 0 if w == 'leaf' else 1 + steps(w[1]) + steps(w[2])


def reading(p):
    """the goals of inst and at for the text of the first clause"""
    def count(t):
        kind, t = t
        if kind == 'thing': return 1
        if kind == 'pair': return 1 + count(t[0]) + count(t[1])
        n = 2
        while t != 'zero': n, t = n + 1, t[1]
        return n
    return count(p[0]) if type(p) is tuple else 0


def others(p): return p[1] if type(p) is tuple else p
def from_(p, i): return p if i == 1 else from_(others(p), i - 1)
def here(p): return int(type(p) is tuple)
def before(p, i): return sum(here(from_(p, j)) for j in range(1, i))
def unread(p, i): return sum(reading(from_(p, j)) for j in range(1, i))
def room(p): return here(p) + reading(p) + room(others(p)) if type(p) is tuple else 0
def reach(p, i): return before(p, i) + here(from_(p, i)) + reading(from_(p, i))
def left(p, i): return unread(p, i) + room(others(from_(p, i)))
def prove_one(p, i, k): return 1 + reach(p, i) + prove_all(p, k)
def prove_all(p, w): return 1 if w == 'leaf' else 1 + prove_one(p, *w[:2]) + prove_all(p, w[2])
def extra(p, w): return 0 if w == 'leaf' else left(p, w[0]) + extra(p, w[1]) + extra(p, w[2])
def chain(n): return (1, 'leaf', chain(n - 1)) if n else 'leaf'


# then.text: P and then Q, for the pair (P . Q) and an input. pev(p, x): p with its first input filled in
JOIN = text(lambda P, Q, X, Y, Z: (('go', ((P, Q), X), Z), [('prove', P, ('go', (X, Y))), ('prove', Q, ('go', (Y, Z)))]), *EVAL)
def part_done(p, x): return text(lambda A, B: (('go', A, B), [('later', (p, x), A, B)]), *clauses.LATER, *EVAL)


def value_at(f, w):
    kind, p = f
    if kind == 'part': return before(p, w) + unread(p, w) + room(from_(p, w))
    return prove_all(p, w) + extra(p, w) - 1 - (3 + room(p)) * steps(w)


COUNT = {'n_0': lambda: 0, 'n_1': lambda: 1, 'one': lambda: 1, 'add': lambda a, b: a + b, 'plus': lambda a, b: a + b, 'mul': lambda a, b: a * b, 'sub': lambda a, b: a - b, 'leaf': lambda: 'leaf',
         'fork': lambda i, k, r: (i, k, r), 'steps': steps, 'others': others, 'from': from_, 'here': here, 'reading': reading, 'before': before, 'unread': unread, 'room': room, 'prove.all': prove_all,
         'extra': extra, 'then.text': lambda: JOIN, 'both.goals': lambda p, q, i, k, j, m: (1, chain(prove_one(p, i, k) - 1), (1, chain(prove_one(q, j, m) - 1), 'leaf')),
         'part': lambda p: ('part', p), 'gap': lambda p: ('gap', p), 'at': value_at}


def tree(r, deep=3): return 'leaf' if not deep or r.random() < .3 else (r.randrange(1, 6), tree(r, deep - 1), tree(r, deep - 1))


def test_the_rules_of_the_count():
    known, r = rules('computer.overhead.given', 'computer.overhead.says'), random.Random(6)
    names = [n for n in stated('computer.overhead.given') + stated('computer.overhead.says')]
    lists, tried = [SPLIT, TURN, ONE, AGAIN, 'nil', JOIN], 0
    kinds = {'p': lambda: r.choice(lists), 'i': lambda: r.randrange(1, 6), 'w': lambda: tree(r), 'n': lambda: r.randrange(9)}
    asked = {'steps_leaf': '', 'steps_fork': 'iww', 'at_part': 'pi', 'at_gap': 'pw', 'all_fork': 'piww', 'extra_fork': 'piww', 'steps_both': 'ppiwiw', 'all_paid': 'pw', 'one_paid': 'piw',
             'then_overhead': 'ppiwiwnn', **{n: 'pi' for n in ('from_next', 'before_next', 'unread_next', 'reach_left')},
             **{n: 'p' for n in ('from_one', 'before_one', 'unread_one', 'room_is', 'all_leaf', 'extra_leaf')}}
    assert set(names) == set(asked)
    for n in names:
        for _ in range(25):
            given = [kinds[k]() for k in asked[n]]
            assert same(known[n], given, COUNT, known), n
            tried += 1
            if n == 'then_overhead': assert value(known['unused_def'].rhs, given, COUNT, known)[0] >= 0
    assert tried == 25 * len(asked)
    wrong = {**COUNT, 'room': lambda p: room(p) // 2}
    assert not all(same(known['then_overhead'], [kinds[k]() for k in asked['then_overhead']], wrong, known) for _ in range(25))


def evaluated(p, w):
    """the derivation that the evaluator, as clauses, finds for the goal of w, and that is about w"""
    at_ = {}
    for v in itertools.islice(derive(list(listing(text(*EVAL))), ('prove', (p, w[2])), at_, []), 6):
        v = filled(v, at_)
        if forest([Clauses.inner(v)]) == forest([w]): return v


def test_the_count_is_that_of_real_derivations():
    seen = set()
    for p in Clauses.PROGRAMS:
        for x in Clauses.WORLD:
            for w in Clauses.traces(p, x):
                i, k, _ = forest([w])
                v = evaluated(p, w)
                assert steps(forest([w])) == inferences(w) and inferences(v) == prove_one(p, i, k) <= (3 + room(p)) * inferences(w)
                seen.add(i)
    assert seen == {1, 2}


def test_the_count_for_two_programs_together():
    """with the `comp` of computer/laws: the evaluator runs then.text, which runs P and Q with the evaluator"""
    known, count = rules('computer.overhead.given'), 0
    for p, q, x in ((TURN, ONE, ('a', 'b')), (AGAIN, TURN, ('a', 'b')), (TWICE, GLUE, 'nil')):
        a = Clauses.traces(p, x)[0]
        b = Clauses.traces(q, Clauses.answer(a))[0]
        (i, k, _), (j, m, _) = forest([a]), forest([b])
        found = Clauses.traces(part_done(JOIN, (p, q)), x)[0]
        joined = Clauses.traces(JOIN, ((p, q), x))[0]                     # P and Q below one clause: the real both.goals
        both_goals = forest(joined[3])
        assert Clauses.answer(found) == Clauses.answer(b) and joined[0] == 0
        assert steps(both_goals) == prove_one(p, i, k) + prove_one(q, j, m)
        assert [inferences(found)] == value(known['comp.steps_def'].rhs, [p, q, i, k, j, m], {**COUNT, 'both.goals': lambda *_: both_goals}, known)
        count += 1
    assert count == 3


def test_induction_on_trees():
    """granted/structure, for every function that three states can compute. States stand for trees"""
    known, r, failed = rules('granted.structure'), random.Random(2), 0
    for _ in range(400):
        table = {k: r.randrange(3) for k in itertools.product(range(2), range(3), range(3))}
        start, says = r.randrange(3), [r.randrange(2) for _ in range(3)]
        reached = {start: 'leaf'}
        while more := {table[x, a, b]: (x, reached[a], reached[b]) for x in range(2) for a in reached for b in reached if table[x, a, b] not in reached}: reached.update(more)
        def state(w): return start if w == 'leaf' else table[w[0], state(w[1]), state(w[2])]
        def f(w): return says[state(w)]
        def last(_, v):
            places = [(x, reached[a], reached[b]) for x in range(2) for a in reached for b in reached if says[a] == v == says[b]]
            return next((p for p in places if f(p) != v), places[0] if places else (0, 'leaf', 'leaf'))
        box = {'leaf': lambda: 'leaf', 'fork': lambda *w: w, 'at': lambda _, w: f(w), 'last.fork': last, 'choice': lambda a, x, y: x if a == HOLDS else y, 'alike': lambda a, b: truth(a == b)}
        for v in (0, 1):
            for w in reached.values():
                assert same(known['left_good'], ('f', v), box, known) and same(known['right_good'], ('f', v), box, known) and same(known['by_forks'], ('f', v, w), box, known)
                assert same(known['dup.last.fork'], ('f', v), box, known)
                failed += not same(known['by_forks'], ('f', v, w), {**box, 'last.fork': lambda _, v: (0, 'leaf', 'leaf')}, known)
    assert failed
