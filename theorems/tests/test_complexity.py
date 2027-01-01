"""The theories in complexity/, and granted/cook_levin: their rules are computed on real programs, with a count of steps written here in Python, and on real formulas. The theorem of Cook and Levin is
tried with small random Turing machines as verifiers, and the formula that says "some certificate is accepted". Tested, not proved. Needs Chyp in PYTHONPATH."""
import functools
import itertools
import os
import random
import re

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
parser = pytest.importorskip('chyp.parser')


class Endless(Exception):
    """a run without an answer"""


@functools.cache
def rules(*modules):
    state = parser.parse(''.join(f'import {m}\n' for m in modules), os.path.join(HERE, 'x.chyp'))
    assert not [e for e in state.errors if not e[2].endswith('already defined.')]
    return state.rules


def stated(module):
    with open(os.path.join(HERE, *module.split('.')) + '.chyp') as f:
        return [n for n in re.findall(r'^rule ([\w.]+)', f.read(), re.M) if not n.startswith(('dup.', 'drop.', 'copy_', 'del_'))]


def value(g, given, box, known):
    val, todo = dict(zip(g.inputs(), given)), list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        args = [val[v] for v in d.s]
        if d.value == 'copy': out = args * 2
        elif d.value == 'del': out = []
        elif d.value in box:
            out = box[d.value](*args)
            if len(d.t) == 1: out = [out]                     # `work` has two outputs, and gives a list
        else: out = value(known[d.value + '_def'].rhs, args, box, known)
        val.update(zip(d.t, out, strict=True))
    return [val[v] for v in g.outputs()]


def sides(rule, given, box, known):
    """what both sides give; None if a run in it has no answer"""
    out = []
    for g in (rule.lhs, rule.rhs):
        try: out.append(value(g, given[:len(g.inputs())], box, known))
        except Endless: out.append(None)
    return out


# ------------------------------------------------------------ values: whole numbers, names and pairs. A program is a pair of a name and its parts
def size(x):
    if type(x) is tuple: return size(x[0]) + size(x[1]) + 1
    return max(1, len(x)) if type(x) is str else max(1, abs(x).bit_length())


def halves(x): return x if type(x) is tuple else (x, x)          # of what is no pair, something
YES, NO, SAME = ('first', 'first'), ('second', 'second'), ('same', 'same')
def always(v): return ('always', v)
def then(p, q): return ('then', (p, q))
def both(p, q): return ('both', (p, q))


ONE_STEP = {'same': lambda x: x, 'first': lambda x: halves(x)[0], 'second': lambda x: halves(x)[1], 'equal': lambda x: YES if halves(x)[0] == halves(x)[1] else NO,
            'add': lambda x: number(halves(x)[0]) + number(halves(x)[1]), 'mul': lambda x: number(halves(x)[0]) * number(halves(x)[1])}
def number(x): return x if type(x) is int else 0


def work(p, x, left=None):
    """the answer and the effort, straight from the words at the top of complexity/steps/given.chyp"""
    left = left or [200]              # no program here needs that many parts, but for those that go on for ever
    left[0] -= 1
    if left[0] < 0: raise Endless
    if type(p) is not tuple or type(p[0]) is not str: raise Endless        # no program: no answer
    name, part = p
    if name in ONE_STEP: return [ONE_STEP[name](x), size(x) + 1]
    if name == 'always': return [part, size(x) + 1]
    if name == 'run':
        y, e = work(*halves(x), left)
        return [y, e + size(x) + 1]
    if name not in ('then', 'both') or type(part) is not tuple: raise Endless
    y, e = work(part[0], x, left)
    if name == 'then':
        z, f = work(part[1], y, left)
        return [z, e + size(y) + f + 1]
    z, f = work(part[1], x, left)
    return [(y, z), size(y) + e + size(z) + f + size(x) + 1]


# ------------------------------------------------------------ polynomials: a list of coefficients
def at(k, n): return sum(c * n ** i for i, c in enumerate(k))
def summed(k, m): return [a + b for a, b in itertools.zip_longest(k, m, fillvalue=0)]
def times(k, m):
    out = [0] * (len(k) + len(m) - 1)
    for i, a in enumerate(k):
        for j, b in enumerate(m): out[i + j] += a * b
    return out
def after(k, m): return functools.reduce(lambda out, c: summed(times(out, m), [c]), reversed(k), [0])


HOLDS, FAILS = 'holds', 'fails'
def truth(b): return HOLDS if b else FAILS


# "For every x" is "for every x in WORLD" in what follows, for the box `late`
WORLD = ['a', 'long', 0, 1, 5, 200, ('a', 'b'), (3, 5), (200, 200), ((1, 2), (3, 'c')), SAME, YES, (SAME, 4), (('then', (SAME, SAME)), (7, 7)), (('always', (1, 1)), 'x')]
SQUARE = then(both(SAME, SAME), ('mul', 'mul'))
SELF = then(both(SAME, SAME), ('run', 'run'))         # on itself it has no answer
PROGRAMS = [SAME, YES, NO, ('equal', 'equal'), ('add', 'add'), ('mul', 'mul'), always(3), always(('a', 'b')), ('run', 'run'), SQUARE, then(SQUARE, SQUARE), SELF, both(YES, NO), both(SAME, SQUARE),
            then(both(NO, YES), ('equal', 'equal')), 7, 'no program', then(always(SELF), SELF)]
BOUNDS = [[1], [2, 2], [5, 5], [20, 20], [100, 100], [30, 9, 1]]
IDLE = (SAME, [9, 9])


def time_of(p, x):
    y, e = work(p, x)
    return size(y) + e


def in_time(p, x, n):
    try: return truth(time_of(p, x) <= n)
    except Endless: return FAILS


def late(p, k): return next((x for x in WORLD if in_time(p, x, at(k, size(x))) == FAILS), WORLD[0])
def honest(m): return m if type(m) is tuple and in_time(m[0], late(*m), at(m[1], size(late(*m)))) == HOLDS else IDLE
def quick(m): return honest(m)[0]
def bound(m): return honest(m)[1]


BOX = {'work': work, 'run': lambda p, x: work(p, x)[0], 'size': size, 'add': lambda a, b: a + b, 'mul': lambda a, b: a * b, 'n_1': lambda: 1,
       'cons': lambda a, b: (a, b), 'fst': lambda x: halves(x)[0], 'snd': lambda x: halves(x)[1], 'equal': lambda a, b: YES if a == b else NO,
       'text.then': then, 'text.both': both, 'text.always': always, 'text.same': lambda: SAME, 'text.fst': lambda: YES, 'text.snd': lambda: NO,
       'text.run': lambda: ('run', 'run'), 'text.equal': lambda: ('equal', 'equal'), 'text.add': lambda: ('add', 'add'), 'text.mul': lambda: ('mul', 'mul'),
       'poly.at': at, 'poly.one': lambda: [1], 'poly.sum': summed, 'poly.after': after, 'poly.more': lambda k, n, d: at(k, n + d) - at(k, n), 'within': lambda a, b: truth(a <= b),
       'holds': lambda: HOLDS, 'fails': lambda: FAILS, 'choice': lambda a, x, y: x if a == HOLDS else y, 'alike': lambda a, b: truth(a == b),
       'quick': quick, 'bound': bound, 'spare': lambda m, x: at(bound(m), size(x)) - time_of(quick(m), x), 'late': late, 'pack': lambda p, k: (p, k), 'idle': lambda: 'idle', 'in_time': in_time}


# ------------------------------------------------------------ the count, and what quick means
PACKS = [(p, k) for p in PROGRAMS for k in BOUNDS]
MODULES = ['core.texts.given', 'core.texts.says', 'core.programs.given', 'core.programs.says', 'complexity.steps.given', 'complexity.steps.says', 'complexity.polynomials.given', 'complexity.quick.given']
KINDS = {'p': lambda r: r.choice(PROGRAMS), 'x': lambda r: r.choice(WORLD), 'k': lambda r: r.choice(BOUNDS), 'n': lambda r: r.randrange(40), 'm': lambda r: r.choice(PACKS), 'v': lambda r: r.choice(PROGRAMS + WORLD)}
ASKED = {'work_run': 'px', 'size_cons': 'xx', 'run_text.add': 'x', 'run_text.mul': 'x', 'work_then': 'ppx', 'work_both': 'ppx', 'work_always': 'vx', 'work_same': 'x', 'work_fst': 'x', 'work_snd': 'x', 'work_equal': 'x',
         'work_add': 'x', 'work_mul': 'x', 'work_of_run': 'v', 'timed_run': 'px', 'timed_del': 'px', 'time_then': 'ppx', 'time_mul': 'x', 'at_one': 'n', 'at_sum': 'kkn', 'at_after': 'kkn', 'at_add': 'knn',
         'within_add': 'nn', 'in_time_is': 'pxn', 'quick_ends': 'mx', 'quick_in_time': 'mx', 'quick_pack': 'pk',
         'fst_cons': 'xx', 'snd_cons': 'xx', 'run_text.then': 'ppx', 'run_text.both': 'ppx', 'run_text.always': 'vx', 'run_text.same': 'x', 'run_text.fst': 'x', 'run_text.snd': 'x', 'run_text.run': 'v',
         'run_fst.of': 'px', 'run_snd.of': 'px', 'run_run.of': 'ppx', 'run_text.with': 'xpx'}
PAIRS_ONLY = {'work_add', 'work_mul', 'run_text.add', 'run_text.mul', 'time_mul'}          # the pure boxes add and mul are for numbers


def tried(name, rule, known, box=BOX, times=400):
    r, ended = random.Random(name), 0
    for _ in range(times):
        given = [KINDS[k](r) for k in ASKED[name]]
        if name in PAIRS_ONLY: given = [(r.randrange(300), r.randrange(300))]
        a, b = sides(rule, given, box, known)
        if a != b: return False
        ended += a is not None
    assert ended > times // 20, f'{name}: hardly any run had an answer'
    return True


@pytest.mark.parametrize('module', MODULES)
def test_rules_about_steps(module):
    known = rules('complexity.quick.given', 'complexity.steps.says', 'core.texts.says', 'core.programs.says')
    names = stated(module)
    assert names and set(names) <= set(ASKED)
    assert [n for n in names if not tried(n, known[n], known)] == []


@pytest.mark.parametrize('name, box', [('work_run', {'run': lambda p, x: x}), ('work_then', {'size': lambda x: 1}), ('at_after', {'poly.after': lambda k, m: after(m, k)}),
                                       ('quick_ends', {'quick': lambda m: m[0]}), ('quick_in_time', {'quick': lambda m: m[0]}), ('quick_pack', {'late': lambda p, k: 'a'})])
def test_a_wrong_box_is_seen(name, box):
    known = rules('complexity.quick.given', 'complexity.steps.says')
    assert not tried(name, known[name], known, {**BOX, **box})


def test_in_a_row_on_real_programs():
    """the theorems of complexity/quick, with programs and bounds that are right for every x, also outside WORLD"""
    known = rules('complexity.quick.says')
    sure = [(SAME, [1, 2]), (YES, [1, 2]), (always((5, 'b')), [7, 1]), (both(SAME, SAME), [6, 7]), (then(both(SAME, SAME), both(NO, SAME)), [40, 40])]
    for (p, k), x in itertools.product(sure, WORLD): assert time_of(p, x) <= at(k, size(x))
    box = {**BOX, 'quick': lambda m: m[0], 'bound': lambda m: m[1]}
    for m, n, x in itertools.product(sure, sure, WORLD):
        for name in ('then_ends', 'then_in_time'):
            a, b = sides(known[name], [m, n, x], box, known)
            assert a == b and a is not None, name
    for m, n in itertools.product(sure, sure):
        a, b = sides(known['then_quick'], [m, n], {**box, 'quick': lambda m: m[0] if m in sure or in_time(m[0], late(*m), at(m[1], size(late(*m)))) == HOLDS else SAME}, known)
        assert a == b


def test_repeated_squaring_is_not_cheap():
    """n squarings are n small texts, but the time is that of writing the answer, which doubles each time"""
    p, times = SQUARE, []
    for _ in range(12):
        times.append(time_of(p, 3))
        p = then(p, SQUARE)
    assert times[-1] > 2 ** 12 and all(b > 1.6 * a for a, b in zip(times[4:], times[5:]))


# ------------------------------------------------------------ SAT
NIL = 'nil'
def listed(xs): return functools.reduce(lambda rest, x: (x, rest), reversed(list(xs)), NIL)
def things(x):
    while type(x) is tuple:
        yield x[0]
        x = x[1]


def true_in(lit, a): return (lit[1] in a) == (lit[0] == YES)
def solve(clauses):
    """an assignment for a list of clauses of (variable, sign), or None. DPLL"""
    at_, where, todo = {}, {}, []
    for i, c in enumerate(clauses):
        for v, s in c: where.setdefault((v, s), []).append(i)

    def put(v, s, trail):
        queue = [(v, s)]
        while queue:
            v, s = queue.pop()
            if v in at_:
                if at_[v] != s: return False
                continue
            at_[v] = s
            trail.append(v)
            for i in where.get((v, not s), ()):
                free = [(u, t) for u, t in clauses[i] if at_.get(u) in (None, t)]
                if not free: return False
                if len(free) == 1 and at_.get(free[0][0]) is None: queue.append(free[0])
        return True

    def go():
        c = next((c for c in clauses if not any(at_.get(v) == s for v, s in c)), None)
        if c is None: return True
        v = next((v for v, s in c if v not in at_), None)
        if v is None: return False
        for s in (True, False):
            trail = []
            if put(v, s, trail) and go(): return True
            for u in trail: del at_[u]
        return False
    for c in clauses:
        if not c or len(c) == 1 and not put(*c[0], todo): return None
    return {v for v, s in at_.items() if s} if go() else None


def model(f):
    found = solve([[(v, s == YES) for s, v in map(halves, things(c))] for c in things(f)])
    return listed(sorted(found or (), key=str))


def all_true(f, a):
    a = set(things(a))
    return truth(all(any(true_in(halves(lit), a) for lit in things(c)) for c in things(f)))


SAT = {**BOX, 'nil': lambda: NIL, 'model': model, 'all.true': all_true, 'some.true': lambda c, a: all_true((c, NIL), a), 'member': lambda v, a: truth(v in list(things(a)))}


def formulas(r, n):
    lit = lambda: (r.choice([YES, NO]), r.randrange(4))
    return [listed(listed(lit() for _ in range(r.randrange(1, 3))) for _ in range(r.randrange(8))) for _ in range(n)]


def by_hand(f):
    seen = sorted({halves(lit)[1] for c in things(f) for lit in things(c)})
    return any(all_true(f, listed(s)) == HOLDS and size(listed(s)) <= 2 * size(f) + 2 for n in range(len(seen) + 1) for s in itertools.combinations(seen, n))


def test_sat():
    known, r = rules('complexity.problems.given'), random.Random(1)
    fs = formulas(r, 300)
    lists = [listed(r.sample(range(4), r.randrange(4))) for _ in range(300)]
    for name, wires in {'member_nil': [[1]], 'member_cons': [(r.randrange(4), r.randrange(4), a) for a in lists], 'some_nil': [[a] for a in lists], 'all_nil': [[a] for a in lists],
                        'some_cons': [(l, c, a) for f, a in zip(fs, lists) for c in things(f) for l in things(c)], 'all_cons': [(f[0], f[1], a) for f, a in zip(fs, lists) if f != NIL],
                        'model_found': list(zip(fs, lists))}.items():
        for w in wires:
            a, b = sides(known[name], list(w), SAT, known)
            assert a == b, name
    answers = [value(known['sat_def'].rhs, [f], SAT, known) == [HOLDS] for f in fs]
    assert answers == [by_hand(f) for f in fs]                  # sat_in_np: a certificate of small size is enough
    assert 50 < sum(answers) < 290


# ------------------------------------------------------------ np, with programs of byssus as verifiers
def test_np():
    known = rules('complexity.problems.given')
    small = [w for w in WORLD if size(w) <= 9]
    square_root = both(then(NO, SQUARE), YES)
    verifiers = [(then(square_root, ('equal', 'equal')), [400, 60]), (('equal', 'equal'), [30, 30]), (always(NO), [30, 9])]           # x = w w; x = w; never

    def accepted(m, k, x, w): return size(w) <= at(k, size(x)) and work(m[0], (x, w))[0] == YES
    box = {**BOX, 'quick': lambda m: m[0], 'witness': lambda m, k, x: next((w for w in small if accepted(m, k, x, w)), 'a')}
    answers = set()
    for m, k, x in itertools.product(verifiers, [[1], [0, 1], [3]], [*small, 25]):
        want = any(accepted(m, k, x, w) for w in small)
        assert value(known['np_def'].rhs, [m, k, x], box, known) == [truth(want)]
        answers.add((m[0], want))
        for w in small:
            a, b = sides(known['witness_found'], [m, k, x, w], box, known)
            assert a == b
    assert len(answers) == 5


# ------------------------------------------------------------ Cook and Levin: a verifier is a Turing machine with one tape, and its runs are a formula
SIGNS, BLANK = '01#_', '_'


def machine(r):
    """a random machine with 3 states. State 3 accepts, and stays there"""
    return {(q, s): (r.choice([0, 1, 2, 2, 3]), r.choice(SIGNS), r.choice([-1, 1, 1])) for q in range(3) for s in SIGNS}


def step(m, q, i, tape):
    if q == 3: return q, i, tape
    p, s, d = m[q, tape[i]]
    return p, min(max(i + d, 0), len(tape) - 1), tape[:i] + s + tape[i + 1:]


def accepts(m, x, w, room, steps):
    q, i, tape = 0, 0, f'{x}#{w}'.ljust(len(x) + 1 + room + 2, BLANK)
    for _ in range(steps): q, i, tape = step(m, q, i, tape)
    return q == 3


def tableau(m, x, room, steps, ends=True):
    """clauses that can be made true exactly if a certificate of at most `room` signs 0 and 1 makes m accept x#w in `steps` steps: what is on each place at each moment, where the head is, and the state"""
    wide = len(x) + 1 + room + 2
    out, cell, head, state = [], (lambda t, i, s: f'c{t}.{i}.{s}'), (lambda t, i: f'h{t}.{i}'), (lambda t, q: f'q{t}.{q}')

    def one_of(vs):
        out.append([(v, True) for v in vs])
        out.extend([(a, False), (b, False)] for a, b in itertools.combinations(vs, 2))
    for t in range(steps + 1):
        for i in range(wide): one_of([cell(t, i, s) for s in SIGNS])
        one_of([head(t, i) for i in range(wide)])
        one_of([state(t, q) for q in range(4)])
    for i, s in enumerate(x + '#'): out.append([(cell(0, i, s), True)])
    free = range(len(x) + 1, len(x) + 1 + room)
    for i in free:
        out.append([(cell(0, i, '#'), False)])
        if i > free[0]: out.append([(cell(0, i - 1, BLANK), False), (cell(0, i, BLANK), True)])
    out += [[(cell(0, i, BLANK), True)] for i in range(wide - 2, wide)] + [[(head(0, 0), True)], [(state(0, 0), True)]]
    for t, i, s in itertools.product(range(steps), range(wide), SIGNS):
        out.append([(head(t, i), True), (cell(t, i, s), False), (cell(t + 1, i, s), True)])
        for q in range(4):
            p, d, new = (3, 0, s) if q == 3 else (lambda a: (a[0], a[2], a[1]))(m[q, s])
            here = [(state(t, q), False), (head(t, i), False), (cell(t, i, s), False)]
            out += [[*here, (state(t + 1, p), True)], [*here, (head(t + 1, min(max(i + d, 0), wide - 1)), True)], [*here, (cell(t + 1, i, new), True)]]
    if ends: out.append([(state(steps, 3), True)])
    return out


def as_formula(clauses): return listed(listed((YES if s else NO, v) for v, s in c) for c in clauses)


def cook_levin(ends=True):
    known, r, answers = rules('granted.cook_levin'), random.Random(7), []
    for _ in range(40):
        m, room, steps = machine(r), r.randrange(3), r.randrange(3, 7)
        words = [''.join(w) for n in range(room + 1) for w in itertools.product('01', repeat=n)]
        # quick(to.sat(M, K)) writes the formula. np is computed from the machine, by trying every certificate
        box = {**SAT, 'np': lambda m, k, x: truth(any(accepts(m, x, w, k, steps) for w in words)), 'to.sat': lambda m, k: (m, k), 'quick': lambda n: n,
               'run': lambda n, x: as_formula(tableau(n[0], x, n[1], steps, ends))}
        for x in ('', '0', '10'):
            a, b = sides(known['sat_hard'], [m, room, x], box, known)
            if a != b: return None
            answers.append(a[0])
    return answers


def test_cook_levin():
    answers = cook_levin()
    assert answers and 20 < answers.count(HOLDS) < 100


def test_a_wrong_reduction_is_seen(): assert cook_levin(ends=False) is None


def test_the_formula_stays_small():
    """twice the steps and the room give at most 8 times the literals, so the size is that of a polynomial"""
    m = machine(random.Random(3))
    sizes = [sum(map(len, tableau(m, '01' * n, 2 * n, 4 * n))) for n in (2, 4, 8, 16)]
    assert all(b < 8 * a for a, b in zip(sizes, sizes[1:]))


def test_what_sat_turns_into_is_as_hard():
    """complexity/hard with a real case: `other` is SAT for formulas with every sign turned around, and `turn` turns them"""
    known = rules('complexity.hard.given')
    around = lambda f: listed(listed((NO if s == YES else YES, v) for s, v in things(c)) for c in things(f))
    box = {**SAT, 'turn': lambda: 'turn', 'quick': lambda n: n, 'run': lambda n, f: around(f), 'other': lambda f: all_true(around(f), model(around(f)))}
    for f in formulas(random.Random(5), 100):
        a, b = sides(known['sat_turns'], [f], box, known)
        assert a == b
