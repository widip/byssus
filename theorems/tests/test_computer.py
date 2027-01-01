"""The theories in computer/. Programs of byssus and lists of clauses are two cases of the laws of computer/laws: for each law, the case has a rule or theorem that says it. And what
computer/clauses assumes about clauses is tried on real ones, with the evaluator written as clauses (CLAUSES) and run on its own text. Needs Chyp in PYTHONPATH."""
import itertools
import os
import random
import re
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
parser = pytest.importorskip('chyp.parser')
from chyp.matcher import find_iso      # noqa: E402

sys.setrecursionlimit(20_000)


def load(text):
    state = parser.parse(text, os.path.join(HERE, 'x.chyp'))
    assert not [e for e in state.errors if not e[2].endswith('already defined.')], state.errors      # by importing it twice
    return state.rules


# ------------------------------------------------------------ two cases of one set of laws
LAWS = ['copy_assoc', 'copy_comm', 'copy_del_l', 'unpair_cons', 'copy_cons', 'del_cons', 'run_pev', 'copy_pev', 'del_pev']
CASES = {
    'programs': (['computability.truths.given', 'computability.truths.says'], {'unpair': '(copy ; fst * snd)'}, {}),
    'clauses': (['computer.clauses.given', 'computer.clauses.says'], {'copy': 'split', 'del': 'stop', 'cons': 'pair', 'unpair': 'apart'},
                {'copy_assoc': 'split_assoc', 'copy_comm': 'split_turn', 'copy_del_l': 'split_stop', 'unpair_cons': 'apart_pair', 'copy_cons': 'pair_one', 'del_cons': 'pair_some',
                 'copy_pev': 'pev_one', 'del_pev': 'pev_some'}),
}


def axioms():
    with open(os.path.join(HERE, 'computer', 'laws', 'given.chyp')) as f:
        text = f.read().split('# ---')[1]
    return {line.split()[1]: line.split(' : ', 1)[1] for line in text.splitlines() if line.startswith('rule')}


def holds_in(case, laws):
    modules, boxes, names = CASES[case]
    asked = [f'rule asked.{n} : ' + ' '.join(boxes.get(w, w) for w in law.split()) for n, law in laws.items()]
    rules = load('\n'.join([f'import {m}' for m in modules] + asked) + '\n')
    return [n for n in laws if n not in rules and names.get(n) not in rules
            or not (find_iso(rules[f'asked.{n}'].lhs, rules[names.get(n, n)].lhs) and find_iso(rules[f'asked.{n}'].rhs, rules[names.get(n, n)].rhs))]


@pytest.mark.parametrize('case', CASES)
def test_it_is_a_case_of_the_laws(case):
    laws = axioms()
    assert list(laws) == LAWS
    assert holds_in(case, laws) == []


def test_a_wrong_law_is_noticed():
    assert holds_in('clauses', {'run_pev': 'pev * id ; run = id * cons ; sw ; run'.replace('id * cons ; sw', 'sw * id ; id * cons')}) == ['run_pev']


# ------------------------------------------------------------ a small Prolog: things are pairs and text, and a variable is a V
class V:
    pass


def walk(t, at):
    while isinstance(t, V) and t in at:
        t = at[t]
    return t


def unify(a, b, at, trail):
    todo = [(a, b)]
    while todo:
        a, b = todo.pop()
        a, b = walk(a, at), walk(b, at)
        if a is b:
            continue
        if isinstance(a, V) or isinstance(b, V):
            a, b = (a, b) if isinstance(a, V) else (b, a)
            at[a] = b
            trail.append(a)
        elif isinstance(a, tuple) and isinstance(b, tuple):
            todo += zip(a, b)
        elif a != b:
            return False
    return True


def full(t, at, rest=None):
    """the thing with its variables filled in; `rest` picks a thing for one that can be anything, the same wherever it stands"""
    t = walk(t, at)
    if isinstance(t, V) and rest:
        at[t] = rest()
        t = at[t]
    return tuple(full(x, at, rest) for x in t) if isinstance(t, tuple) else t


def lst(*xs, end='nil'):
    for x in reversed(xs):
        end = (x, end)
    return end


class Big(Exception):
    pass


def solve(goals, steps=200_000):
    """all ways to make the goals true. A goal is (name, thing ...), or a name of CLAUSES with its arguments"""
    at, trail, left = {}, [], [steps]

    def go():
        # depth first, with the choices that are left on a list of our own
        stack = [(None, lst(*goals, end=None), 0)]
        while stack:
            alt, goals_, mark = stack.pop()
            while len(trail) > mark:
                del at[trail.pop()]
            if alt is not None:
                head, body = alt()
                if not unify(goals_[0], head, at, trail):
                    continue
                goals_ = lst(*body, end=goals_[1])
            while goals_ is not None and goals_[0][0] == '=':
                if not unify(goals_[0][1], goals_[0][2], at, trail):
                    break
                goals_ = goals_[1]
            else:
                if goals_ is None:
                    yield at
                    continue
                left[0] -= 1
                if left[0] < 0:
                    raise Big
                here = len(trail)
                stack += [(c, goals_, here) for c in reversed(CLAUSES[goals_[0][0]])]
    return go()


def clause(make):
    """a clause with new variables each time, from a function whose arguments are its variables"""
    n = make.__code__.co_argcount
    return lambda: make(*(V() for _ in range(n)))


# the evaluator: ten clauses, and the one for run. The names of the variables are those of computer/clauses/given.chyp
EVALUATOR = {
    'run': [lambda P, X, Y: (('run', P, X, Y), [('prove', P, ('go', (X, Y)))])],
    'prove': [lambda P, G, C, S, B: (('prove', P, G), [('in', C, P), ('inst', S, C, (G, B)), ('all', P, B)])],
    'all': [lambda P: (('all', P, 'nil'), []),
            lambda P, G, B: (('all', P, (G, B)), [('prove', P, G), ('all', P, B)])],
    'in': [lambda C, P: (('in', C, (C, P)), []),
           lambda C, D, P: (('in', C, (D, P)), [('in', C, P)])],
    'inst': [lambda S, N, T: (('inst', S, ('variable', N), T), [('at', S, N, T)]),
             lambda S, C: (('inst', S, ('thing', C), C), []),
             lambda S, A, B, X, Y: (('inst', S, ('pair', (A, B)), (X, Y)), [('inst', S, A, X), ('inst', S, B, Y)])],
    'at': [lambda T, S: (('at', (T, S), 'zero', T), []),
           lambda T, S, U, N: (('at', (U, S), ('next', N), T), [('at', S, N, T)])],
}
CLAUSES = {n: [clause(c) for c in cs] for n, cs in EVALUATOR.items()}


def number(n):
    return ('next', number(n - 1)) if n else 'zero'


def written(t, seen):
    """a thing with variables as text"""
    if isinstance(t, V):
        return 'variable', number(seen.setdefault(t, len(seen)))
    return ('pair', (written(t[0], seen), written(t[1], seen))) if isinstance(t, tuple) else ('thing', t)


def goal(g):
    """name, x, y, ... , z as the goal (name . ((x . y) . z)) of the text: the last argument is the answer"""
    name, *xs, last = g
    first = xs[0]
    for x in xs[1:]:
        first = first, x
    return name, (first, last)


def text(make):
    head, body = clause(make)()
    return written((goal(head), lst(*map(goal, body))), {})


APPEND = [lambda Y: (('append', 'nil', Y, Y), []), lambda H, T, Y, Z: (('append', (H, T), Y, (H, Z)), [('append', T, Y, Z)])]
# the evaluator with the first input filled in, as computer/own_text writes it: this one clause and those above but run
LATER = [lambda P, Y, A, B: (('later', (P, Y), A, B), [('prove', P, ('go', ((Y, A), B)))])]
EITHER = [lambda X, Y: (('either', X, Y, X), []), lambda X, Y: (('either', X, Y, Y), [])]
SWAP = [lambda X, Y: (('swap', 'nil', (X, Y), (Y, X)), [])]
CLAUSES |= {n: [clause(c) for c in cs] for n, cs in dict(append=APPEND, later=LATER, either=EITHER, swap=SWAP).items()}
CLAUSES['true'] = [clause(c) for c in (
    lambda P, G: (('true', ('prove', (P, G))), [('prove', P, G)]), lambda P, B: (('true', ('all', (P, B))), [('all', P, B)]), lambda C, P: (('true', ('in', (C, P))), [('in', C, P)]),
    lambda S, A, T: (('true', ('inst', ((S, A), T))), [('inst', S, A, T)]), lambda S, N, T: (('true', ('at', ((S, N), T))), [('at', S, N, T)]),
    lambda X, A, B: (('true', ('later', ((X, A), B))), [('later', X, A, B)]))]
# i: the clauses and the name of a relation
TABLE = {
    'i.append': (lst(*map(text, APPEND)), 'append'),
    'i.either': (lst(*map(text, EITHER)), 'either'),
    'i.swap': (lst(*map(text, SWAP)), 'swap'),
    'i.nothing': ('nil', 'nothing'),
    'i.later': (lst(*map(text, LATER + sum((c for n, c in EVALUATOR.items() if n != 'run'), []))), 'later'),
}
# holds(c, G): the goal G is in the set with the name c. Here two sets have names
CLAUSES['holds'] = [clause(c) for c in (lambda G: (('holds', 'c.true', G), [('true', G)]), lambda G: (('holds', 'c.own', G), [('prove', TABLE['i.later'][0], G)]))]
CLAUSES['every'] = [clause(c) for c in (lambda C: (('every', C, 'nil'), []), lambda C, G, B: (('every', C, (G, B)), [('holds', C, G), ('every', C, B)]))]
CLAUSES['used'] = [clause(c) for c in (lambda S, C: (('used', 'nil', S, C, 'nil'), []),
                                       lambda D, P, S, R, C, G, B, H: (('used', (D, P), (S, R), C, (G, H)), [('inst', S, D, (G, B)), ('every', C, B), ('used', P, R, C, H)]))]
CLAUSES['clauses'] = [clause(lambda i=i, t=t: (('clauses', i, t[0]), [])) for i, t in TABLE.items()]
CLAUSES['name'] = [clause(lambda i=i, t=t: (('name', i, t[1]), [])) for i, t in TABLE.items()]
for n in ('clauses', 'name'):       # these take no variables
    CLAUSES[n] = [(lambda i=i, x=t[n == 'name'], n=n: ((n, i, x), [])) for i, t in TABLE.items()]

# ------------------------------------------------------------ a diagram as goals
RULES = load('import computer.clauses.given\nimport computer.calls.says\nimport computer.evaluator.says\nimport computer.clauses.says\n')
CONSTANT = {'nil': 'nil', 'go': 'go', 'is.variable': 'variable', 'is.thing': 'thing', 'is.pair': 'pair', 'zero': 'zero', 'next': 'next'} | {f'n.{n}': n for n in ('later', 'prove', 'all', 'in', 'inst', 'at')} | {'c.true': 'c.true', 'c.own': 'c.own'}
SAME = {'split', 'join', 'stop', 'any'}


def goals_of(g, given):
    """what a diagram asks, and its ends. `given` says what g, h and the like are"""
    at = {v: V() for v in g.vertices()}
    out = []
    for e in g.edges():
        d = g.edge_data(e)
        s, t, box = [at[v] for v in d.s], [at[v] for v in d.t], d.value
        if box in SAME:
            out += [('=', a, b) for a, b in itertools.pairwise(s + t)]
        elif box in given:
            goal_ = given[box]
            out.append(('=', t[0], goal_) if not callable(goal_) else goal_(*s, *t))
        elif box in CONSTANT:
            out.append(('=', t[0], CONSTANT[box]))
        elif box == 'pair':
            out.append(('=', t[0], tuple(s)))
        elif box == 'apart':
            out.append(('=', s[0], tuple(t)))
        elif f'{box}_def' in RULES and box not in given:
            inner, ends = goals_of(RULES[f'{box}_def'].rhs, given)
            out += inner + [('=', a, b) for a, b in zip(s + t, ends)]
        else:
            out.append((box, *s, *t))
    first = {'=': 0, 'clauses': 1, 'name': 1}
    return sorted(out, key=lambda g: first.get(g[0], 2)), [at[v] for v in g.inputs() + g.outputs()]


def thing(rng, deep=2):
    if deep and rng.random() < .5:
        return thing(rng, deep - 1), thing(rng, deep - 1)
    return rng.choice(['nil', 'zero', 'a', 'b', 'go'])


def some_text(rng, deep=3):
    r = rng.random()
    return ('variable', number(rng.randrange(3))) if r < .4 else ('thing', thing(rng, 1)) if r < .6 or not deep else ('pair', (some_text(rng, deep - 1), some_text(rng, deep - 1)))


PROGRAMS = {'g': ('append', 'i.append'), 'either': ('either', 'i.either')}
# what a wire on the left can be, so that a rule has something to say. The rest is any thing
STARTS = {
    'at_zero': lambda r: [lst(thing(r), thing(r), end=thing(r))], 'at_next': lambda r: [lst(*(thing(r) for _ in range(3))), number(r.randrange(3))],
    'inst_variable': lambda r: [lst(thing(r), thing(r)), number(r.randrange(3))], 'inst_constant': lambda r: [thing(r), thing(r)],
    'inst_pair': lambda r: [lst(*(thing(r) for _ in range(3))), some_text(r), some_text(r)],
    'all_none': lambda r: [thing(r)],
    'all_more': lambda r: [TABLE['i.append'][0], ('append', (('nil', 'a'), r.choice('ab'))), r.choice(['nil', lst(('append', (('nil', 'b'), r.choice('ab'))))])],
    'go_first': lambda r: list(in_front(r)), 'name_later': lambda r: list(in_front(r)), 'call_run': lambda r: list(open_(r)),
    'clauses_one': lambda r: [r.choice([*TABLE, 'a'])], 'clauses_some': lambda r: [r.choice([*TABLE])], 'name_one': lambda r: [r.choice([*TABLE, 'a'])],
    'name_some': lambda r: [r.choice([*TABLE])],
    'g_means': lambda r: list(open_(r))[1:], 'h_means': lambda r: ['nil', *list(open_(r, 'i.swap'))[2:]], 'universal': lambda r: list(open_(r))[1:3],
    'program': lambda r: [(thing(r), thing(r))], 'later_means': lambda r: list(two(r)), 'run_pev': lambda r: list(two(r, one=True)),
    'in_first': lambda r: [thing(r), thing(r)], 'in_more': lambda r: (lambda a, b: [a, thing(r), r.choice([lst(a, b), lst(b, a), lst(b)])])(thing(r), thing(r)),
    'prove_clause': lambda r: [lst(*(words(r) for _ in range(4))), text(r.choice(APPEND + EITHER)), TABLE['i.append'][0]], 'finds': lambda r: list(follows(r)),
    'holds_twice': lambda r: [r.choice(['c.true', 'c.own']), r.choice(small(r))], 'every_none': lambda r: [r.choice(['c.true', 'c.own'])], 'used_none': lambda r: [thing(r), 'c.true'],
    'used_more': lambda r: list(uses(r)), 'c.own_holds': lambda r: [r.choice(small(r))], 'right': lambda r: [r.choice(small(r))], 'every_more': lambda r: ['c.true', small(r)[0], lst(small(r)[1])],
    'true_prove': lambda r: list(follows(r)), 'true_all': lambda r: [TABLE['i.append'][0], lst(follows(r)[1])], 'true_in': lambda r: list(small(r)[0][1]),
    'true_inst': lambda r: [lst(*(thing(r) for _ in range(3))), some_text(r)], 'true_at': lambda r: [lst(*(thing(r) for _ in range(3))), number(r.randrange(3))], 'true_later': lambda r: list(two(r)),
    'later_clauses': lambda r: [], 'call_some': lambda r: [r.choice([*TABLE]), thing(r)], 'clause_some': lambda r: [r.choice([*TABLE]), thing(r)],
}


def follows(r):
    """the clauses of append, and a goal that mostly follows from them"""
    _, x, a, b = open_(r, 'i.append')
    return TABLE['i.append'][0], ('append', ((x, a), b))


def small(r):
    """goals for the evaluator that need few steps"""
    a, b, t = thing(r), thing(r), thing(r)
    return [('in', (a, r.choice([lst(a, b), lst(b, a), lst(b)]))), ('at', ((lst(a, b), number(r.randrange(2))), r.choice([a, b]))), ('inst', ((lst(a), ('thing', t)), r.choice([t, a]))),
            ('all', (t, 'nil')), ('all', (t, a)), ('unknown', a)]


def uses(r):
    """the second clause of `in`, things for its variables, and a set"""
    a, b = thing(r), thing(r)
    return text(EVALUATOR['in'][1]), 'nil', lst(lst(a, r.choice('ab'), lst(a, b)), end='nil'), 'c.true'


def words(r):
    return lst(*(r.choice('ab') for _ in range(r.randrange(3))))


def open_(r, i=None):
    """i, x, a, b"""
    i = i or r.choice(['i.append', 'i.either', 'i.nothing'])
    x, a = words(r), words(r)
    if i == 'i.swap':
        return i, 'nil', (x, a), (a, x)
    b = {'i.append': joined(x, a), 'i.either': r.choice([x, a]), 'i.nothing': x}[i]
    return i, x, a, b if r.random() < .7 else words(r)


def joined(x, a):
    return a if x == 'nil' else (x[0], joined(x[1], a))


def in_front(r):
    """a clause for go, in front of the clauses of i: the arguments of its head and its goals, as texts. Then i, and the arguments of a goal"""
    i, x, a, b = open_(r)
    name = TABLE[i][1]
    front = r.choice([lambda X, A, B: (('go', (X, A), B), [(name, X, A, B)]), lambda X, A, B: (('go', (X, A), B), [(name, X, A, B), (name, X, A, B)]), lambda X, A, B: (('go', (X, A), B), [])])
    head, goals = text(front)[1]
    return head[1][1], goals, i, ((x, a), b)


def two(r, one=False):
    """a program that has the first input, and the second"""
    name = r.choice(['i.append', 'i.either'])
    x, a = words(r), words(r)
    whole = (lambda X, A, B: (('go', (X, A), B), [('append' if name == 'i.append' else 'either', X, A, B)]))
    p = text(whole), TABLE[name][0]
    return (p, x, a) if one else ((p, x), a)


def check(name, rng, tries, rules=RULES):
    """each way to make one side true makes the other side true. The number of ways that were tried"""
    count = 0
    rule = rules[name]
    given = dict(g=lambda x, a, b: ('append', x, a, b), h=lambda a, b: ('swap', 'nil', a, b), c='nil', **{'g.i': 'i.append', 'h.i': 'i.swap', 'later.i': 'i.later'})
    if name == 'later_means':
        given['later'] = lambda x, a, b: ('later', x, a, b)
    for _ in range(tries):
        known = STARTS.get(name, lambda r: [])(rng)
        for one, other in ((rule.lhs, rule.rhs), (rule.rhs, rule.lhs)):
            goals, ends = goals_of(one, given)
            known_ = [('=', a, b) for a, b in zip(ends, known)]
            for at in itertools.islice(solve(known_ + goals), 12):
                at = dict(at)
                here = [full(e, at, lambda: thing(rng)) for e in ends]
                goals2, ends2 = goals_of(other, given)
                assert next(solve([('=', a, b) for a, b in zip(ends2, here)] + goals2), None) is not None, (name, here)
                count += 1
    return count


# the place where a set doesn't obey a clause can't be found by a program: see test_the_place_in_the_least_model
COUNTED = {'prove.n', 'all.n', 'own.n', 'n_1', 'add', 'mul', 'max', 'reads', 'reading', 'len', 'most', 'pay', 'c.fast'}        # tests/test_time.py has the rules on these
UNKNOWN = {g.edge_data(e).value for r in RULES.values() for g in (r.lhs, r.rhs) for e in g.edges() if re.match('place|keeps|usable|obeyed', str(g.edge_data(e).value))}
ASSUMED = [n for n in RULES if not n.endswith('_def') and n not in ('r', 's', 'f')
           and not {RULES[n].lhs.edge_data(e).value for e in RULES[n].lhs.edges()} & {'r', 's', 'f', 'r.back', 's.back', 'f.back'}
           and not {g.edge_data(e).value for g in (RULES[n].lhs, RULES[n].rhs) for e in g.edges()} & (UNKNOWN | COUNTED)]


@pytest.mark.parametrize('name', ASSUMED)
def test_the_rules_on_real_clauses(name):
    slow = name in ('later_means', 'run_pev', 'finds', 'right', 'c.own_holds', 'holds_twice')
    assert check(name, random.Random(name), 6 if slow else 40)


def test_the_starts_reach_both_answers():
    """rules without outputs hold in silence if nothing is ever true, so something has to be, often"""
    rng = random.Random(1)
    for name in ('go_first', 'name_later', 'call_run', 'g_means', 'all_more'):
        assert check(name, rng, 60) > 20, name
    for name in ('finds', 'right', 'used_more', 'every_more', 'prove_clause'):
        assert check(name, rng, 20 if name == 'prove_clause' else 16) > 3, name


def test_the_text_in_chyp_is_the_one_that_is_run_here():
    X = V()
    goals, ends = goals_of(RULES['own.text_def'].rhs, {})
    assert [full(X, at) for at in solve([('=', ends[0], X)] + goals)] == [TABLE['i.later'][0]]


def test_the_place_in_the_least_model():
    """`there` and `least` of granted/least_model, for every set of goals and many lists of clauses without variables. Things for the variables of a clause are one bit here: a clause may be written in
    two ways. The place is chosen as the file says. With any place where the goals are in the set, `least` is false"""
    rng, atoms, wrong = random.Random(3), range(4), 0
    for _ in range(300):
        ways = [[(rng.choice(atoms), frozenset(rng.sample(atoms, rng.randrange(3)))) for _ in range(2)] for _ in range(rng.randrange(1, 5))]
        derived = set()
        while more := {h for c in ways for h, b in c if b <= derived} - derived:
            derived |= more
        for n in range(16):
            c = {a for a in atoms if n >> a & 1}

            def used(w):
                return all(way[x][1] <= c for way, x in zip(ways, w))

            def obeyed(w):
                return used(w) and all(way[x][0] in c for way, x in zip(ways, w))

            ready = [[x for x in (0, 1) if way[x][1] <= c] for way in ways]
            place = [next((x for x in r if way[x][0] not in c), r[0] if r else 0) for way, r in zip(ways, ready)]
            assert used(place) == any(used(w) for w in itertools.product((0, 1), repeat=len(ways)))      # there
            assert derived <= c or not obeyed(place)                                                     # least
            wrong += obeyed([r[0] if r else 0 for r in ready]) and not derived <= c
    assert wrong


@pytest.mark.parametrize('name', ['in_first', 'in_more', 'prove_clause'])
def test_no_law_about_the_clauses_of_a_list_follows_from_the_others(name, monkeypatch):
    """`in` stands in three laws, and in the one that gives its name a meaning. With another relation for `in`, and the same `prove`, one of the three is false and the other two are true"""
    first, more = EVALUATOR['in']
    other = {'in_first': more, 'in_more': first, 'prove_clause': lambda C, P: (('in', C, P), [])}
    monkeypatch.setitem(CLAUSES, 'known', [clause(lambda C, P: (('known', C, (C, P)), [])), clause(lambda C, D, P: (('known', C, (D, P)), [('known', C, P)]))])
    monkeypatch.setitem(CLAUSES, 'prove', [clause(lambda P, G, C, S, B: (('prove', P, G), [('known', C, P), ('inst', S, C, (G, B)), ('all', P, B)]))])
    monkeypatch.setitem(CLAUSES, 'in', [clause(other[name])])
    for law in other:
        if law == name:
            with pytest.raises(AssertionError):
                check(law, random.Random(law), 40)
        else:
            check(law, random.Random(law), 40)


@pytest.mark.parametrize('name,wrong', [
    ('go_first', 'fronted * (go * id ; pair) ; prove = id * id * clauses * id ; id * id * stop * id ; stop * stop * stop'),
    ('name_later', 'id * id * split * id ; fronted * (name * id ; pair) ; prove = stop * stop * stop * stop'),
    ('inst_constant', 'id * is.thing * id ; id * pair ; inst = id * stop'),
    ('at_next', 'id * next * id ; id * pair ; at = at'),
    ('run_pev', 'pev * id ; run = sw * id ; id * pair ; run'),
    ('in_more', 'id * stop * id ; in = stop * stop * stop'),
    ('finds', 'prove = stop * stop'),
    ('used_more', 'pair * id * id ; used = stop * stop * stop * stop ; nil'),
    ('any_apart', 'any ; apart = any ; split'),
])
def test_a_wrong_rule_is_noticed(name, wrong):
    rules = {**RULES, name: load(f'import computer.clauses.given\nimport computer.calls.says\nimport computer.evaluator.says\nimport computer.clauses.says\nrule wrong : {wrong}\n')['wrong']}
    with pytest.raises(AssertionError):
        check(name, random.Random(name), 40, rules)


# ------------------------------------------------------------ what does not hold for clauses
def test_a_run_can_give_two_answers_and_two_runs_can_differ():
    """run ; split = split * split ; id * sw * id ; run * run, which programs of byssus obey, is false: the program answers what comes in, or a"""
    p = lst(text(lambda X: (('go', X, X), [])), text(lambda X: (('go', X, 'a'), [])))
    X, Y = V(), V()
    once = {full((X, X), at) for at in solve([('run', p, 'b', X)])}
    twice = {full((X, Y), at) for at in solve([('run', p, 'b', X), ('run', p, 'b', Y)])}
    assert once == {('a', 'a'), ('b', 'b')}
    assert twice == set(itertools.product('ab', repeat=2))


def test_a_program_runs_backwards():
    p = lst(text(lambda X, Y, Z: (('go', (X, Y), Z), [('append', X, Y, Z)])), *map(text, APPEND))
    X, Y = V(), V()
    abc = lst('a', 'b', 'c')
    assert [full((X, Y), at) for at in solve([('run', p, (X, Y), abc)])] == [(lst(*'abc'[:n]), lst(*'abc'[n:])) for n in range(4)]


# ------------------------------------------------------------ fixed points of clauses, made as in computer/laws
def called(clauses, name, x):
    """the box call: go(A, B) :- name((x . A), B), in front of the clauses. Here x goes in as it is"""
    a, b = ('variable', number(0)), ('variable', number(1))
    t = lambda *xs: xs[0] if len(xs) == 1 else ('pair', (xs[0], t(*xs[1:])))      # noqa: E731
    return t(t(('thing', 'go'), a, b), t(t(('thing', name), t(('thing', x), a), b), ('thing', 'nil'))), clauses


def pev(p, x):
    return called(TABLE['i.later'][0], 'later', (p, x))


def test_call_is_the_diagram():
    for i in TABLE:
        X = V()
        goals, ends = goals_of(RULES['call_def'].rhs, {})
        [made] = [full(X, at) for at in solve([('=', ends[0], i), ('=', ends[1], ('a', 'b')), ('=', ends[2], X)] + goals)]
        assert made == called(*TABLE[i], ('a', 'b'))


def itself(P):
    """[P] P, the program P with itself filled in. The clause that pev makes, with P where the thing is"""
    q, at = V(), {}
    made = pev(q, q)
    assert unify(q, P, at, [])
    return full(made, at)


def fixed(g):
    """fixed(y) = g(fixed, y): run on (x . y), the program does g([x] x, y), and it gets itself for x"""
    step = clause(lambda X, Y, B: (('go', (X, Y), B), [('g', itself(X), Y, B)]))()
    p = lst(written((goal(step[0]), lst(*map(goal, step[1]))), {}), *map(text, g))
    return pev(p, p)


def test_programs_that_know_their_own_text():
    """the Fundamental Theorem, for one answer and for two: first the program that gives its own text, then one that gives its text or what came in"""
    X = V()
    own = fixed([lambda P, Y: (('g', P, Y, P), [])])
    assert [full(X, at) for at in solve([('run', own, 'a', X)])] == [own]
    two_ = fixed([lambda P, Y: (('g', P, Y, P), []), lambda P, Y: (('g', P, Y, Y), [])])
    assert [full(X, at) for at in solve([('run', two_, 'a', X)])] == [two_, 'a']


# ------------------------------------------------------------ halting and Rice, for clauses
HALTING = {
    'opposite': [lambda: (('opposite', 'yes', 'no'), []), lambda: (('opposite', 'no', 'yes'), [])],
    'truth': [lambda: (('truth', 'yes', 'yes'), []), lambda: (('truth', 'no', 'no'), [])],
    # it isn't a program: a relation in the world is enough. It is asked with both things known
    'equal': [lambda X: (('equal', X, X, 'yes'), [])] + [lambda x=x, y=y: (('equal', x, y, 'no'), []) for x in ('yes', 'no', 'a') for y in ('yes', 'no', 'a') if x != y],
}
CLAUSES |= {n: [clause(c) if n != 'equal' or not c.__defaults__ else c for c in cs] for n, cs in HALTING.items()}
CORE = sum(EVALUATOR.values(), [])
LIAR = lst(text(lambda X, A, Y: (('go', X, Y), [('run', X, X, A), ('opposite', A, Y)])), *map(text, HALTING['opposite'] + CORE))
CONTRARY = [lambda X, Y: (('contrary', 'yes', X, Y), [('run', LIAR, LIAR, Y)]), lambda X: (('contrary', 'no', X, 'yes'), [])]
UNLIKE = lst(text(lambda H, P, X, T, Y: (('go', (H, (P, X)), Y), [('run', H, (P, X), T), ('contrary', T, X, Y)])), *map(text, CONTRARY + CORE))
# programs that give one answer always, and two that differ
A, B = (lst(text(c)) for c in (lambda X: (('go', X, 'a'), []), lambda X: (('go', X, 'b'), [])))
YES, NO = (lst(text(c)) for c in (lambda X: (('go', X, 'yes'), []), lambda X: (('go', X, 'no'), [])))
OTHER = [lambda X, Y: (('other', 'yes', X, Y), [('run', B, X, Y)]), lambda X, Y: (('other', 'no', X, Y), [('run', A, X, Y)])]
OTHER_TEXT = lst(text(lambda T, X, Y: (('go', (T, X), Y), [('other', T, X, Y)])), *map(text, OTHER + CORE))
CLAUSES |= {'contrary': [clause(c) for c in CONTRARY], 'other': [clause(c) for c in OTHER]}


def answers(p, x, most=3, steps=1_000_000):
    """the answers that are found in that many steps, and whether the search ended"""
    X, found = V(), []
    try:
        for at in solve([('run', p, x, X)], steps):
            found.append(full(X, at))
            if len(found) == most:
                return found, False
    except Big:
        return found, False
    return found, True


HERE_ = {'copy': 'split', 'del': 'stop', 'cons': 'pair', 'unpair': 'apart'}
MORE = load('import computer.rice.given\n')
CONST = {'yes': 'yes', 'no': 'no', 'a': A, 'b': B, 'liar.text': LIAR, 'unlike.text': UNLIKE, 'other.text': OTHER_TEXT}
KNOWN = {'run_unlike': lambda r: [(NO, (A, 'nil'))], 'run_liar': lambda r: [r.choice([YES, NO])],
         'run_other': lambda r: [(r.choice(['yes', 'no', 'a']), thing(r))]}
NEW = ['copy_yes', 'del_yes', 'copy_no', 'del_no', 'opposite_yes', 'opposite_no', 'opposite_truth', 'equal_self', 'equal_opposite', 'run_liar', 'copy_liar', 'del_liar',
       'contrary_yes', 'contrary_no', 'run_unlike', 'copy_unlike', 'del_unlike', 'other_yes', 'other_no', 'run_other', 'copy_other', 'del_other']


def side(g):
    g = g.copy()
    for e in g.edges():
        g.edge_data(e).value = HERE_.get(g.edge_data(e).value, g.edge_data(e).value)
    return g


@pytest.mark.parametrize('name', NEW)
def test_halting_and_rice_on_real_clauses(name):
    """as test_the_rules_on_real_clauses. The liar is searched for a while and has no answer, on both sides"""
    rng, rule, count = random.Random(name), MORE[name], 0
    defs = {n: r for n, r in MORE.items() if n.endswith('_def')}
    old = {n: RULES.get(n) for n in defs}
    RULES.update({n: type(r)(side(r.lhs), side(r.rhs), n) for n, r in defs.items()})
    try:
        for _ in range(8):
            start = KNOWN.get(name, lambda r: [r.choice(['yes', 'no', 'a']) for _ in range(9)])(rng)
            for one, other in ((rule.lhs, rule.rhs), (rule.rhs, rule.lhs)):
                goals, ends = goals_of(side(one), CONST)
                found = []
                try:
                    for at in itertools.islice(solve([('=', a, b) for a, b in zip(ends[:len(one.inputs())], start)] + goals, 5_000), 6):
                        at = dict(at)
                        found.append([full(e, at, lambda: thing(rng)) for e in ends])
                except Big:
                    pass
                for here in found:
                    goals2, ends2 = goals_of(side(other), CONST)
                    assert next(solve([('=', a, b) for a, b in zip(ends2, here)] + goals2), None) is not None, (name, here)
                    count += 1
    finally:
        for n, r in old.items():
            RULES.pop(n) if r is None else RULES.update({n: r})
    assert count or name == 'contrary_yes'


def halting_unlike(h):
    """the program P of computer/halting: {P}(x) = contrary({h}(P . x), x)"""
    return fixed([lambda P, X, T, Y: (('g', P, X, Y), [('run', h, (P, X), T), ('contrary', T, X, Y)]), *CONTRARY, *CORE])


@pytest.mark.parametrize('answer', ['yes', 'no'])
def test_whoever_tells_which_programs_end_is_wrong_about_one(answer):
    h = lst(text(lambda X: (('go', X, answer), [])))
    P = halting_unlike(h)
    assert answers(h, (P, 'a')) == ([answer], True)
    if answer == 'no':
        assert answers(P, 'a') == (['yes'], True)                # "it doesn't end", and it does
    else:
        assert answers(P, 'a', steps=200_000) == ([], False)     # "it ends", and no answer comes: it does what the liar does
        assert answers(LIAR, LIAR, steps=200_000) == ([], False)


def test_whoever_speaks_of_what_programs_do_is_wrong_about_one():
    """q says yes of a, no of b, and answers always: it looks at the last goal of the first clause. P does the same as the program that is left after q's answer, and q says another thing"""
    q = lst(text(lambda R: (('go', (('pair', (('pair', (('thing', 'go'), ('pair', (('variable', 'zero'), ('thing', 'a'))))), ('thing', 'nil'))), R), 'yes'), [])),
            text(lambda R: (('go', (('pair', (('pair', (('thing', 'go'), ('pair', (('variable', 'zero'), ('thing', 'b'))))), ('thing', 'nil'))), R), 'no'), [])),
            text(lambda X, C, R: (('go', (('pair', (X, ('pair', C))), R), 'no'), [])))
    assert (answers(q, A)[0], answers(q, B)[0]) == (['yes'], ['no'])
    P = fixed([lambda P, X, T, Y: (('g', P, X, Y), [('run', q, P, T), ('other', T, X, Y)]), *OTHER, *CORE])
    assert answers(q, P) == (['no'], True)
    assert answers(P, 'nil', most=1)[0] == answers(A, 'nil')[0] == ['a']      # so P does what a does, and q says yes of a and no of P


def test_truth_values_of_byssus():
    """equal, truth and flip of computability/truths, which always answer, keep the same rules about truth values"""
    equal = lambda x, y: int(x == y)                             # noqa: E731
    truth = lambda x: equal(x, 1)                                # noqa: E731
    flip = lambda x: equal(truth(x), 0)                          # noqa: E731
    assert (flip(1), flip(0)) == (0, 1)
    for x in (0, 1, 2, 'a', (1, 0)):
        assert truth(flip(x)) == flip(x) and equal(x, x) == 1 and equal(flip(truth(x)), truth(x)) == 0


# ------------------------------------------------------------ examples: tools/collapse_relations.py asks if a false one follows from the laws
EXAMPLES = {n: r for n, r in load('import tests.examples.clauses\nimport computer.clauses.given\nimport computer.calls.says\n').items() if n.startswith(('always.', 'never.'))
            and not n.startswith('never.own_')}          # a thing is larger than its parts. This Prolog, like others, makes one that isn't


@pytest.mark.parametrize('name', EXAMPLES)
def test_the_examples_on_real_clauses(name, monkeypatch):
    known = load('import tests.examples.clauses\nimport computer.clauses.given\nimport computer.calls.says\n')
    monkeypatch.setitem(globals(), 'RULES', {**RULES, **known})
    rule = EXAMPLES[name]
    if name.startswith('always.'):
        for i in TABLE:
            for one, other in ((rule.lhs, rule.rhs), (rule.rhs, rule.lhs)):
                goals, ends = goals_of(one, {})
                start = [('=', a, i) for a in ends[:len(rule.lhs.inputs())]]
                at = next(solve(start + goals), None)
                assert at is not None, name
                here = [full(e, at, lambda: 'nil') for e in ends]
                goals, ends = goals_of(other, {})
                assert next(solve([('=', a, b) for a, b in zip(ends, here)] + goals), None) is not None, (name, here)
    else:
        goals, _ = goals_of(rule.lhs, {})
        assert next(solve(goals), None) is None, name
