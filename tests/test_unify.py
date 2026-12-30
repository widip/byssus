"""unify.chyp on exercises of a course (Paradigmas de Lenguajes, UBA; guides 5, 6 and 7), and against a second algorithm on random terms."""
import os
import random
import shutil

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from unify_terms import inside, items, martelli, read, show, variable

rt = Runtime(load(os.path.join(PRELUDE, 'unify.chyp')))


def chyp(name, *a):
    return rt.call(name, list(a))


def unify_all(equations):
    todo = 0
    for e in reversed(equations):
        todo = (e, todo)
    return chyp('unify.all', todo)


def pairs(text):
    names = {}
    return [tuple(read(t, names) for t in e.split(' = ')) for e in text.split('; ')], names


def shown(s, names):
    return 'no' if s == 'no' else ', '.join(sorted(f'{show(x, names)} := {show(t, names)}' for x, t in items(s)))


# ------------------------------------------------------------ the exercises. ar(A, B) is the type A -> B
EXERCISES = [
    # guide 6, exercise 6
    ('6.6 i', 'f(X, X, Y) = f(a, b, Z)', 'no'),
    ('6.6 ii', 'Y = f(X)', 'Y := f(X)'),
    ('6.6 iii', 'f(g(c, Y), X) = f(Z, g(Z, a))', 'X := g(g(c, Y), a), Z := g(c, Y)'),
    ('6.6 iv', 'f(a) = g(Y)', 'no'),
    ('6.6 v', 'f(X) = X', 'no'),
    ('6.6 vi', 'g(X, Y) = g(f(Y), f(X))', 'no'),
    # guide 6, exercise 8
    ('6.8 i', 'ar(T1, T2) = ar(nat, bool)', 'T1 := nat, T2 := bool'),
    ('6.8 ii', 'ar(T1, T2) = T3', 'T3 := ar(T1, T2)'),
    ('6.8 iii', 'ar(T1, T2) = T2', 'no'),
    ('6.8 iv', 'ar(ar(T2, T1), bool) = ar(T2, T3)', 'no'),
    ('6.8 v', 'ar(T2, ar(T1, bool)) = ar(T2, T3)', 'T3 := ar(T1, bool)'),
    ('6.8 vi', 'ar(T1, bool) = ar(nat, bool); T1 = ar(T2, T3)', 'no'),
    ('6.8 vii', 'ar(T1, bool) = ar(nat, bool); T2 = ar(T1, T1)', 'T1 := nat, T2 := ar(nat, nat)'),
    ('6.8 viii', 'ar(T1, T2) = ar(T3, T4); T3 = ar(T2, T1)', 'no'),
]


@pytest.mark.parametrize('name, text, want', EXERCISES, ids=[e[0] for e in EXERCISES])
def test_exercise(name, text, want):
    equations, names = pairs(text)
    assert shown(unify_all(equations), names) == want
    if len(equations) == 1:
        assert shown(chyp('unify', *equations[0]), names) == want


# which of the upper row unify with which of the lower one: guide 6, exercise 5, and guide 5, exercise 3
TABLES = {
    '6.5': ('p(f(X)); p(a); p(Y); q(X, f(Y)); q(X, f(Z)); q(X, f(a)); X; f(X)',
            'p(X); p(f(a)); p(g(Z)); q(f(Y), X); q(f(Y), f(X)); q(f(Y), Y); f(f(c)); f(g(Y))'),
    '5.3': ('ar(X1, X2); nat; ar(X2, bool); ar(X3, ar(X4, X5))',
            'X1; ar(nat, bool); ar(ar(nat, X2), bool); ar(nat, ar(X2, bool))'),
}


@pytest.mark.parametrize('name', TABLES)
def test_table(name):
    """The variables are shared between the two, as they are written."""
    names = {}
    upper, lower = ([read(t, names) for t in row.split('; ')] for row in TABLES[name])
    for a in upper:
        for b in lower:
            agree([(a, b)], chyp('unify', a, b))


# ------------------------------------------------------------ the second implementation
def agree(equations, s):
    want, _ = martelli(equations)
    assert (s == 'no') == (want is None), equations
    if want is None:
        return
    for a, b in equations:                                   # it solves them
        assert chyp('term.apply', s, a) == chyp('term.apply', s, b)
    ours = dict(items(s))
    assert all(variable(x) for x in ours) and len(ours) == len(list(items(s)))
    assert not any(inside(x, t) for x in ours for t in ours.values())             # nothing left to fill in
    assert chyp('equations', chyp('term.apply', s, s)) == 1                         # it solves itself
    # each is an instance of the other, so both are most general
    back = 0
    for x, t in want.items():
        back = ((x, t), back)
    assert chyp('equations', chyp('term.apply', s, back)) == 1
    assert chyp('equations', chyp('term.apply', back, s)) == 1


def a_term(rng, depth, variables=4):
    if depth and rng.random() < .6:
        return (a_term(rng, depth - 1, variables), a_term(rng, depth - 1, variables))
    return rng.choice([-rng.randint(1, variables)] * 3 + [0, 1, 7, 'a', 'f'])


def hidden(rng, t):
    """t with some parts replaced by variables, so that two of these often unify"""
    if rng.random() < .25:
        return -rng.randint(1, 6)
    return (hidden(rng, t[0]), hidden(rng, t[1])) if type(t) is tuple else t


@pytest.mark.parametrize('seed', range(10))
def test_random(seed):
    rng = random.Random(seed)
    solved = 0
    for i in range(400):
        if i % 2:
            t = a_term(rng, 4)
            equations = [(hidden(rng, t), hidden(rng, t)) for _ in range(rng.randint(1, 3))]
        else:
            equations = [(a_term(rng, 3), a_term(rng, 3)) for _ in range(rng.randint(1, 3))]
        s = unify_all(equations)
        agree(equations, s)
        agree(equations[:1], chyp('unify', *equations[0]))
        solved += s != 'no'
    assert 50 < solved < 350


def test_law_with_any_substitution():
    """with_solutions of unify_laws.chyp, run: any list of equations theta solves the answer exactly when it solves the question."""
    rng = random.Random(1)
    yes = 0
    for _ in range(4000):
        a, b = a_term(rng, 2, 3), a_term(rng, 2, 3)
        start, theta = (0, 0)
        for _ in range(rng.randint(0, 2)):
            start = ((-rng.randint(1, 3), a_term(rng, 1, 3)), start)
        for _ in range(rng.randint(0, 4)):
            theta = ((-rng.randint(1, 3), a_term(rng, 1, 3)), theta)
        left = chyp('equations', chyp('term.apply', theta, chyp('unify.with', start, a, b)))
        right = chyp('equations', chyp('term.apply', theta, start)) and int(chyp('term.apply', theta, a) == chyp('term.apply', theta, b))
        assert left == right
        yes += left
    assert yes > 20


def test_every_round_uses_a_variable():
    """so the rounds never run out. The longest chain: X1 = X2, X2 = X3, ..."""
    n = 30
    a = b = 0
    for i in range(1, n):
        a, b = (-i, a), (-i - 1, b)
    assert len(list(items(chyp('unify', a, b)))) == n - 1


def test_fresh_variables():
    rng = random.Random(2)

    def variables(t):
        return variables(t[0]) | variables(t[1]) if type(t) is tuple else {t} if variable(t) else set()
    for _ in range(300):
        t, u = a_term(rng, 3), a_term(rng, 3)
        v = chyp('term.fresh', t, u)
        assert not variables(t) & variables(v) and len(variables(u)) == len(variables(v))
        assert martelli([(u, v)])[0] is not None


# ------------------------------------------------------------ what Prolog and resolution will do with it
def test_one_step_of_prolog():
    """append([X | Xs], Ys, [X | Zs]) :- append(Xs, Ys, Zs), for the goal append([1, 2], [3], L)"""
    names = {}
    head, body = (read(t, names) for t in ('append(cons(X, Xs), Ys, cons(X, Zs))', 'append(Xs, Ys, Zs)'))
    goal = read('append(cons(1, cons(2, nil)), cons(3, nil), L)', {})
    head, body = chyp('term.fresh', goal, (head, body))
    s = chyp('unify', goal, head)
    assert show(chyp('term.apply', s, body)) == show(read('append(cons(2, nil), cons(3, nil), Z)', {'Z': body[1][1][1][0]}))


def test_resolution():
    """guide 7, exercise 9 viii: not P(Y) or Q(Y), with P(f(Z)), gives Q(f(Z))"""
    p, q = read('p(Y)', {'Y': -1}), read('q(Y)', {'Y': -1})
    other = chyp('term.fresh', (p, q), read('p(f(Z))', {}))
    s = chyp('unify', p, other)
    assert show(chyp('term.apply', s, q)) == f'q({show(other[1][0])})'


def test_numbers_and_symbols_are_different():
    assert chyp('unify', 0, 'a') == 'no' and chyp('unify', (1, 0), 0) == 'no' and chyp('unify', 5, 5) == 0
    assert chyp('unify.with', 'no', 1, 1) == 'no'


# ------------------------------------------------------------ the theorems
def test_theorems_hold_where_they_say_something():
    """The boxes NAME.start of unify_laws.chyp give 1, on terms that unify and on terms that do not, with a theta that solves and one that does not."""
    laws = Runtime(load(os.path.join(PRELUDE, 'unify_laws.chyp')))
    rng, seen = random.Random(3), set()
    for _ in range(1500):
        t, u = a_term(rng, 3), a_term(rng, 2)
        a, b = hidden(rng, t), hidden(rng, t) if rng.random() < .8 else a_term(rng, 2)
        m = chyp('unify', a, b)
        k = theta = ((-rng.randint(1, 6), a_term(rng, 1)), 0)
        if m != 'no' and rng.random() < .7:                        # first m, then something else
            for x, v in items(m):
                theta = ((x, chyp('term.apply', theta, v)), theta)
        solves = chyp('term.apply', theta, a) == chyp('term.apply', theta, b)
        seen.add((m != 'no', solves))
        for name, args in (('unify_no', (theta, a, b)), ('unify_general', (theta, a, b, u)), ('unify_solves', (a, b)), ('unify_twice', (a, b, u)),
                           ('unify_coequalizer', (a, b, theta, theta, u)), ('unify_coequalizer', (a, b, theta, k, u))):
            assert laws.call(name + '.start', list(args)) == 1, (name, args)
    assert seen == {(True, True), (True, False), (False, False)}


def test_check(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    for name in ('unify', 'unify_laws'):
        assert check_file(str(tmp_path / 'lib' / (name + '.chyp'))).ok
