"""The axioms and theorems of languages/ on three small languages.

A program of one of them is ('own', language, number), a translation that keeps a program of any language inside, or, in 'home', a program with its first input
filled in. The proofs are checked by Chyp. This asks another question: are the axioms true of anything?"""
import os
import random
import re
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools'))
from theories import CASES, VARIABLES, places

LANGUAGES = 'home', 'second', 'third'
THEORIES = [n for n in CASES.names() if n.startswith('languages/')]
laws = lambda theory, kind: [(l.split(' : ')[0], *l.split(' : ')[1].split(' = ')) for l in CASES[theory][kind].split('\n') if l]


def is_program(l, x):
    if not isinstance(x, tuple): return False
    return x[0] == 'own' and x[1] == l or x[0] == 'into' and x[2] == l and is_program(x[1], x[3]) or x[0] == 'fix' and l == 'home' and is_program(l, x[1])


program = lambda l, x: x if is_program(l, x) else ('own', l, 0)
into = lambda l, m, x: ('into', l, m, program(l, x))
kept = lambda l, m, y: y[3] if is_program(m, y) and y[:3] == ('into', l, m) else ('own', l, 0)
pick = lambda t, x, y: x if t == 'yes' else y
same = lambda x, y: 'yes' if x == y else 'no'
opposite = lambda t: 'no' if t == 'yes' else 'yes'
pair = lambda x, y: (x, y)
fix = lambda p, x: ('fix', program('home', p), x)


def came(l, m, x):
    """walks back, in turns, until a program is no translation from the other language"""
    there = 'yes'
    while into(m, l, kept(m, l, x)) == x: x, l, m, there = kept(m, l, x), m, l, opposite(there)
    return opposite(there)


def run(l, p, i):
    p = program(l, p)
    while p[0] != 'own': p, i = (p[3], i) if p[0] == 'into' else (p[1], (p[2], i))
    return ('answer', p[1], p[2], i)


BOXES = dict(program=program, into=into, kept=kept, pick=pick, same=same, came=came, run=run, pair=pair, fix=fix, no='no', home='home')


def told():
    """the boxes that the theories define, and not, which is a word of Python"""
    out = dict(BOXES, not_=opposite)
    for theory in THEORIES:
        for name, a, b in laws(theory, 'defs'):
            out[name] = eval(f'lambda {", ".join(re.findall(r"[A-Z]", a))}: {b}', out)
    return out


def some(rng, deep=4):
    """a program, mostly, or a value that is none"""
    if rng.random() < .1: return rng.choice(('yes', 'no', 7, ('own', 'fourth', 1)))
    if not deep or rng.random() < .2: return ('own', rng.choice(LANGUAGES), rng.randrange(3))
    if rng.random() < .15: return fix(some(rng, deep - 1), rng.randrange(3))
    l, m = rng.sample(LANGUAGES[:2], 2) if rng.random() < .7 else rng.choices(LANGUAGES, k=2)
    return into(l, m, some(rng, deep - 1))


# the places of a box where a language goes, or yes and no. Everywhere else goes a program or any other value
KIND = {**dict.fromkeys([(b, i) for b in ('into', 'kept', 'came', 'to', 'through') for i in (0, 1)] + [('through', 2), ('program', 0), ('run', 0), ('partly', 0)], 'language'),
        ('pick', 0): 'choice', ('not', 0): 'choice'}


def kinds(theory, law):
    """what each variable of the law stands for"""
    out = {}
    for v, where in places(*CASES[theory].equations[law]).items():
        found = {KIND[p] for p in where if p in KIND} or {'any'}
        assert len(found) == 1, (theory, law, found)
        out[VARIABLES[v]] = found.pop()
    return out


def things(rng, kinds):
    env = {v: rng.choice(LANGUAGES) if k == 'language' else rng.choice(('yes', 'no')) if k == 'choice' else some(rng) for v, k in kinds.items()}
    languages, others = [v for v, k in kinds.items() if k == 'language'], [v for v, k in kinds.items() if k == 'any']
    if len(others) > 1 and rng.random() < .3: env[others[1]] = env[others[0]]
    if languages and others and rng.random() < .5:           # a program of one of the languages, often a translation of a translation
        x = env[rng.choice(others)]
        for v, l in zip(languages, sorted(LANGUAGES, key=lambda l: not is_program(l, x))): env[v] = l
    return env


python = lambda text: text.replace('not(', 'not_(')


@pytest.mark.parametrize('theory', THEORIES)
def test_axioms_and_theorems_hold_of_three_languages(theory):
    rng, boxes = random.Random(theory), told()
    for law, a, b in laws(theory, 'axioms') + laws(theory, 'goals'):
        what = kinds(theory, law)
        for _ in range(3000):
            env = things(rng, what)
            assert eval(python(a), {**boxes, **env}) == eval(python(b), {**boxes, **env}), (law, a, b, env)


def test_both_ways_of_walking_are_tried():
    rng, seen = random.Random(1), []
    for _ in range(2000):
        e = things(rng, {'X': 'language', 'Y': 'language', 'Z': 'any'})
        if is_program(e['X'], e['Z']): seen.append(came(e['X'], e['Y'], e['Z']))
    assert seen.count('yes') > 200 and seen.count('no') > 200


def test_translating_alone_is_no_isomorphism():
    """into has no inverse: there and back gives the program with two translations around it. to is needed."""
    x = ('own', 'home', 1)
    assert into('second', 'home', into('home', 'second', x)) != x
    to = told()['to']
    assert to('second', 'home', to('home', 'second', x)) == x
    assert to('second', 'home', into('home', 'second', x)) == x


def test_a_translation_that_forgets_the_original():
    """If two programs have one translation, no way back gives both: the theorem needs kept_into."""
    law = CASES['languages/two']['axioms'].split('kept_into : ')[1].split('\n')[0]
    boxes, env = told() | {'into': lambda l, m, x: ('into', l, m, ('own', l, 0))}, {'X': 'home', 'Y': 'second', 'Z': ('own', 'home', 2)}
    a, b = law.split(' = ')
    assert eval(a, {**told(), **env}) == eval(b, {**told(), **env})
    assert eval(a, {**boxes, **env}) != eval(b, {**boxes, **env})
