"""The axioms and theorems of worlds/ on real programs: a step is a Python function, a state is a tuple, a text or a pair of states.

The proofs are checked by Chyp. This asks another question: are the axioms true of anything, and of the things that they are meant for? The lenses
here cut what they are given, as memory does, and tidy up the whole."""
import os
import random
import re
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from theories import CASES, VARIABLES, places

WORLDS = [n for n in CASES.names() if n.startswith('worlds/')]
lines = lambda t: [l.replace('with(', 'with_(').split(' : ', 1) for l in t.split('\n') if l and '.' not in l]            # with is a word of Python


def below(name):
    out = []
    for x in CASES[name]['on']:
        out += [y for y in [*below(x), x] if y not in out]
    return out


# ------------------------------------------------------------ values: numbers, texts, pairs, and wholes of three parts
first = lambda x: x[0] if isinstance(x, tuple) and len(x) == 2 else ('half', 1, x)
second = lambda x: x[1] if isinstance(x, tuple) and len(x) == 2 else ('half', 2, x)
norm = lambda x: x % 8 if isinstance(x, int) else tuple(map(norm, x)) if isinstance(x, tuple) else x
whole = lambda x: x if isinstance(x, tuple) and len(x) == 3 else (x, x, x)
as_text = lambda x: x if isinstance(x, str) else f'<{x}>'
join = lambda a, b: b if a == '' else a if b == '' else as_text(a) + as_text(b)


def get(l, s):
    if l[0] == 'both': return get(l[2], get(l[1], s))
    if l[0] == 'half': return (first, second)[l[1]](s)
    return norm(whole(s)[l[1]]) if l[0] == 'cuts' else whole(s)[l[1]]


def put(l, a, s):
    if l[0] == 'both': return put(l[1], put(l[2], a, get(l[1], s)), s)
    if l[0] == 'half': return (first(s), a) if l[1] else (a, second(s))
    new = tuple(a if i == l[1] else x for i, x in enumerate(whole(s)))
    return norm(new) if l[0] == 'cuts' else new


fit = lambda l, a: fit(l[2], a) if l[0] == 'both' else norm(a) if l[0] == 'cuts' else a
neat = lambda p: lambda x: (first(p(x)), second(p(x)))
through = lambda l, p: lambda x: (put(l, first(p((get(l, first(x)), second(x)))), first(x)), second(p((get(l, first(x)), second(x)))))
kept = lambda l: lambda x: (fit(l, first(x)), second(x))
say = lambda x: (join(first(x), second(x)), None)
round_ = lambda p, q: lambda x: through(('half', 1), q)(through(('half', 0), p)(x))
OPS = dict(with_=lambda k, a, b: k(a, b), pair=lambda a, b: (a, b), first=first, second=second, get=get, put=put, fit=fit, join=join, empty='', some_joining=join, joining=join, full=lambda k: k, unit=lambda k: '', nothing=None,
    do=lambda f, a: f(a), after=lambda f, g: lambda a: g(f(a)), stay=lambda a: a, fitted=lambda l: lambda a: fit(l, a),
    pure=lambda f: lambda x: (first(x), f(second(x))), neat=neat, through=through, kept=kept, say=say,
    beside=lambda p: lambda x: (first(p((first(x), first(second(x))))), (second(p((first(x), first(second(x))))), second(second(x)))),
    aside=lambda p: lambda x: (first(p((first(x), second(second(x))))), (first(second(x)), second(p((first(x), second(second(x))))))),
    look=lambda f: lambda x: (first(x), f(x)), forget=lambda a: None, twice=lambda a: (a, a),
    outer=lambda p: p[0], inner=lambda p: p[1], within=lambda p: ('both', *p), one=lambda p: p[0], other=lambda p: p[1],
    left=first, right=second,
    large=lambda x: x[0], small=lambda x: x[1], seen=lambda x: x[2], on_state=lambda f: lambda x: (f(first(x)), second(x)), reads=lambda l: lambda s: get(l, s),
    after_text=lambda t: lambda s: join(t, s), join_both=lambda x: join(first(x), second(x)),
    file=lambda n: ('keeps', n), loading=lambda x: (first(x), first(x)), saving=lambda x: (second(x), None),
    round=round_, on_right=lambda f: lambda t: (first(t), f(second(t))), mine=('half', 0), theirs=('half', 1))


# ------------------------------------------------------------ random things of each kind
def some(rng, deep=2):
    k = rng.randrange(6 if deep else 2)
    return rng.randrange(40) if k == 0 else rng.choice(('', 'a', 'bc', 'def')) if k < 3 else \
        tuple(some(rng, deep - 1) for _ in range(2 if k < 5 else 3))


def program(rng):
    """a function with an answer for everything, mostly a pair, and always the same one"""
    key = rng.random()
    def f(x):
        r = random.Random(f'{key}{x!r}')
        return some(r) if r.random() < .2 else (some(r), some(r))
    return f


def lens(rng):
    return rng.choice((('cuts', rng.randrange(3)), ('cuts', rng.randrange(3)), ('keeps', rng.randrange(3)), ('half', rng.randrange(2)),
                       ('both', ('cuts', rng.randrange(3)), ('cuts', rng.randrange(3)))))


def worlds(rng):
    """two steps and a way to see the small state in the large one: the same step, a part of a whole, or what was printed after some other text"""
    p, l, k = program(rng), lens(rng), rng.randrange(3)
    if k == 0: return neat(p), neat(p), lambda s: s
    if k == 1: return through(l, p), lambda x: kept(l)(neat(p)(x)), lambda s: get(l, s)
    t, q = rng.choice(('', 'x', 'yz')), program(rng)
    says = lambda x: (join(first(x), first(q(second(x)))), second(q(second(x))))
    return says, says, lambda s: join(t, s)


# what goes into a box at a place, if it is not just any value
KIND = {**dict.fromkeys([(b, 0) for b in 'clean cut fit fitted get kept put reads through change'.split()], 'lens'), **dict.fromkeys([(b, 0) for b in 'file load save add'.split()], 'name'),
        **dict.fromkeys([(b, 0) for b in 'do after answer aside beside look neat on_right on_state pure round state_after'.split()] + [('after', 1), ('round', 1), ('through', 1), ('change', 1)], 'program'),
        **dict.fromkeys([(b, 0) for b in 'both_get both_put one other'.split()], 'apart'), **dict.fromkeys([(b, 0) for b in 'outer inner within within_get within_put'.split()], 'inside'),
        **dict.fromkeys([(b, 0) for b in 'large small seen'.split()], 'worlds')}
MAKE = {'lens': lens, 'name': lambda rng: rng.randrange(3), 'program': program, 'worlds': worlds, 'any': some, 'apart': lambda rng: tuple(('cuts', i) for i in rng.sample(range(3), 2)),
        'inside': lambda rng: tuple(('cuts', rng.randrange(3)) for _ in range(2))}


def kinds(theory, law):
    """what each variable of the law stands for"""
    out = {}
    for v, where in places(*CASES[theory].equations[law]).items():
        found = {KIND[p] for p in where if p in KIND} or {'any'}
        assert len(found) == 1, (theory, law, found)
        out[VARIABLES[v]] = found.pop()
    return out


def things(rng, kinds):
    return {v: MAKE[k](rng) for v, k in kinds.items()}


def told(name):
    """the boxes that a theory defines"""
    out = dict(OPS)
    for x in [*below(name), name]:
        for name, l in lines(CASES[x]['defs']):
            a, b = l.split(' = ')
            if name in OPS and 'some_' in b: continue           # a case of core/, which has it for any way to read a value
            out[name] = eval(f'lambda {", ".join(re.findall(r"[A-Z]", a))}: {b}' if '(' in a else b, out)
    return out


@pytest.mark.parametrize('name', WORLDS)
def test_axioms_and_theorems_hold_of_real_programs(name):
    rng = random.Random(name)
    for theory in dict.fromkeys([*below(name), name]):
        if theory.startswith(('core/', 'logic/when')): continue           # tests/test_core.py and test_primes.py have these
        if theory == 'lenses/pairs' and name != 'worlds/steps': continue
        ops = told(theory)
        for law, l in lines(CASES[theory]['axioms']) + lines(CASES[theory]['goals']):
            (a, b), what = l.split(' = '), kinds(theory, law)
            for _ in range(200):
                env = things(rng, what)
                assert eval(a, {**ops, **env}) == eval(b, {**ops, **env}), (theory, a, b, env)


@pytest.mark.parametrize('law, lenses', [('steps_turn', [('cuts', 1), ('cuts', 1)]), ('others_stay', [('cuts', 1), ('cuts', 1)])])
def test_apart_is_needed(law, lenses):
    """The same part twice: two names of one file. Then the laws about parts that are apart are false."""
    a, b = dict(lines(CASES['worlds/apart']['goals']))[law].split(' = ')
    what = kinds('worlds/apart', law)
    [pair] = [v for v, k in what.items() if k == 'apart']
    rng, ops = random.Random(5), told('worlds/apart')
    envs = [things(rng, what) | {pair: tuple(lenses)} for _ in range(50)]
    assert sum(eval(a, {**ops, **e}) != eval(b, {**ops, **e}) for e in envs) > 40


def test_not_every_step_is_a_look():
    """reading the next line is a step whose order counts, which can't go when its answer is not used, and which is not the same done twice"""
    laws = dict(lines(CASES['worlds/looks']['goals']))
    line = lambda x: (first(x)[1:], first(x)[:1])
    env = told('worlds/looks') | {'look': lambda _: line}
    for law in 'look_turn', 'look_gone', 'look_once':
        a, b = laws[law].split(' = ')
        what = kinds('worlds/looks', law)
        values = ['abcd', 1, 2]                                    # the state comes first
        env.update({v: values.pop(0) if k == 'any' else None for v, k in what.items()})
        assert eval(a, env) != eval(b, env)
