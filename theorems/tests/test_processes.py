"""sets/processes on finite worlds where different processes let out the same set."""
import os
import random
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools'))
from theories import CASES

lines = lambda name, k: [l.replace('.', '_').split(' : ', 1) for l in CASES[name][k].split('\n') if l]


def world(size, comes, equals):
    every = {(x, y) for x in range(size) for y in range(size)}
    env = {'or_': lambda a, b: a | b, 'and_': lambda a, b: a & b, 'not_': lambda a: every - a, 'turn': lambda a: {(y, x) for x, y in a},
           'then': lambda a, b: {(x, z) for x, y in a for w, z in b if y == w}, 'same': {(x, x) for x in range(size)}, 'all': every, 'comes': comes, 'equals': equals}
    value = lambda text, **more: eval(re.sub(r'\b(or|and|not)\b', r'\1_', text), {**env, **more})
    for name in 'relations/inside', 'sets/processes':
        for _, l in lines(name, 'defs'):
            a, b = l.split(' = ')
            v = re.findall(r'[XYZ]', a)
            env[re.match(r'\w+', a)[0]] = (lambda *x, b=b, v=v: value(b, **dict(zip(v, x)))) if v else value(b)
    return value, every


def holds(value, equation, rng, every):
    more = {v: {p for p in every if rng.random() < .4} for v in 'XYZ'}
    a, b = equation.split(' = ')
    return value(a, **more) == value(b, **more)


def test_doubles():
    """equals is what the axiom says it is exactly when it is true equality of the finite sets, and then everything else holds"""
    rng, doubles = random.Random(3), 0
    for _ in range(25):
        comes = {(a, b) for a in range(6) for b in range(a + 1, 6) if rng.random() < .35}
        real = []
        for b in range(6):
            real.append(frozenset(real[a] for a in range(b) if (a, b) in comes))
        equals = {(a, b) for a in range(6) for b in range(6) if real[a] == real[b]}
        doubles += len(equals) > 6
        value, every = world(6, comes, equals)
        assert value('belongs') == {(a, b) for a in range(6) for b in range(6) if real[a] in real[b]}
        for n, e in lines('sets/processes', 'axioms') + lines('sets/processes', 'goals'):
            assert all(holds(value, e, rng, every) for _ in range(8)), n
        wrong = equals ^ {(rng.randrange(6), rng.randrange(6))}
        value, _ = world(6, comes, wrong)
        assert value('equals') != value('and(included, turn(included))')
    assert doubles > 15


def test_why_regular():
    """x that lets out itself: then the axiom about equals has two answers, and for one of them x is not equal to itself"""
    for equals, fine in (set(), False), ({(0, 0)}, True):
        value, every = world(1, {(0, 0)}, equals)
        assert value('equals') == value('and(included, turn(included))')
        assert (value('or(same, equals)') == value('equals')) == fine
        assert not all(holds(value, dict(lines('sets/processes', 'axioms'))['regular'], random.Random(k), every) for k in range(20))


# ------------------------------------------------------------ programs that are sets
def run(p, x, fuel=60):
    """what the program p gives on x, or None"""
    pair = isinstance(x, tuple)
    if fuel == 0 or p == 'silent':
        return None
    if p in ('left', 'right'):
        return x[p == 'right'] if pair else None
    if p == 'run':
        return run(*x, fuel - 1) if pair else None
    if p == 'pev':
        return (('PEV', x[0]), x[1]) if pair else None
    if not (isinstance(p, tuple) and isinstance(p[0], tuple)):
        return None
    (kind, a), b = p
    if kind == 'PEV':
        return run(a, (b, x), fuel - 1)
    if kind == 'PICK':
        which = {'yes': a, 'no': b}.get(x[0]) if pair else None
        return which and run(which, x[1], fuel - 1)
    if kind == 'REPEAT':
        while True:
            x = run(a, x, fuel - 1)
            if not (isinstance(x, tuple) and x[0] == 'yes'):
                return x[1] if isinstance(x, tuple) and x[0] == 'no' else None
            x = x[1]
    one = run(a, x, fuel - 1) if kind in ('SEQ', 'BOTH') else None
    if one is None:
        return None
    two = run(b, one if kind == 'SEQ' else x, fuel - 1)
    return two if kind == 'SEQ' else None if two is None else (one, two)


def programs():
    """the boxes of programs/yields, as functions from a thing to the set of things that it is related to"""
    make = lambda kind: lambda x: {((kind, x[0]), x[1])} if isinstance(x, tuple) else set()
    constant = lambda c: lambda x: {c}
    env = {'same': lambda x: {x}, 'left': lambda x: {x[0]} if isinstance(x, tuple) else set(), 'right': lambda x: {x[1]} if isinstance(x, tuple) else set(),
           'run': lambda q: {run(*q)} - {None} if isinstance(q, tuple) else set(),
           'then': lambda a, b: lambda x: {z for y in a(x) for z in b(y)}, 'fork': lambda a, b: lambda x: {(u, v) for u in a(x) for v in b(x)},
           'left_code': constant('left'), 'right_code': constant('right'), 'run_code': constant('run'), 'silent': constant('silent'),
           'pev': make('PEV'), 'seq': make('SEQ'), 'both': make('BOTH'), 'pick': make('PICK'),
           'pev_code': constant('pev'), 'repeat': lambda x: {(('REPEAT', x), 0)}}
    env['written'] = constant
    env.update(with_first=lambda p, q: (('PEV', p), q), then_after=lambda p, q: (('SEQ', p), q), side_by_side=lambda p, q: (('BOTH', p), q), either=lambda p, q: (('PICK', p), q),
               over_and_over=lambda p: (('REPEAT', p), 0), **{k + '_code_text': k for k in ('left', 'right', 'run', 'pev')}, silent_text='silent', universal_text='run')
    env['computes'] = lambda a: env['then'](env['fork'](a, env['same']), env['run'])
    return env


def test_programs_let_out():
    env, rng = programs(), random.Random(8)
    for n, l in lines('programs/yields', 'defs'):
        if n not in ('any_input', 'yields'):
            env[n] = eval(l.split(' = ')[1], env)
    few = ['left', 'right', 'silent', (('SEQ', 'right'), 'left'), (('BOTH', 'right'), 'left'), (('PEV', 'left'), 3), (('PICK', 'left'), 'right')]
    things, gave = [0, 'left', (1, 2), ('yes', (3, 4)), ((5, 6), (7, 8)), ('left', (1, 2)), ('no', ('left', 0))], 0
    axiom = dict(lines('programs/yields', 'axioms'))['pev_on'].split(' = ')
    for _ in range(300):
        for v, pick in ('X', few), ('Y', things), ('Z', things):
            table = {x: {p for p in pick if rng.random() < .4} for x in things}
            env[v] = table.__getitem__
        a, b = (eval(s, env) for s in axiom)
        for x in things:
            assert a(x) == b(x)
            gave += len(a(x))
    assert gave > 500
    # the two programs, made by the definitions, let out what the theorems say. A set is the finite set of the sets that it lets out
    moments = ['yes', 'no', 0]
    for _ in range(2):
        moments += [(i, j) for i in moments for j in moments if (i, j) not in moments]
    lets_out = lambda p: {y for m in moments for y in [run(p, m)] if y is not None}
    value = lambda p, deep=4: frozenset(value(q, deep - 1) for q in lets_out(p)) if deep else frozenset()
    make = lambda n, x: next(iter(env[n](x)))
    sets = ['silent']
    for _ in range(12):
        x, y = rng.choice(sets), rng.choice(sets)
        two = make('two_of', (x, y))
        assert lets_out(two) == {x, y}
        one = make('union_of', two)
        assert lets_out(one) == lets_out(x) | lets_out(y)
        sets += [two] if len(repr(two)) < 1500 else []
        if len(repr(two)) < 700:
            assert value(two) == {value(x), value(y)} and value(one) == value(x) | value(y)
    assert lets_out('silent') == set() and len({value(s) for s in sets if len(repr(s)) < 700}) > 3
    codes = [n for n, _ in lines('programs/yields', 'goals') if n.endswith('_run') and n not in ('two_of_run', 'union_of_run')]
    for n in codes:
        a, b = dict(lines('programs/yields', 'goals'))[n].split(' = ')
        if 'when' not in b and 'all' not in b and 'chooser' not in b:
            a, b = eval(a, env), eval(b, env)
            assert all(a(x) == b(x) for x in things + moments), n


single = lambda r: {(x, y) for x, y in r if sum(p[0] == x for p in r) == 1}
whole = lambda r: single(r) | {(x, x) for x in range(5)} - {(x, x) for x, _ in single(r)}


def test_solid():
    """any graph, with circles. solid is what one gets by adding, again and again, what lets out only solid things"""
    rng, circles = random.Random(9), 0
    skip = re.compile(r'two_of|union_of|silent|fine|left')
    for _ in range(30):
        n = 5
        yields = {(a, b) for a in range(n) for b in range(n) if rng.random() < .25}
        good = set()
        for _ in range(n):
            good = {a for a in range(n) if all(b in good for x, b in yields if x == a)}
        circles += 0 < len(good) < n
        comes = {(b, a) for a, b in yields if a in good}
        sets = {a: None for a in range(n)}
        def real(a):
            return frozenset(real(b) for b, x in comes if x == a)
        sets = [real(a) for a in range(n)]
        equals = {(a, b) for a in range(n) for b in range(n) if sets[a] == sets[b]}
        value, every = world(n, comes, equals)
        here = {'yields': yields, 'solid': {(a, b) for a in good for b in range(n)}}
        for k, e in lines('sets/programs', 'axioms') + lines('sets/programs', 'goals'):
            if not skip.search(e):
                for _ in range(6):
                    more = {v: {p for p in every if rng.random() < .4} for v in 'XYZ'}
                    a, b = e.split(' = ')
                    assert value(a, **here, **more, only=single, map=whole) == \
                        value(b, **here, **more, only=single, map=whole), k
    assert circles > 8


# ------------------------------------------------------------ replacement, separation, infinity, power set
def library(**chosen):
    """the programs made by the definitions of these theories, with a program chosen for each box that they leave open"""
    env = programs()
    env.update({k + '_text': v for k, v in {'law': 'silent', 'test': 'silent', 'judge': 'silent', **chosen}.items()})
    for name in 'programs/yields', 'sets/replacement', 'sets/infinity', 'sets/power':
        for n, l in lines(name, 'defs'):
            text = l.split(' = ', 1)[1]
            if set(re.findall(r'\w+', text)) <= set(env):         # the others are relations, not programs
                env[n] = eval(text, env)
    env['goal_text'] = env['judging_text']
    for n, l in lines('programs/recursion', 'defs'):
        env[n] = eval(l.split(' = ', 1)[1], env)
    return lambda n, x=0: next(iter(env[n](x)))


def some_moments():
    m = ['yes', 'no', 0]
    for _ in range(2):
        m += [(i, j) for i in m for j in m if (i, j) not in m]
    return m


MOMENTS = some_moments()
lets_out = lambda p, moments=MOMENTS: {y for m in moments for y in [run(p, m)] if y is not None}
real = lambda p, moments=MOMENTS: frozenset(real(q, moments) for q in lets_out(p, moments))


def number(k):
    return frozenset(number(i) for i in range(k))


def some_sets(make):
    zero = 'silent'
    one = make('two_of', (zero, zero))
    pair = make('two_of', (one, zero))
    return [zero, one, pair, make('two_of', (one, one)), make('two_of', (pair, one))]


def test_replacement():
    """the image under a program lets out exactly what the program gives, and as sets it is the image of the set"""
    code = library()('grow_code')
    make = library(law=code, test=(('PEV', 'left'), ('left', 0)))
    for g in some_sets(make):
        for h in 'left', code, (('PEV', 'left'), 'silent'):
            assert lets_out(make('image_of', (h, g))) == {run(h, x) for x in lets_out(g)} - {None}
        assert run(code, g) == make('grow', g) and real(make('grow', g)) == real(g) | {real(g)}
        assert real(make('by_law', g)) == {x | {x} for x in real(g)}


def test_separation():
    """what is let out is what the test ends on, and nothing changes in it"""
    first = (('SEQ', 'left'), 'left')           # ends on programs made with pev, both or seq, and not on 'silent'
    make = library(test=first)
    for g in some_sets(make):
        assert lets_out(make('by_test', g)) == {x for x in lets_out(g) if run(first, x) is not None}
        assert lets_out(make('cut_of', g)) == lets_out(make('by_test', g))
        assert real(make('by_test', g)) == {x for x in real(g) if x}


def test_infinity():
    """numbers lets out 0, 1, 2 ... as von Neumann wrote them: the moment says how many rounds"""
    make = library()
    count = lambda k: ('yes', count(k - 1)) if k else ('no', 0)
    further = make('further')
    asks = MOMENTS[:12]                       # what x with x added lets out: first the things of x, then x
    for k in range(5):
        asks = asks + [('yes', m) for m in asks if ('yes', m) not in asks] + [('no', 'yes')]
        assert real(run(further, count(k)), asks) == number(k + 1)
    found = {real(x, MOMENTS[:12]) for x in lets_out(make('numbers'))}
    assert number(0) in found and number(1) in found
    assert all(x in [number(k) for k in range(8)] for x in found)


def test_parts():
    """for each program e, the things of g at the places that e lets out. Among them, for a finite g, every part of g"""
    make = library()
    for g in some_sets(make):
        parts = make('parts_of', g)
        places = MOMENTS[:12]
        found = set()
        for a in places + [None]:
            for b in places:
                e = 'silent' if a is None else make('two_of', (a, b))
                part = run(parts, e)
                assert lets_out(part) == {run(g, i) for i in lets_out(e)} - {None}
                found.add(real(part, places))
        assert found == {frozenset(x for k, x in enumerate(sorted(real(g), key=repr)) if n >> k & 1) for n in range(2 ** len(real(g)))}


def test_no_program_answers():
    """the program that asks judge about itself lets out itself when judge ends, and then it is not regular. Else it lets out nothing"""
    for judge, ends in ('silent', False), (('PEV', 'left'), None), ((('PEV', 'left'), 'yes'), True), ((('SEQ', 'left'), 'left'), True), ('run', None):
        odd = library(judge=judge)('itself')
        said = run(judge, odd) is not None
        assert ends is None or said == ends
        assert lets_out(odd, MOMENTS[:12]) == ({odd} if said else set())


def test_person():
    """the person as a relation, in any finite world where some things are not regular"""
    rng = random.Random(4)
    for _ in range(30):
        n = 6
        yields = {(a, b) for a in range(n) for b in range(n) if rng.random() < .2}
        good = set()
        for _ in range(n):
            good = {a for a in range(n) if all(b in good for x, b in yields if x == a)}
        comes = {(b, a) for a, b in yields if a in good}
        as_set = lambda a: frozenset(as_set(b) for b, x in comes if x == a)
        sets = [as_set(a) for a in range(n)]
        value, every = world(n, comes, {(a, b) for a in range(n) for b in range(n) if sets[a] == sets[b]})
        here = {'yields': yields, 'solid': {(a, b) for a in good for b in range(n)}}
        here['person'] = value('and(turn(included), turn(solid))', **here)
        assert here['person'] == {(g, x) for g in range(n) for x in good if sets[x] <= sets[g]}
        here['same_set'] = value('and(and(solid, turn(solid)), equals)', **here)
        here['members'] = value('and(turn(belongs), turn(solid))', **here)
        for name, only in ('sets/power', r'person_|within_|equals_within|no_self|own_self_none'), ('sets/replacement', r'members_|same_set_turn|solid_columns|comes_stays'):
            for k, e in lines(name, 'goals'):
                if re.match(only, k) and not re.search(r'left|power_out', e):
                    a, b = e.split(' = ')
                    more = {v: {p for p in every if rng.random() < .4} for v in 'XYZ'}
                    more['own_self'] = set()
                    assert value(a, **here, **more) == value(b, **here, **more), k
