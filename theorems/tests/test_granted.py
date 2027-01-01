"""The known theorems in granted/ are not proved here, so a mistake in how one is written would go unseen. Here the rules of those files, and of the theories on them, are
computed on real numbers, relations, programs and terms. This reads the files themselves. Needs Chyp in PYTHONPATH, and byssus for `unify`."""
import functools
import itertools
import math
import os
import random
import re
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(HERE, 'tests'), os.path.dirname(HERE)]
parser = pytest.importorskip('chyp.parser')
from test_check import run, star                 # noqa: E402

sys.setrecursionlimit(100_000)


@functools.cache
def rules(*modules):
    """the rules of these files, and the definitions they need"""
    state = parser.parse(''.join(f'import {m}\n' for m in modules), os.path.join(HERE, 'x.chyp'))
    assert not [e for e in state.errors if not e[2].endswith('already defined.')]
    return state.rules


def stated(module):
    with open(os.path.join(HERE, *module.split('.')) + '.chyp') as f:
        return re.findall(r'^rule ([\w.]+)', f.read(), re.M)


def alone(boxes, *modules):
    """the same, without what the files import: the boxes are said here, as unification/ takes minutes to read"""
    text = [f'gen {b} : {n} -> 1' for b, n in boxes.items()] + ['gen copy : 1 -> 2', 'gen del : 1 -> 0']
    for m in modules:
        with open(os.path.join(HERE, *m.split('.')) + '.chyp') as f:
            text += re.findall(r'^rule [^#]*?(?=\n(?:rule|#|\Z)|\Z)', f.read(), re.M)
    state = parser.parse('\n'.join(text) + '\n', os.path.join(HERE, 'x.chyp'))
    assert not state.errors, state.errors
    return state.rules


def value(g, given, box, known):
    """what comes out of a diagram. A box that is not in `box` is what its definition says"""
    val, todo = dict(zip(g.inputs(), given)), list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        if d.value == 'copy': val.update(dict.fromkeys(d.t, val[d.s[0]]))
        elif d.value != 'del':
            args = [val[v] for v in d.s]
            [val[d.t[0]]] = [box[d.value](*args)] if d.value in box else value(known[d.value + '_def'].rhs, args, box, known)
    return [val[v] for v in g.outputs()]


def holds(rule, given, box, known, same=lambda a, b: a == b):
    a, b = (value(g, given[:len(g.inputs())], box, known) for g in (rule.lhs, rule.rhs))
    return all(map(same, a, b))


# ------------------------------------------------------------ whole numbers and division with remainder. x mod 0 is x, as in Lean, and x / 0 is 0
WHOLE = {'add': lambda a, b: a + b, 'mul': lambda a, b: a * b, 'sub': lambda a, b: a - b, 'n_0': lambda: 0, 'n_1': lambda: 1, 'n_8': lambda: 8, 'pow': lambda n: 2 ** n if n >= 0 else 0,
         'quot': lambda a, b: a // b if b else 0, 'mod': lambda a, b: a % b if b else a}


@pytest.mark.parametrize('module', ['granted.sums', 'granted.whole_numbers', 'granted.powers_of_two', 'granted.division', 'numbers.division.says', 'granted.extension', 'numbers.sizes.says'])
def test_whole_numbers(module):
    """for every number: also below 0, and for sizes of 0 and less. No law has an exception"""
    known, r = rules(module), random.Random(module)
    for name in (n for n in stated(module) if not n.startswith(('dup.', 'drop.', 'copy_'))):
        n = len(known[name].lhs.inputs())
        few = itertools.product(range(-9, 10) if n < 4 else range(-3, 4), repeat=n) if n < 6 else ()
        for given in itertools.chain(few, ([r.choice((r.randrange(-3, 9), r.randrange(-300, 300))) for _ in range(n)] for _ in range(600))):
            assert holds(known[name], list(given), WHOLE, known), (name, given)


def test_whole_numbers_are_not_empty():
    """boxes with a mistake break the laws: byssus's x mod 0 = 0, a remainder rounded as in C, one that is too large, and a power that is one step behind"""
    def broken(module, law, box, given):
        known = rules(module)
        return not holds(known[law], given, {**WHOLE, **box}, known)
    assert broken('granted.division', 'division_sum', {'mod': lambda a, b: a % b if b else 0}, [5, 0])
    assert broken('granted.division', 'division_one', {'mod': lambda a, b: int(math.fmod(a, b))}, [-5, 3, 4])
    assert broken('granted.extension', 'fits', {'mod': lambda a, b: a % b + b if b else a}, [3, 5])
    assert broken('granted.powers_of_two', 'pow_twice', {'pow': lambda n: 2 ** max(n - 1, 0)}, [3])


# ------------------------------------------------------------ Kleene algebra, on relations between 4 things
ALL = frozenset(itertools.product(range(4), repeat=2))
SAME = frozenset((x, x) for x in range(4))
RELATIONS = {'or': lambda a, b: a | b, 'not': lambda a: ALL - a, 'all': lambda: ALL, 'same': lambda: SAME, 'turn': lambda a: frozenset((y, x) for x, y in a),
             'then': lambda a, b: frozenset((x, z) for x, y in a for w, z in b if y == w)}


def closed(a):
    out = SAME | a
    while out != (more := out | RELATIONS['then'](out, out)): out = more
    return out


@pytest.mark.parametrize('module', ['granted.star', 'relations.repeat.given', 'relations.repeat.says', 'relations.loops.says'])
def test_star(module):
    known, r = rules('relations.loops.given', module), random.Random(module)
    box = {**RELATIONS, 'star': closed}
    for name in stated(module):
        for _ in range(60):
            given = [frozenset(p for p in ALL if r.random() < k) for k in r.choices((.1, .25, .5, .8), k=4)]
            assert holds(known[name], given, box, known), (name, given)


def test_only_the_real_star_has_these_laws():
    """a star that relates all, and one that makes one step at most"""
    known, r = rules('granted.star'), random.Random(5)
    given = [[frozenset(p for p in ALL if r.random() < .2) for _ in range(3)] for _ in range(60)]
    says = lambda star: {n for n in stated('granted.star') if all(holds(known[n], g, {**RELATIONS, 'star': star}, known) for g in given)}
    assert says(closed) == set(stated('granted.star'))
    assert 'star_open' not in says(lambda a: ALL)
    assert not {'star_open', 'denesting', 'star_more'} & says(lambda a: a | SAME)


def expression(g):
    """what comes out of a diagram, as a regular expression: () is the empty word, a number is a letter, and a sum is a set"""
    add = lambda a, b: ('or', frozenset().union(*(x[1] if type(x) is tuple and x[:1] == ('or',) else {x} for x in (a, b))))
    return value(g, list(range(len(g.inputs()))), {'same': lambda: (), 'or': add, 'then': follow, 'star': lambda a: ('star', a)}, {})


def follow(a, b): return b if a == () else a if b == () else ('then', a, b)


def ends(e):
    """is the empty word one of its words?"""
    if type(e) is int: return False
    return e == () or e[0] == 'star' or (any if e[0] == 'or' else all)(map(ends, e[1] if e[0] == 'or' else e[1:]))


def after(e, x):
    """what can follow the letter x, as a set of expressions (Antimirov's partial derivatives, of which there are finitely many)"""
    if type(e) is int: return {()} if e == x else set()
    if e == (): return set()
    if e[0] == 'or': return set().union(*(after(a, x) for a in e[1]))
    if e[0] == 'star': return {follow(a, e) for a in after(e[1], x)}
    return {follow(a, e[2]) for a in after(e[1], x)} | (after(e[2], x) if ends(e[1]) else set())


def same_words(rule):
    """decided, not sampled: goes through all pairs of states that the two sides can reach together"""
    [a], [b] = expression(rule.lhs), expression(rule.rhs)
    todo, seen = [(frozenset({a}), frozenset({b}))], set()
    while todo:
        p, q = pair = todo.pop()
        if pair in seen: continue
        seen.add(pair)
        if any(map(ends, p)) != any(map(ends, q)): return False
        todo += [tuple(frozenset().union(*(after(e, x) for e in s)) for s in pair) for x in range(len(rule.lhs.inputs()))]
    return True


def test_regular_expressions():
    """each equation in granted/star, but the one with the converse, is one of regular expressions with the same words"""
    known, names = rules('granted.star'), [n for n in stated('granted.star') if n != 'turn_star']
    assert len(names) >= 10
    for n in names: assert same_words(known[n]), n


def test_a_wrong_regular_expression_is_seen():
    state = parser.parse('''gen copy : 1 -> 2
gen same : 0 -> 1
gen star : 1 -> 1
gen or : 2 -> 1
gen then : 2 -> 1
rule order : then = sw ; then
rule apart : or ; star = star * star ; or
rule once : star = copy ; id * star ; then
rule twice : copy ; then ; star = star
rule true : star ; star = same * star ; then
''', os.path.join(HERE, 'x.chyp'))
    assert not state.errors, state.errors
    assert [n for n in ('order', 'apart', 'once', 'twice', 'true') if same_words(state.rules[n])] == ['true']


# ------------------------------------------------------------ programs. A relation is a function from a thing to a set of things, and EVERY is the set of all things
EVERY = 'everything'
THINGS = [0, 3, 'same', 'left', (2, 5), (('left', 1), 4), ('twice', 7), ((1, 2), (3, 4)), (('SEQ', 'left'), 'left'), ('same', ('left', (1, 2))), ('right', (1, 'left')), ('pev', ('left', 3)),
          (('SEQ', 'right'), 'twice'), ((('SEQ', 'right'), 'twice'), (4, 5))]
FEW = ['left', 'right', 'same', 'twice', 'pev', (('SEQ', 'right'), 'twice'), (('BOTH', 'same'), 'left'), (('PEV', 'left'), 'twice'), (('PEV', 'pev'), 'left'), (('PEV', 'pev'), 'fact')]


def join(a, b):
    def out(x):
        if a(x) == EVERY: return b(0) if b(0) == b(1) == EVERY else 1 / 0
        parts = [b(y) for y in a(x)]
        return EVERY if EVERY in parts else frozenset().union(*parts)
    return out


def both(a, b):
    return lambda x: a(x) if b(x) == EVERY else b(x) if a(x) == EVERY else a(x) & b(x)


half = lambda i: lambda: lambda x: frozenset({x[i]}) if isinstance(x, tuple) else frozenset()
make = lambda kind: lambda: lambda x: frozenset({((kind, x[0]), x[1])}) if isinstance(x, tuple) else frozenset()
text = lambda kind: lambda p, q: ((kind, p), q)
PROGRAMS = {'same': lambda: lambda x: frozenset({x}), 'all': lambda: lambda x: EVERY, 'then': join, 'and': both, 'left': half(0), 'right': half(1),
            'pev': make('PEV'), 'seq': make('SEQ'), 'both': make('BOTH'), 'fork': lambda a, b: lambda x: frozenset(itertools.product(a(x), b(x))),
            'run': lambda: lambda q: frozenset({run(*q)} - {None}) if isinstance(q, tuple) else frozenset(), 'only': lambda a: lambda x: a(x) if len(a(x)) == 1 else frozenset(),
            'written': lambda p: lambda x: frozenset({p}), 'with_first': text('PEV'), 'then_after': text('SEQ'), 'side_by_side': text('BOTH'), 'smn': text('PEV'),
            'total': lambda a: lambda x: EVERY if all(map(a, THINGS)) else frozenset(), 'smn.text': lambda: 'pev', 'universal.text': lambda: 'universal',
            'left_code.text': lambda: 'left', 'right_code.text': lambda: 'right', 'pev_code.text': lambda: 'pev'}


@pytest.mark.parametrize('module', ['granted.enumeration', 'granted.smn', 'granted.rogers', 'programs.fixed_point.says', 'programs.rogers.says'])
def test_programs(module):
    fixed = rules('programs.fixed_point.given')
    known, r = rules(module.replace('.says', '.given'), module), random.Random(module)
    box = {**PROGRAMS, 'rogers': lambda f: value(fixed['moved_def'].rhs, [f], PROGRAMS, fixed)[0]}
    gave = 0

    def same(a, b):
        nonlocal gave
        if not callable(a): return a == b
        gave += sum(a(x) not in (EVERY, frozenset()) for x in THINGS)
        return all(a(x) == b(x) for x in THINGS)
    for name in stated(module):
        if re.match('dup|drop', name): continue
        rule = known[name]
        n = len(rule.lhs.inputs())
        words = name in ('turning_input',)                       # its second input is a relation, not a program
        for given in itertools.product(FEW, repeat=n):
            given = [given[0], PROGRAMS['then'](PROGRAMS['same'](), half(r.randrange(2))())] if words else list(given)
            assert holds(rule, given, box, known, same), (name, given)
    assert gave >= 5


# ------------------------------------------------------------ filling in. A substitution is ('s', what X becomes, what Y becomes, what Z becomes)
def test_elimination():
    known, r = rules('granted.elimination'), random.Random(9)
    names = ('X', 'Y', 'Z')
    term = lambda deep: (term(deep - 1), term(deep - 1)) if deep and r.random() < .6 else r.choice(names + (0, 1))
    is_sub = lambda s: isinstance(s, tuple) and len(s) == 4
    is_term = lambda u: not is_sub(u) and (all(map(is_term, u)) if isinstance(u, tuple) else True)
    apply = lambda s, u: (apply(s, u[0]), apply(s, u[1])) if isinstance(u, tuple) else s[1 + names.index(u)] if u in names else u
    box = {**PROGRAMS, 'act': lambda: lambda w: frozenset({apply(*w)} if isinstance(w, tuple) and len(w) == 2 and is_sub(w[0]) and is_term(w[1]) else ()),
           'bind': lambda: lambda w: frozenset({('s', *(w[1] if v == w[0] else v for v in names))} if isinstance(w, tuple) and len(w) == 2 and w[0] in names else ())}
    solved = changed = 0
    for _ in range(4000):
        x, t, u, s = r.choice(names + (0,)), term(2), term(3), ['s', *(term(1) for _ in names)]
        if x in names and r.random() < .7: s[1 + names.index(x)] = apply(s, t)                   # often a solution of x = t, if x is not in t
        s = tuple(s)
        found = r.choice([{(x, t)}, {(x, t)}, {(x, t)}, set(), {(x, t), (x, u)}])
        a, b = (value(g, [lambda w: frozenset(found) if w == u else frozenset()], box, known)[0]((s, u)) for g in (known['elimination'].lhs, known['elimination'].rhs))
        assert a == b, (s, u, found)
        solved += bool(a)
        changed += bool(a) and x in str(u)
        if a: assert found == {(x, t)} and apply(s, x) == apply(s, t)
    assert solved > 500 and changed > 200, (solved, changed)


# ------------------------------------------------------------ unification. A number below 0 is a variable
variable = lambda t: type(t) is int and t < 0


def fill(s, t):
    if type(t) is tuple: return fill(s, t[0]), fill(s, t[1])
    while variable(t) and type(s) is tuple:
        if type(s[0]) is tuple and s[0][0] == t: return s[0][1]
        s = s[1]
    return t


def inside(x, t): return t == x or type(t) is tuple and (inside(x, t[0]) or inside(x, t[1]))


def robinson(a, b):
    """a most general unifier, written here apart from byssus: equations in a list, and a table of variables"""
    todo, table = [(a, b)], {}
    deep = lambda t: tuple(map(deep, t)) if type(t) is tuple else deep(table[t]) if variable(t) and t in table else t
    while todo:
        x, y = map(deep, todo.pop())
        if x == y: continue
        if not variable(x): x, y = y, x
        if variable(x):
            if inside(x, y): return 'no'
            table[x] = y
        elif type(x) is type(y) is tuple: todo += zip(x, y)
        else: return 'no'
    out = 0
    for x in table: out = ((x, deep(x)), out)
    return out


def some(r, deep=3):
    if not deep or r.random() < .4: return r.choice((-1, -2, -3, -4, 0, 1, 'a'))
    return some(r, deep - 1), some(r, deep - 1)


def test_unification(tmp_path):
    pytest.importorskip('byssus')
    from byssus.loader import load
    from byssus.runtime import Runtime
    from byssus.specialize import PRELUDE
    os.symlink(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'u.chyp').write_text('import lib.unify\n')
    program = load(str(tmp_path / 'u.chyp'))
    assert not program.errors, program.errors
    rt, r = Runtime(program), random.Random(4)
    ours = functools.cache(lambda a, b: rt.call('unify', [a, b]))
    box = {'cons': lambda a, b: (a, b), 'term.apply.from': lambda x: fill(*x), 'eq': lambda a, b: int(a == b), 'ite': lambda c, x, y: x if c else y, 'n.0': lambda: 0, 'n.1': lambda: 1,
           's.no': lambda: 'no', 'robinson': robinson, 'unify': ours, 'robinson.through': lambda a, b, t: t}      # sigma is written out in full, so theta after sigma is theta
    sizes = {'cons': 2, 'term.apply.from': 1, 'eq': 2, 'ite': 3, 'n.0': 0, 'n.1': 0, 's.no': 0, 'robinson': 2, 'unify': 2, 'robinson.through': 3}
    known, solved, failed = alone(sizes, 'granted.unification', 'unification.robinson.says'), 0, 0
    for _ in range(1500):
        a, b, u = some(r), some(r), some(r)
        m = robinson(a, b)
        if r.random() < .7:                                      # a theta that makes a and b equal, if there is one: more filled in after m
            more = tuple((x, some(r, 1)) for x in (-1, -2, -3, -4))
            then = 0
            for x in (-1, -2, -3, -4): then = ((x, fill((more[0], (more[1], (more[2], (more[3], 0)))), fill(m, x))), then)
        else: then = ((r.randrange(-4, 0), some(r)), 0)
        solved += fill(then, a) == fill(then, b)
        failed += ours(a, b) == 'no'
        assert (m == 'no') == (ours(a, b) == 'no')
        for name in stated('granted.unification') + stated('unification.robinson.says'):
            given = [a, b] if name == 'unify_no_robinson' else [then, a, b, u]
            assert holds(known[name], given, box, known), (name, given)
    assert solved > 200 and failed > 200


# ------------------------------------------------------------ substitutions and the first difference of two terms, as unification/program.chyp has them
def differ(x, y):
    if type(x) is type(y) is tuple:
        d = differ(x[0], y[0])
        return d if type(d) is tuple else differ(x[1], y[1])
    return 0 if x == y else (x, y)


def solves(s): return s == 0 if type(s) is not tuple else type(s[0]) is tuple and s[0][0] == s[0][1] and solves(s[1])
def bindings(s): return s == 0 if type(s) is not tuple else type(s[0]) is tuple and bindings(s[1])
def count(t): return count(t[0]) + count(t[1]) if type(t) is tuple else int(variable(t))
def covers(d, x): return covers(d, x[0]) and covers(d, x[1]) if type(x) is tuple else not variable(x) or inside(x, d)


TERMS = {'term.differ.from': lambda x: differ(*x), 'term.apply.from': lambda x: fill(*x), 'term.occurs.from': lambda x: int(inside(*x)), 'covers': lambda x: int(covers(*x)),
         'equations': lambda s: int(solves(s)), 'pairs': lambda s: int(bindings(s)), 'term.count': count}
PLAIN = {'cons': lambda a, b: (a, b), 'fst': lambda x: x[0] if type(x) is tuple else 0, 'snd': lambda x: x[1] if type(x) is tuple else 0, 'pairp': lambda x: int(type(x) is tuple),
         'eq': lambda a, b: int(a == b), 'lt': lambda a, b: int(type(a) is type(b) is int and a < b), 'ite': lambda c, x, y: x if c else y, 'n.0': lambda: 0, 'n.1': lambda: 1, 's.no': lambda: 'no',
         'sub': lambda a, b: a - b}


def binding_list(r, n=3): return functools.reduce(lambda s, _: ((r.randrange(-4, 0), some(r, 2)), s), range(r.randrange(n)), 0)


SUBSTITUTIONS = ('first_difference', 'composition', 'no_occurrence', 'occurs_check', 'solved_form', 'fewer_variables')


@functools.cache
def about_terms():
    known = rules(*(f'granted.{m}' for m in SUBSTITUTIONS))
    return known, [(m, n) for m in SUBSTITUTIONS for n in stated(f'granted.{m}')]


@pytest.mark.parametrize('module', SUBSTITUTIONS)
def test_terms(module):
    """each statement on random terms, substitutions among them, and how often what it asks for is there"""
    known, names = about_terms()
    r, box = random.Random(module), {**PLAIN, **TERMS}
    for name in [n for m, n in names if m == module]:
        n, asked = len(known[name].lhs.inputs()), 0
        for _ in range(4000):
            kind = [r.choice((some, some, lambda r: binding_list(r), lambda r: r.randrange(-4, 0)))(r) for _ in range(n)]
            if n > 1 and r.random() < .5:                        # two of them alike, or one in the other
                i, j = r.sample(range(n), 2)
                kind[i] = r.choice((kind[j], (kind[j], some(r, 1)), fill(binding_list(r), kind[j])))
            if n == 3 and r.random() < .3:                       # something that makes the first two alike
                m = robinson(*kind[:2])
                if m != 'no': kind[2] = m
            assert holds(known[name], kind, box, known), (name, kind)
            conditions = []
            value(known[name].lhs, kind, {**box, 'ite': lambda c, x, y: (conditions.append(c), x if c else y)[1]}, known)
            asked += bool(conditions[-1])                        # the last choice is the outer one
        assert asked > 20, (name, asked)


@pytest.mark.parametrize('box, wrong', [('term.differ.from', lambda x: differ(x[1], x[1]) or (1, 1)), ('term.apply.from', lambda x: x[1] if type(x[1]) is tuple else fill(*x)),
                                        ('term.occurs.from', lambda x: int(x[0] == x[1])), ('term.count', lambda t: 0), ('covers', lambda x: int(count(x[1]) <= count(x[0]))), ('equations', lambda s: 1)])
def test_terms_are_not_empty(box, wrong):
    """a wrong program breaks some statement"""
    known, names = about_terms()
    r, boxes = random.Random(box), {**PLAIN, **TERMS, box: wrong}
    for _ in range(6000):
        name = r.choice(names)[1]
        given = [r.choice((some(r), binding_list(r), r.randrange(-4, 0))) for _ in known[name].lhs.inputs()]
        if len(given) > 1 and r.random() < .5: given[0] = r.choice((given[1], (given[1], 0)))
        if not holds(known[name], given, boxes, known): return
    assert False, f'{box} may be anything'


def test_terms_are_those_of_byssus(tmp_path):
    """what is written above does what the definitions in unification/program.chyp do"""
    pytest.importorskip('byssus')
    from byssus.loader import load
    from byssus.runtime import Runtime
    from byssus.specialize import PRELUDE
    os.symlink(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'u.chyp').write_text('import lib.unify\n')
    rt, r = Runtime(load(str(tmp_path / 'u.chyp'))), random.Random(5)
    for _ in range(300):
        x, y, s = some(r), some(r), binding_list(r)
        for b, given in (('term.differ.from', (x, y)), ('term.apply.from', (s, x)), ('term.occurs.from', (x, y)), ('term.count', x), ('equations', r.choice((0, ((x, x), 0), ((x, y), 0))))):
            assert rt.call(b, [given]) == TERMS[b](given), (b, given)


# ------------------------------------------------------------ truth tables
def rows(g):
    """what comes out in each row, for all rows at once: value -> the rows with it, as the bits of a number. A wire is 0, or a value of its own that is not 0, known by its name"""
    k = len(g.inputs())
    full, val, todo = (1 << (1 << k)) - 1, {}, list(g.edges())
    for i, v in enumerate(g.inputs()):
        yes = functools.reduce(lambda b, n: b | b << n, (1 << m for m in range(i + 1, k)), ((1 << (1 << i)) - 1) << (1 << i))
        val[v] = {i + 2: yes, 0: full & ~yes}
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        if d.value == 'copy': val.update(dict.fromkeys(d.t, val[d.s[0]]))
        elif d.value == 'n.0': val[d.t[0]] = {0: full}
        elif d.value == 'n.1': val[d.t[0]] = {1: full}
        elif d.value == 'ite':
            c, *xy = (val[v] for v in d.s)
            no, out = c.get(0, 0), {}
            for x, m in zip(xy, (full & ~no, no)):
                for w, b in x.items(): out[w] = out.get(w, 0) | b & m
            val[d.t[0]] = {w: b for w, b in out.items() if b}
        else: assert d.value == 'del', f'{d.value} is not a choice'
    return [val[v] for v in g.outputs()]


def test_truth_tables():
    known, names = rules('granted.truth_tables'), stated('granted.truth_tables')
    assert len(names) > 50
    for n in names: assert rows(known[n].lhs) == rows(known[n].rhs), n


def test_a_wrong_truth_table_is_seen():
    state = parser.parse('gen copy : 1 -> 2\ngen del : 1 -> 0\ngen ite : 3 -> 1\ngen n.0 : 0 -> 1\ngen n.1 : 0 -> 1\nrule same : id * copy ; ite = del * id\n'
                         'rule bit : id * n.1 * n.0 ; ite = id\nrule first : copy * id * id ; id * sw * id ; ite * del = del * id * id ; id * del\n', os.path.join(HERE, 'x.chyp'))
    assert not state.errors, state.errors
    good = {n: rows(state.rules[n].lhs) == rows(state.rules[n].rhs) for n in ('same', 'bit', 'first')}
    assert good == {'same': True, 'bit': False, 'first': False}  # a wire that is not 0 need not be 1


# ------------------------------------------------------------ the exponents of the primes
def possible(rows):
    """is there an x >= 0 with r x >= 0 for all rows, and r x > 0 for those that ask it? Fourier and Motzkin: one variable goes at a time"""
    rows = {(r, more) for r, more in rows}
    n = len(next(iter(rows))[0])
    rows |= {(tuple(int(i == k) for i in range(n)), False) for k in range(n)}
    for k in range(n):
        up, down = [x for x in rows if x[0][k] > 0], [x for x in rows if x[0][k] < 0]
        rows = {x for x in rows if x[0][k] == 0} | {(tuple(-b[k] * u + a[k] * d for u, d in zip(a, b)), s or t) for a, s in up for b, t in down}
    return not any(more for _, more in rows)        # what is left says 0 >= 0 or 0 > 0


def exponents(g):
    """what a diagram does to the exponent of a prime, for all exponents at once: (which of two is less, each time it matters; the results as sums of the inputs)"""
    n, order, todo, ready = len(g.inputs()), [], list(g.edges()), set(g.inputs())
    while todo:
        e = next(e for e in todo if ready.issuperset(g.edge_data(e).s))
        todo.remove(e), order.append(g.edge_data(e)), ready.update(g.edge_data(e).t)
    ways = [((), {v: tuple(int(i == k) for i in range(n)) for k, v in enumerate(g.inputs())})]
    less = lambda a, b: tuple(y - x for x, y in zip(a, b))
    for d in order:
        new = []
        for said, val in ways:
            if d.value in ('copy', 'del'): new.append((said, {**val, **dict.fromkeys(d.t, val[d.s[0]])})); continue
            if d.value == 'one': new.append((said, {**val, d.t[0]: (0,) * n})); continue
            a, b = (val[v] for v in d.s)
            if d.value == 'product': new.append((said, {**val, d.t[0]: tuple(x + y for x, y in zip(a, b))}))
            elif d.value == 'over':
                assert not possible([*((s, False) for s in said), (less(a, b), True)]), 'over is only known where it leaves no rest'
                new.append((said, {**val, d.t[0]: less(b, a)}))
            else:
                assert d.value in ('gcd', 'lcm'), f'{d.value} is not about exponents'
                for low, high in ((a, b), (b, a)):
                    if possible([(s, False) for s in (*said, less(low, high))]): new.append(((*said, less(low, high)), {**val, d.t[0]: low if d.value == 'gcd' else high}))
        ways = new
    return [(said, [val[v] for v in g.outputs()]) for said, val in ways]


def same_exponents(rule):
    """do both sides give the same exponent, whatever those of the inputs are? This decides it"""
    for (said, xs), (too, ys) in itertools.product(exponents(rule.lhs), exponents(rule.rhs)):
        for x, y in zip(xs, ys):
            for a, b in ((x, y), (y, x)):
                if a != b and possible([*((s, False) for s in said + too), (tuple(q - p for p, q in zip(a, b)), True)]): return False
    return True


def test_common_divisors():
    known, names = rules('granted.exponents'), [n for n in stated('granted.exponents')]
    assert len(names) > 25
    for n in names: assert same_exponents(known[n]), n


def test_a_wrong_law_of_divisors_is_seen():
    state = parser.parse('gen copy : 1 -> 2\ngen del : 1 -> 0\ngen gcd : 2 -> 1\ngen lcm : 2 -> 1\ngen product : 2 -> 1\ngen one : 0 -> 1\ngen over : 2 -> 1\n'
                         'rule turn : lcm = sw ; lcm\nrule both : gcd * id ; lcm = id * lcm ; gcd\nrule square : copy * id ; product * id ; gcd = gcd\nrule some : gcd = id * del\n'
                         'rule rest : over = id * del\n', os.path.join(HERE, 'x.chyp'))
    assert not state.errors, state.errors
    assert [n for n in ('turn', 'both', 'square', 'some') if same_exponents(state.rules[n])] == ['turn']
    with pytest.raises(AssertionError): same_exponents(state.rules['rest'])


# ------------------------------------------------------------ polynomials
def multiplied_out(g):
    """the coefficients of what comes out, as a polynomial in the inputs: a product of them, as how often each stands in it -> how often"""
    n = len(g.inputs())
    unit = tuple([0] * n)

    def times(a, b):
        out = {}
        for (x, i), (y, j) in itertools.product(a.items(), b.items()):
            xy = tuple(map(sum, zip(x, y)))
            out[xy] = out.get(xy, 0) + i * j
        return out
    box = {'one': lambda: {unit: 1}, 'product': times, 'plus': lambda a, b: {x: a.get(x, 0) + b.get(x, 0) for x in {**a, **b}}}
    return value(g, [{tuple(int(i == k) for i in range(n)): 1} for k in range(n)], box, {})


def test_polynomials():
    known, names = rules('granted.polynomials'), stated('granted.polynomials')
    assert len(names) > 15
    for n in names: assert multiplied_out(known[n].lhs) == multiplied_out(known[n].rhs), n


def test_a_wrong_polynomial_is_seen():
    state = parser.parse('gen copy : 1 -> 2\ngen product : 2 -> 1\ngen plus : 2 -> 1\n'
                         'rule twice : copy ; plus = copy ; product\n', os.path.join(HERE, 'x.chyp'))
    assert not state.errors, state.errors
    assert multiplied_out(state.rules['twice'].lhs) != multiplied_out(state.rules['twice'].rhs)



def test_the_list_is_the_one_of_the_files():
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from granted import listed
    with open(os.path.join(HERE, 'granted', 'README.md')) as f:
        assert f.read() == listed(), 'run tools/granted.py'


def test_byssus_uses_no_granted_theorem():
    """what is only believed must never reach the optimizer, and what is granted here stays in the library"""
    byssus = pytest.importorskip('byssus')
    for folder, _, files in os.walk(os.path.dirname(byssus.__file__)):
        for f in files:
            if f.endswith(('.chyp', '.py')):
                with open(os.path.join(folder, f)) as text: assert not re.search(r'import (theorems\.)?granted\.', text.read()), f
