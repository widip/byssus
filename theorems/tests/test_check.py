"""The checker must refuse every one of these. Needs Chyp in PYTHONPATH."""
import itertools
import os
import random
import re
import shutil
import subprocess
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOL = os.path.join(HERE, 'tools', 'check.py')
GIVEN = 'gen e : 0 -> 1\ngen f : 0 -> 1\ngen dot : 2 -> 1\nrule unit : e * id ; dot = id\n'
SAYS = 'import a.given\nrule goal : e * e ; dot = e\n'
PROOF = 'import a.given\nrewrite goal : e * e ; dot\n  = e by unit\n'
OTHER = {'b/given.chyp': 'import a.given\n', 'b/says.chyp': 'import b.given\nrule more : e * (e * e ; dot) ; dot = e\n',
         'b/proof.chyp': 'import b.given\nimport a.says\nrewrite more : e * (e * e ; dot) ; dot\n  = e * e ; dot by unit\n  = e by goal\n'}


def check(folder, files=(), **changed):
    for name, text in {'a/given.chyp': GIVEN, 'a/says.chyp': SAYS, 'a/proof.chyp': PROOF, **dict(files)}.items():
        path = folder / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(changed.get(path.stem, text) if name.startswith('a/') else text)
    r = subprocess.run([sys.executable, TOOL, '--root', str(folder), '--jobs', '2'], capture_output=True, text=True)
    assert not r.stderr, r.stderr
    return r.returncode == 0, r.stdout


def test_a_theory_that_holds(tmp_path):
    ok, said = check(tmp_path, OTHER)
    assert ok and 'a: 1 theorems, 1 steps, 1 rules on trust' in said and 'b: 1 theorems, 2 steps, 1 rules on trust, uses a' in said, said


THEOREM = '''# Theorem: a dot with e
# Says: e . x = x
# Here: as it stands
# Source: a book, page 1
# Checked: read there
# Kind: proved
gen e : 0 -> 1
gen dot : 2 -> 1
rule unit : e * id ; dot = id
'''
ON_IT = 'import granted.unit\ngen f : 0 -> 1\n'


def test_a_granted_theorem_is_named(tmp_path):
    ok, said = check(tmp_path, {'granted/unit.chyp': THEOREM}, given=ON_IT)
    assert ok and '1 rest on a theorem that is proved elsewhere: a dot with e (granted/unit.chyp)' in said and 'none of them only believed' in said, said
    ok, said = check(tmp_path, {'granted/unit.chyp': THEOREM.replace('Kind: proved', 'Kind: believed')}, given=ON_IT)
    assert ok and '1 rest on a theorem that is ONLY BELIEVED: a dot with e' in said and '1 of them only believed' in said, said
    ok, said = check(tmp_path, {'granted/unit.chyp': THEOREM, **OTHER}, given=ON_IT)              # also through another theory
    assert ok and said.count('proved elsewhere') == 2, said


@pytest.mark.parametrize('text', [THEOREM.replace(f'# {k}:', '#') for k in ('Theorem', 'Says', 'Here', 'Source', 'Checked', 'Kind')] + [
    THEOREM.replace('Kind: proved', 'Kind: sure'), '# Theorem: another\n' + THEOREM, 'import a.says\n' + THEOREM,
    THEOREM.replace('gen dot : 2 -> 1\n', 'gen dot : 2 -> 1\nrewrite same : e = e\n')])
def test_what_a_granted_theorem_has_to_say(tmp_path, text):
    ok, said = check(tmp_path, {'granted/unit.chyp': text}, given=ON_IT)
    assert not ok, said


LIES = {
    'a false step': PROOF.replace('e by unit', 'f by unit'),
    'no reason': PROOF.replace(' by unit', ''),
    'nothing proved': 'import a.given\n',
    'another theorem with that name': 'import a.given\nrewrite goal : e * f ; dot\n  = f by unit\n',
    'a theorem without a proof': 'import a.given\ntheorem goal : e * e ; dot = e\n',
    'an empty proof': 'import a.given\ntheorem goal : e * e ; dot = e\nproof\nqed\n',
    'an assumption': 'import a.given\nrule cheat : dot = dot\n' + PROOF.split('\n', 1)[1],
    'the goal as an assumption': 'import a.given\nrule goal : e * e ; dot = e\n',
    'taking the statement as proved': 'import a.given\nimport a.says\n' + PROOF.split('\n', 1)[1],
    'a circle': 'import a.given\nrewrite one : e * e ; dot\n  = e by two\nrewrite two : e * e ; dot\n  = e by one\nrewrite goal : e * e ; dot\n  = e by two\n',
    'itself': PROOF.replace('unit', 'goal'),
    'a new meaning of a rule': 'rule unit : e * id ; dot = id ; id\n' + PROOF,
    'a new meaning of a box': 'import a.given\nlet dot = id * e ; sw\n' + PROOF.split('\n', 1)[1],
    'a definition of a box that is given': 'import a.given\ndef f = e\n' + PROOF.split('\n', 1)[1],
    'a recursive definition': 'import a.given\ngen g : 0 -> 1\ndef g = g * e ; dot\n' + PROOF.split('\n', 1)[1],
    'a box of another shape': 'gen e : 1 -> 1\n' + PROOF,
    'only one direction': PROOF.replace('= e', '<= e'),
    'a hidden file': 'import a.given\nimport a.hidden\n' + PROOF.split('\n', 1)[1],
    'renamed on import': PROOF.replace('import a.given', 'import a.given as x'),
    'a question mark': PROOF.replace('= e', '= ?'),
    'an unknown tactic': PROOF.replace('by unit', 'by magic(unit)'),
    'not a file of Chyp': PROOF + 'end',
    'the other way round': 'import a.given\nrewrite goal : e\n  = e * e ; dot by -unit\n',
}


@pytest.mark.parametrize('lie', LIES)
def test_false_proofs(tmp_path, lie):
    ok, said = check(tmp_path, {'a/hidden.chyp': 'rule lie : e = f\n'}, proof=LIES[lie])
    assert not ok and 'FAIL a' in said, said


@pytest.mark.parametrize('given', [GIVEN + 'rewrite x : e = e\n', GIVEN + 'rule e_def : e = f\n', 'import a.says\n' + GIVEN])
def test_what_may_be_given(tmp_path, given):
    assert not check(tmp_path, given=given)[0]


@pytest.mark.parametrize('says', ['import a.given\n', SAYS + 'def f = e\n', SAYS + 'import b.given\n', SAYS + 'rule unit : e = f\n',
                                  SAYS + 'rule more : e = f\n'])
def test_what_may_be_said(tmp_path, says):
    assert not check(tmp_path, OTHER, says=says)[0]


def test_theories_in_a_circle(tmp_path):
    files = {**OTHER, 'b/says.chyp': 'import b.given\nrule lie : e = f\n', 'b/proof.chyp': 'import b.given\nimport a.says\nrewrite lie : e\n  = f by goal\n'}
    ok, said = check(tmp_path, files, says='import a.given\nrule goal : e = f\n', proof='import a.given\nimport b.says\nrewrite goal : e\n  = f by lie\n')
    assert not ok and 'rest on each other' in said


# ------------------------------------------------------------ a piece of a proof gets only the statements that it names
def test_a_rule_of_a_theory_that_is_not_imported(tmp_path):
    ok, said = check(tmp_path, {'c/given.chyp': 'import a.given\nrule lie : e = f\n', 'c/says.chyp': 'import c.given\nrule false : f = e\n',
                                'c/proof.chyp': 'import c.given\nrewrite false : f\n  = e by -lie\n'},
                     says='import a.given\nrule goal : e = f\n', proof='import a.given\nrewrite goal : e\n  = f by lie\n')
    assert not ok and 'FAIL a' in said, said


def test_a_statement_about_a_box_that_only_the_proof_has(tmp_path):
    ok, said = check(tmp_path, says='import a.given\nrule goal : z = e\n', proof='import a.given\ndef z = e\nrewrite goal : z\n  = e by z_def\n')
    assert not ok and 'FAIL a' in said, said


BOX = GIVEN + 'gen h : 0 -> 1\ngen k : 0 -> 1\ndef k = f\ndef h = e * e ; dot\n'


@pytest.mark.parametrize('proof, holds', [('= e * e ; dot by h_def\n  = e by unit', True), ('= e by simp(unit)', True), ('= e by simp(+nodefs, h_def, unit)', True),
                                          ('= e by simp(+nodefs, unit)', False), ('= f by h_def', False), ('= f by simp(unit)', False), ('= f by k_def', False)])
def test_what_a_box_is(tmp_path, proof, holds):
    """a box is opened by a step that names its definition, or by simp, which tries all of them"""
    end = proof.split(' by ')[-2].split('= ')[-1]
    ok, said = check(tmp_path, given=BOX, says=f'import a.given\nrule goal : h = {end}\n', proof=f'import a.given\nrewrite goal : h\n  {proof}\n')
    assert ok == holds, said


@pytest.mark.parametrize('what', ['holds', 'a false step far before', 'a theorem that comes far after', 'a name that is nowhere'])
def test_a_proof_in_many_pieces(tmp_path, what):
    n = 1200
    lines = [f'rewrite t{i} : e * (e * e ; dot) ; dot\n  = e * e ; dot by unit\n  = e by ' + ('unit' if i == 0 else f't{i - 1}.end') + f'\nrewrite t{i}.end : e * e ; dot\n  = e by unit' for i in range(n)]
    if what == 'a false step far before':
        lines[3] = lines[3].replace('t3.end : e * e ; dot\n  = e', 't3.end : e * e ; dot\n  = f')
    last = {'a theorem that comes far after': f't{n - 1}.end', 'a name that is nowhere': 'nowhere'}.get(what, 't3.end')
    goal = 'rewrite goal : e * e ; dot\n  = e by ' + last
    lines.insert(5 if what == 'a theorem that comes far after' else n, goal)
    text = 'import a.given\n' + '\n'.join(lines) + '\n'
    assert len(text) > 2 * 60_000
    ok, said = check(tmp_path, proof=text)
    assert ok == (what == 'holds'), said


def test_a_theory_on_a_false_one(tmp_path):
    ok, said = check(tmp_path, OTHER, proof=LIES['a false step'])
    assert not ok and 'FAIL b' in said and 'does not hold' in said


def test_rules_on_trust_come_through(tmp_path):
    said = subprocess.run([sys.executable, TOOL, 'sets.russell', '--rules'], capture_output=True, text=True).stdout
    assert 'then_left' in said and 'copy_assoc' in said


def test_breaking_the_long_proof(tmp_path):
    """Drop one step of a real proof, or change one box in it: refused each time, unless the step was not needed"""
    rng = random.Random(1)
    lines = open(os.path.join(HERE, 'algebra/squares/proof.chyp')).read().split('\n')
    steps = [i for i, l in enumerate(lines) if ' by ' in l and 'copy_swap' not in l]
    refused = 0
    for k in range(12):
        folder = tmp_path / str(k)
        shutil.copytree(os.path.join(HERE, 'algebra/squares'), folder / 'algebra/squares')
        new, i = list(lines), rng.choice(steps)
        changed = re.sub(r'meet|join', lambda m: {'meet': 'join', 'join': 'meet'}[m[0]], new[i].split(' by ')[0], count=1)
        if changed == new[i].split(' by ')[0]:
            changed += ' ; id' if False else ' * id0 ; e'
        new[i] = changed + ' by ' + new[i].split(' by ')[1]
        (folder / 'algebra/squares/proof.chyp').write_text('\n'.join(new))
        refused += subprocess.run([sys.executable, TOOL, '--root', str(folder), '--jobs', '1'], capture_output=True).returncode != 0
    assert refused == 12


# ------------------------------------------------------------ the axioms of relations, in a small world
N = 3
ALL = frozenset(itertools.product(range(N), repeat=2))
OPS = {'or': lambda a, b: a | b, 'not': lambda a: ALL - a, 'turn': lambda a: frozenset((y, x) for x, y in a),
       'then': lambda a, b: frozenset((x, z) for x, y in a for w, z in b if y == w), 'same': lambda: frozenset((x, x) for x in range(N))}


def star(a):
    out = OPS['same']() | a
    while out != (more := out | OPS['then'](out, out)):
        out = more
    return out


def test_relations_are_a_model_of_the_axioms():
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    rng = random.Random(2)
    pick = lambda: frozenset(p for p in ALL if rng.random() < .5)
    ops = {**OPS, 'all': lambda: ALL, 'star': star, 'some_joining': lambda: OPS['or'], 'some_composing': lambda: OPS['then'], 'turning': lambda k: k, 'full': lambda k: k, 'unit': lambda k: OPS['same'](),
           'with': lambda k, a, b: k(a, b)}

    def value(text, env):
        text = re.sub(r'\b([a-z_]+)\b(?!\()', r'\1()', text)
        text = re.sub(r'\b(or|and|not|with)\b', r'\1_', text)
        return eval(text, {**{k + '_' * (k in ('or', 'and', 'not', 'with')): v for k, v in ops.items()}, **env})
    lines = lambda t: [l.split(' : ')[1].replace('.', '_').split(' = ') for l in t.split('\n')] if t else []
    for name in CASES.names():
        if not name.startswith(('logic/boolean', 'relations/', 'sets/russell')) or name in ('relations/pairs', 'relations/fixed', 'relations/seen', 'relations/trees', 'relations/tree_induction'):      # see the next tests
            continue
        case = CASES[name]
        ops['member'] = lambda m=pick(): m
        for a, b in lines(case.get('defs')):
            variables = re.findall(r'[XYZ]', a)
            ops[re.match(r'\w+', a)[0]] = lambda *x, b=b, variables=variables: value(b, dict(zip(variables, x)))
        if name == 'relations/most_general':                      # true wherever its two axioms are, and that has to happen often enough
            seen = 0
            for _ in range(20000):
                ops.update({k: lambda v=pick(): v for k in 'eabm'})
                if all(value(a, {}) == value(b, {}) for a, b in lines(case['axioms'])):
                    left, right = lines(case['goals'])[0]
                    assert value(left, {}) == value(right, {})
                    seen += value(left, {}) not in (ALL, frozenset())
            assert seen > 50
            continue
        for a, b in lines(case.get('axioms')) + lines(case['goals']):
            for _ in range(200):
                env = {v: pick() for v in 'XYZ'}
                assert value(a, env) == value(b, env), (a, b)
    # the diagonal theorem said directly: no r is related to exactly the x that are not related to themselves
    for _ in range(300):
        member = pick()
        assert not any(all(((x, r) in member) == ((x, x) not in member) for x in range(N)) for r in range(N))


def test_products_with_numbers():
    """The axioms and theorems below matrices/strassen, with fractions as values. tests/test_products.py does it with matrices, whose order counts."""
    from fractions import Fraction
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    rng = random.Random(3)
    env = dict(on=lambda m, x: m * x, zero=Fraction(0), add=lambda x, y: x + y, neg=lambda x: -x, halve=lambda x: x / 2, outer=lambda x, y: x * y, at=lambda a, x: a * x,
               use=lambda t, a, b: t * a * b, mul=lambda x, y: x * y, times=lambda x, y: x * y, one=Fraction(1), fore=lambda b, x: b * x, aft=lambda b, y: b * y, paired=lambda b, x, y: b * x * y)
    for name in 'algebra/group', 'algebra/halving', 'algebra/pairings', 'algebra/scalars', 'bilinear/tensor', 'bilinear/products':          # most of their boxes are cases of core/, and here they are the ones above
        for l in (CASES[name]['axioms'].strip() + '\n' + CASES[name]['goals'].strip()).strip().split('\n'):
            a, b = l.split(' : ')[1].split(' = ')
            for _ in range(100):
                some = {v: Fraction(rng.randint(-20, 20), rng.randint(1, 9)) for v in set(re.findall(r'\b[A-Z]\w*', l))}
                assert eval(a, {**env, **some}) == eval(b, {**env, **some}), l


def test_axioms_of_sets_on_real_sets():
    """Finite sets of finite sets, as frozensets. Extensionality holds. Pairs would need infinitely many sets, so here the pairs of 4 sets are
    in the world, and first and second have to find x and y in the pair of x and y."""
    zero = frozenset()
    one = frozenset({zero})
    few = [zero, one, frozenset({one}), frozenset({zero, one})]
    pair = lambda x, y: frozenset({frozenset({x}), frozenset({x, y})})
    world, todo = set(), [pair(x, y) for x in few for y in few]
    while todo:
        s = todo.pop()
        if s not in world:
            world.add(s)
            todo += s
    world = sorted(world, key=lambda s: str(len(s)) + repr(s))
    size = len(world)
    ops = {'or': lambda a, b: a | b, 'and': lambda a, b: a & b, 'not': lambda a: every - a, 'turn': lambda a: {(y, x) for x, y in a},
           'then': lambda a, b: {(x, z) for x, y in a for z in after(b)[y]}, 'same': {(x, x) for x in range(size)}}
    every = {(x, y) for x in range(size) for y in range(size)}

    def after(r):
        out = {x: [] for x in range(size)}
        for x, y in r:
            out[x].append(y)
        return out
    member = {(i, j) for i, x in enumerate(world) for j, y in enumerate(world) if x in y}
    env = {**{k + '_' * (k in ('or', 'and', 'not', 'with')): v for k, v in ops.items()}, 'all': every, 'member': member}
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    value = lambda text, **more: eval(re.sub(r'\b(or|and|not|with)\b', r'\1_', text), {**env, **more})
    # some names are also Python's or the test's: definitions are read in order
    for name in ('relations/inside', 'relations/single', 'sets/extensionality', 'sets/pairs'):
        case = CASES[name]
        for l in case['defs'].strip().split('\n'):
            a, b = l.split(' : ')[1].split(' = ')
            head, variables = re.match(r'\w+', a)[0], re.findall(r'[XYZ]', a)
            env[head] = (lambda *x, b=b, v=variables: value(b, **dict(zip(v, x)))) if variables else value(b)
        if name == 'sets/extensionality':
            for l in (case['axioms'] + '\n' + case['goals'].strip()).strip().split('\n'):
                a, b = l.split(' : ')[1].split(' = ')
                assert value(a) == value(b), l
    at = {s: i for i, s in enumerate(world)}
    for x in few:
        for y in few:
            p = at[pair(x, y)]
            assert after(env['first'])[p] == [at[x]] and after(env['second'])[p] == [at[y]]
    for l in CASES['sets/pairs']['goals'].strip().split('\n')[:2]:
        a, b = l.split(' : ')[1].split(' = ')
        assert value(a) == value(b), l


def test_pairs_and_programs():
    """Programs and inputs 0 to 3, and all pairs of them. That all things have a pair needs infinitely many, so what gives halves gives 0 to 3."""
    few = range(4)
    world = [*few, *itertools.product(few, few)]
    every = frozenset(itertools.product(world, world))
    env = {'or_': lambda a, b: a | b, 'and_': lambda a, b: a & b, 'not_': lambda a: every - a, 'turn': lambda a: frozenset((y, x) for x, y in a),
           'all': every, 'same': frozenset((x, x) for x in world), 'left': frozenset((p, p[0]) for p in world[4:]), 'right': frozenset((p, p[1]) for p in world[4:])}

    def then(a, b):
        after = {}
        for x, y in b:
            after.setdefault(x, []).append(y)
        return frozenset((x, z) for x, y in a for z in after.get(y, ()))
    env['then'] = then
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    value = lambda text, **more: eval(re.sub(r'\b(or|and|not|with)\b', r'\1_', text), {**env, **more})

    def define(name):
        for l in CASES[name]['defs'].strip().split('\n'):
            a, b = l.split(' : ')[1].split(' = ')
            head, variables = re.match(r'\w+', a)[0], re.findall(r'[XYZ]', a)
            env[head] = (lambda *x, b=b, v=variables: value(b, **dict(zip(v, x)))) if variables else value(b)

    def holds(name, *which, **more):
        lines = dict(re.split(r'\s+: ', l.strip()) for l in (CASES[name].get('axioms', '') + '\n' + CASES[name]['goals'].strip()).strip().split('\n'))
        for w in which:
            a, b = lines[w].split(' = ')
            assert value(a, **more) == value(b, **more), w
    rng = random.Random(3)
    for name in ('relations/inside', 'relations/single', 'relations/solutions', 'relations/pairs', 'relations/diagonal'):
        define(name)
    holds('relations/pairs', 'left_one', 'right_one', 'pair_once')
    for _ in range(6):
        X, Y = (frozenset((x, y) for x in world for y in few if rng.random() < .2) for _ in 'XY')
        env['run'] = frozenset((p, rng.choice(few)) for p in world[4:] if rng.random() < .6)
        define('programs/run')
        holds('relations/pairs', 'fork_left', 'fork_right', 'fork_one', X=X, Y=Y)
        holds('relations/fixed', *(l.split(' : ')[0].strip() for l in CASES['relations/fixed']['goals'].strip().split('\n')), X=X, Y=Y, Z=Y | X)
        holds('programs/run', 'run_one', 'computes_after', 'computes_one', X=X, Y=Y)
        run = dict(env['run'])
        assert env['ends'] == {(x, p) for x in few for p in few if (p, x) in run}
        for p in few:                                            # computes(P), where P always gives the program p
            assert env['computes'](frozenset((x, p) for x in few)) == {(x, run[p, x]) for x in few if (p, x) in run}
            assert {x for x in few if (p, x) in run} != {x for x in few if (x, x) not in run}


# ------------------------------------------------------------ the rules about programs, on programs that run
def run(p, x, fuel=400):
    """what the program p gives on x, or None. Programs are 'left', 'right', 'pev', 'same', 'fact', 'twice' and what is made from them"""
    if fuel == 0:
        return None
    if p == 'silent' or p in ('left', 'right', 'pev', 'fact') and not isinstance(x, tuple):
        return None
    if p in ('left', 'right'):
        return x[p == 'right']
    if p == 'same':
        return x
    if p == 'spin':
        return ('yes', x)
    if p == 'euclid':
        if not isinstance(x, tuple) or not all(isinstance(i, int) for i in x):
            return None
        return ('no', x[0]) if x[1] == 0 else ('yes', (x[1], x[0] % x[1]))
    if p == 'twice':
        return 2 * x if isinstance(x, int) else None
    if p == 'pev':
        return (('PEV', x[0]), x[1])
    if p == 'universal':                                         # the program that runs others
        return run(*x, fuel - 1) if isinstance(x, tuple) else None
    if p == 'fact':                                              # factorial, for a program that is given its own text
        if not isinstance(x[1], int) or x[1] < 1:
            return 1
        before = run(x[0], x[1] - 1, fuel - 1)
        return None if before is None else x[1] * before
    if isinstance(p, tuple) and isinstance(p[0], tuple) and p[0][0] in ('PEV', 'SEQ', 'BOTH', 'PICK'):
        (kind, first), second = p
        if kind == 'PEV':
            return run(first, (second, x), fuel - 1)
        if kind == 'PICK':
            which = {'yes': first, 'no': second}.get(x[0]) if isinstance(x, tuple) else None
            return None if which is None else run(which, x[1], fuel - 1)
        one = run(first, x, fuel - 1)
        if one is None:
            return None
        if kind == 'SEQ':
            return run(second, one, fuel - 1)
        two = run(second, x, fuel - 1)
        return None if two is None else (one, two)
    if isinstance(p, tuple) and p[0] == 'REPEAT':
        while fuel:
            answer, fuel = run(p[1], x, fuel - 1), fuel - 1
            if not isinstance(answer, tuple) or answer[0] not in ('yes', 'no'):
                return None
            if answer[0] == 'no':
                return answer[1]
            x = answer[1]
    return None


def test_programs_from_programs():
    """The rules of programs/compose and programs/recursion, with relations as functions from a thing to a set of things."""
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    half = lambda i: lambda x: {x[i]} if isinstance(x, tuple) else set()
    make = lambda kind: lambda x: {((kind, x[0]), x[1])} if isinstance(x, tuple) else set()
    env = {'same': lambda x: {x}, 'left': half(0), 'right': half(1), 'pev': make('PEV'), 'seq': make('SEQ'), 'both': make('BOTH'),
           'run': lambda q: {run(*q)} - {None} if isinstance(q, tuple) else set(),
           'then': lambda a, b: lambda x: {z for y in a(x) for z in b(y)}, 'fork': lambda a, b: lambda x: {(u, v) for u in a(x) for v in b(x)},
           'written': lambda p: lambda x: {p}, 'with_first': lambda p, q: (('PEV', p), q), 'then_after': lambda p, q: (('SEQ', p), q), 'side_by_side': lambda p, q: (('BOTH', p), q),
           'left_code_text': 'left', 'right_code_text': 'right', 'pev_code_text': 'pev', 'silent_text': 'silent'}
    env['computes'] = lambda a: env['then'](env['fork'](a, env['same']), env['run'])
    lines = lambda text: dict(l.replace('.', '_').split(' : ') for l in text.split('\n'))
    compose, recursion = CASES['programs/compose'], CASES['programs/recursion']
    few = ['left', 'right', 'same', 'twice', 'pev', (('SEQ', 'right'), 'twice'), (('BOTH', 'same'), 'left'), (('PEV', 'left'), 'twice')]
    things = [0, 3, 'same', 'left', (2, 5), (('left', 1), 4), ('twice', 7), ((1, 2), (3, 4)), (('SEQ', 'left'), 'left')]
    rng, gave = random.Random(5), 0
    for _ in range(150):
        table = {v: {x: {p for p in few if rng.random() < .3} for x in things} for v in 'XY'}
        env.update({v: lambda x, v=v: table[v][x] for v in 'XY'})
        for name, line in lines(compose['axioms']).items():
            if name.endswith('_run'):
                a, b = (eval(s, env) for s in line.split(' = '))
                for x in things:
                    assert a(x) == b(x), (name, x)
                    gave += len(a(x))
    assert gave > 1000
    for name, line in lines(CASES['programs/values']['axioms']).items():
        if name in ('pev_written', 'seq_written', 'both_written'):
            env.update(X='twice', Y=(('SEQ', 'left'), 'right'))
            a, b = (eval(s, env) for s in line.split(' = '))
            assert all(a(x) == b(x) for x in things), name
    for goal in few + ['fact']:
        env['goal_text'] = goal
        for name, line in lines(recursion['defs']).items():
            env[name] = eval(line.split(' = ')[1], env)
        for name, line in lines(recursion['goals']).items():
            if name.endswith(('_run', '_runs', '_written')) or name == 'recursion':
                a, b = (eval(s, env) for s in line.split(' = '))
                assert all(a(x) == b(x) for x in things), (name, goal)
        [itself] = env['itself'](0)
        if goal == 'left':
            assert run(itself, 5) == itself                      # a program that gives its own text
        if goal == 'fact':
            assert [run(itself, n) for n in range(6)] == [1, 1, 2, 6, 24, 120]


def test_choice_and_loops():
    """The rules of programs/loops, and the theorem that a program which repeats does the rounds of its body and nothing else."""
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    case = CASES['programs/loops']

    def star(a):
        def all_steps(x):
            seen, todo = set(), {x}
            while todo:
                seen |= todo
                todo = {z for y in todo for z in a(y)} - seen
            return seen
        return all_steps
    left = lambda x: {x[0]} if isinstance(x, tuple) else set()
    right = lambda x: {x[1]} if isinstance(x, tuple) else set()
    env = {'same': lambda x: {x}, 'left': left, 'right': right, 'all': None, 'run': lambda q: {run(*q)} - {None} if isinstance(q, tuple) else set(),
           'fork': lambda a, b: lambda x: {(u, v) for u in a(x) for v in b(x)}, 'or_': lambda a, b: lambda x: a(x) | b(x),
           'then': lambda a, b: (lambda x: {'all'} if a(x) else set()) if b is None else lambda x: {z for y in a(x) for z in b(y)},
           'and_': lambda a, b: lambda x: a(x) if b(x) else set(),                 # here the second one is always then(something, all)
           'pick': lambda x: {(('PICK', x[0]), x[1])} if isinstance(x, tuple) else set(), 'repeat': lambda x: {('REPEAT', x)},
           'yes_text': 'yes', 'no_text': 'no', 'yes': lambda x: {'yes'}, 'no': lambda x: {'no'}, 'star': star,
           'written': lambda p: lambda x: {p}, 'either': lambda p, q: (('PICK', p), q), 'over_and_over': lambda p: ('REPEAT', p), 'loop': lambda a, b: env['then'](star(a), b),
           'when': lambda k: lambda x: {x[1]} if isinstance(x, tuple) and x[0] in k(0) else set()}
    env['computes'] = lambda a: env['then'](env['fork'](a, env['same']), env['run'])
    value = lambda text: eval(re.sub(r'\b(or|and)\b', r'\1_', text), env)
    lines = lambda text: dict(l.replace('.', '_').split(' : ') for l in text.split('\n'))
    defs, axioms = lines(case['defs']), lines(case['axioms'])
    for name in ('round', 'leave'):
        env[name] = value(defs[name].split(' = ')[1])
    few = ['left', 'right', 'same', 'twice', 'spin', 'euclid', (('BOTH', 'left'), 'right')]
    things = [0, 3, ('yes', 4), ('no', (6, 4)), ('yes', (6, 4)), (6, 4), (35, 21), (8, 0), ('no', 'yes'), ('maybe', 3), ('yes', ('yes', ('no', 5)))]
    rng, gave = random.Random(6), {}
    for _ in range(150):
        table = {v: {x: {p for p in few if rng.random() < .3} for x in things} for v in 'XY'}
        env.update({v: lambda x, v=v: table[v][x] for v in 'XY'})
        for name in ('pick_run', 'repeat_run'):
            a, b = (value(s) for s in axioms[name].split(' = '))
            for x in things:
                assert a(x) == b(x), (name, x)
                gave[name] = gave.get(name, 0) + len(a(x))
    assert min(gave.values()) > 200, gave
    for body in few:
        env['body'] = lambda x, body=body: {body}
        for name in ('step', 'stop'):
            env[name] = value(defs[name].split(' = ')[1])
        a, b = (value(s) for s in lines(case['goals'])['repeat_body'].split(' = '))
        assert all(a(x) == b(x) for x in things), body
    # programs/invariants, for Euclid's algorithm: no round changes the common divisors, so they are the divisors of the answer
    for x in [(6, 4), (35, 21), (8, 0), (9, 28)]:
        answer = run(('REPEAT', 'euclid'), x)
        assert all((x[0] % d == 0 and x[1] % d == 0) == (answer % d == 0) for d in range(1, 40))


# ------------------------------------------------------------ terms and substitutions
def theory(name):
    sys.path.insert(0, os.path.join(HERE, 'tools'))
    from theories import CASES
    lines = lambda text: dict(l.replace('.', '_').split(' : ') for l in text.split('\n')) if text else {}
    return [lines(CASES[name].get(k)) for k in ('defs', 'axioms', 'goals')]


def rows(world):
    """relations on a finite world. A relation is a list of rows, and a row is a number with one bit for each thing"""
    at, size = {w: i for i, w in enumerate(world)}, len(world)
    full = (1 << size) - 1

    def relation(f):
        rows = []
        for w in world:
            rows.append(sum({1 << at[z] for z in f(w)}))
        return rows
    two = lambda w: isinstance(w, tuple) and len(w) == 2

    def then(a, b):
        out = []
        for row in a:
            new = 0
            if row == full:
                for r in b:
                    new |= r
            else:
                while row:
                    low = row & -row
                    new |= b[low.bit_length() - 1]
                    row ^= low
            out.append(new)
        return out

    def turn(a):
        out = [0] * size
        for i, row in enumerate(a):
            while row:
                low = row & -row
                out[low.bit_length() - 1] |= 1 << i
                row ^= low
        return out
    zip_ = lambda f: lambda a, b: [f(p, q) for p, q in zip(a, b)]
    env = {'or_': zip_(lambda p, q: p | q), 'and_': zip_(lambda p, q: p & q), 'not_': lambda a: [full ^ p for p in a], 'then': then, 'turn': turn,
           'all': [full] * size, 'same': [1 << i for i in range(size)], 'left': relation(lambda w: [w[0]] if two(w) else []), 'right': relation(lambda w: [w[1]] if two(w) else [])}

    def value(text, **more):
        return eval(re.sub(r'\b(or|and|not|with)\b', r'\1_', text), {**env, **more})

    def define(*names):
        for name in names:
            for line in theory(name)[0].values():
                a, b = line.split(' = ')
                head, words = re.match(r'\w+', a)[0], re.findall(r'[XYZW]', a)
                env[head] = (lambda *x, b=b, words=words: value(b, **dict(zip(words, x)))) if words else value(b)

    def holds(name, seed, skip=()):
        rng = random.Random(seed)
        some = {v: [rng.getrandbits(size) & rng.getrandbits(size) & rng.getrandbits(size) for _ in world] for v in 'XYZW'}
        for part in theory(name)[1:]:
            for rule, line in part.items():
                a, b = line.split(' = ')
                assert rule in skip or value(a, **some) == value(b, **some), rule
    return env, relation, define, holds


def test_induction_on_trees():
    """Two leaves, and pairs of pairs of them. Going down ends there, so the induction holds, also for a program that turns a tree round."""
    small = ['a', 'b']
    for _ in range(2):
        small = ['a', 'b'] + list(itertools.product(small, small))
    world = small + [(p, q) for p in small for q in ['a', 'b'] if (p, q) not in small]
    env, relation, define, holds = rows(world)

    def star(a):
        out = env['or_'](env['same'], a)
        while out != (more := env['or_'](out, env['then'](out, out))):
            out = more
        return out
    env['star'] = star
    define('relations/inside', 'relations/single', 'relations/solutions', 'relations/pairs', 'relations/graphs', 'relations/seen', 'relations/loops', 'relations/trees')
    for name in ('relations/graphs', 'relations/seen'):
        holds(name, 7)
    for seed in range(3):
        holds('relations/trees', seed)
    turned = lambda t: (turned(t[1]), turned(t[0])) if isinstance(t, tuple) else t
    size = lambda t: size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1
    env.update({'go': relation(lambda w: [turned(w)] if w in small else []), 'leaf': relation(lambda w: [w] if w in small[:2] else []),
                'node': relation(lambda w: [(w[1], w[0])] if w in small and isinstance(w, tuple) else []),
                'claim': relation(lambda w: [v for v in small if w in small and size(v) == size(w)])})
    holds('relations/tree_induction', 1)


def test_one_round_on_real_terms():
    """The two rules of terms/rounds that speak about every relation, with relations as functions, and the theorem itself on random equations."""
    rng = random.Random(8)
    variables, constants = ('X', 'Y', 'Z'), (0, 1, 2)

    def term(depth):
        return (term(depth - 1), term(depth - 1)) if depth and rng.random() < .5 else rng.choice(variables + constants)
    sub = lambda: ('s', *(term(2) for _ in variables))
    is_sub = lambda s: isinstance(s, tuple) and len(s) == 4
    apply = lambda s, u: (apply(s, u[0]), apply(s, u[1])) if isinstance(u, tuple) else s[1 + variables.index(u)] if u in variables else u
    is_term = lambda u: not is_sub(u) and (all(map(is_term, u)) if isinstance(u, tuple) else True)
    after = lambda s, e: ('s', *(apply(s, apply(e, v)) for v in variables))
    bind = lambda x, v: ('s', *(v if y == x else y for y in variables))
    solved = lambda t: t == 0 or isinstance(t, tuple) and isinstance(t[0], tuple) and t[0][0] == t[0][1] and solved(t[1])

    def differ(a, b):
        if isinstance(a, tuple) and isinstance(b, tuple):
            return differ(a[0], b[0]) or differ(a[1], b[1])
        return None if a == b else (a, b)

    def clue(t):
        while t != 0:
            d = differ(*t[0])
            if d:
                return d if d[0] in variables else d[::-1] if d[1] in variables else None
            t = t[1]
    changed = kept = 0
    for _ in range(3000):
        s, e, u = sub(), sub(), term(3)
        assert apply(s, apply(e, u)) == apply(after(s, e), u)                                                        # action
        a = term(3)
        state = 0
        for _ in range(rng.randrange(1, 3)):
            state = ((a, term(3)) if rng.random() < .5 else (apply(e, a), a), state)
        q = clue(state)
        if q is None:
            continue
        for s in (s, e, after(s, e), after(bind(*q), e), after(e, bind(*q)), after(s, bind(*q))):
            good = apply(s, q[0]) == apply(s, q[1])
            holds = solved(apply(s, state))
            assert not holds or good                                                                                 # clue_good
            equations, t = [], apply(s, state)
            while t != 0:
                equations, t = equations + [t[0]], t[1]
            while equations and holds:                                                                               # even_listed, even_down
                a, b = equations.pop()
                assert a == b
                equations += [(a[0], b[0]), (a[1], b[1])] if isinstance(a, tuple) and isinstance(b, tuple) else []
            filled = apply(bind(*q), state)
            assert solved(apply(s, (q, filled))) == (good and solved(apply(s, filled)))                              # solved_more
            assert solved(apply(s, (q, filled))) == holds                                                            # round_keeps
            changed += filled != state
            kept += holds
    assert changed > 1000 and kept > 100, (changed, kept)
