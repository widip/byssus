"""written.py and finish.py: from a program that the supercompiler made to the text of a chyp file, in both languages."""
import random

import pytest

from byssus.backed import as_list, backend, items
from byssus.diagram import Unsupported
from byssus.export import exported, giving
from byssus.files import add_prelude
from byssus.loader import PRIMS, load
from byssus.runtime import Runtime, deeply
from byssus.specialize import specialize, with_supercompiler
from byssus.values import Name


@pytest.fixture(autouse=True)
def compared():
    with backend('both'):
        yield


def D(n):
    return 'D', n


def S(v):
    return 'S', v


def P(a, b):
    return 'P', (a, b)


def program(entry, *functions):
    """entry and functions: (input, steps in the order that they run, result). Each has variables of its own in the end."""
    def moved(x, by):
        if x[0] == 'D':
            return D(x[1] + by)
        if x[0] == 'P':
            return P(moved(x[1][0], by), moved(x[1][1], by))
        return x

    def block(steps, result, by):
        return as_list((k + by, step(rhs, by)) for k, rhs in reversed(steps)), moved(result, by)

    def step(rhs, by):
        tag, arg = rhs
        if tag == 'if':
            test, ((yes, a), ((no, b), (codes, x))) = arg
            return tag, (moved(test, by), (block(yes, a, by), (block(no, b, by), (codes, moved(x, by)))))
        return tag, (arg[0], moved(arg[1], by))

    def whole(f, by):
        return moved(f[0], by), block(f[1], f[2], by)
    return 'rec', (as_list((('f', i), whole(f, 1000 * i + 1000)) for i, f in enumerate(functions)), whole(entry, 0))


def op(k, which, x):
    return k, ('op', (which, x))


def call(k, n, x):
    return k, ('call', (('f', n), x))


def choice(k, test, yes, no, codes=((('id', 0), ('id', 0)), S(0))):
    return k, ('if', (test, (yes, (no, codes))))


def read(tmp_path, module):
    """The text, read as any other chyp file."""
    add_prelude(str(tmp_path), 'run')
    add_prelude(str(tmp_path), 'bits')
    path = tmp_path / 'made.chyp'
    path.write_text(module.text('a test'))
    prog = load(str(path))
    assert not prog.errors, (prog.errors, path.read_text())
    return Runtime(prog)


def same(tmp_path, prog, inputs, drop=False):
    """What the text gives, against what the diagrams mean: `right` below follows the program step by step."""
    module = exported(prog, 'm', ('call', 'x', D(0)), drop)
    rt = read(tmp_path, module)
    functions = {key[1]: f for key, f in items(prog[1][0])}

    def value(x, env):
        return x[1] if x[0] == 'S' else env[x[1]] if x[0] == 'D' else (value(x[1][0], env), value(x[1][1], env))

    def bind(ps, v, env):
        if ps[0] == 'D':
            env[ps[1]] = v
        elif ps[0] == 'P':
            bind(ps[1][0], v[0], env)
            bind(ps[1][1], v[1], env)
        return env

    def block(b, env):
        for k, (tag, arg) in reversed(items(b[0])):
            if tag == 'if':
                env[k] = block(arg[1][0] if value(arg[0], env) else arg[1][1][0], dict(env))
            elif tag == 'call':
                ps, body = functions[arg[0][1]]
                env[k] = block(body, bind(ps, value(arg[1], env), {}))
            else:
                x = value(arg[1], env)
                env[k] = {'fst': lambda: x[0], 'snd': lambda: x[1], 'pairp': lambda: int(isinstance(x, tuple)), 'add': lambda: x[0] + x[1],
                          'mul': lambda: x[0] * x[1], 'sub': lambda: x[0] - x[1], 'lt': lambda: int(x[0] < x[1]),
                          'ite': lambda: x[1][0] if x[0] else x[1][1]}[arg[0]]()
        return value(b[1], env)
    ps, body = prog[1][1]
    for x in inputs:
        env = bind(ps, x, {})
        assert rt.call('m', [env[k] for k in variables(ps)]) == block(body, env), x
    return module


def test_a_known_answer(tmp_path):
    for v in (0, 7, 10 ** 30, 'word', ('word', (3, 0)), ((1, 2), (3, 'b')), ('mcall', Name('m'))):          # `m` names itself, so `mcall`
        rt = read(tmp_path, giving(v, 'm'))
        assert rt.call('m', [5]) == v
    assert giving(7, 'm').text('').startswith('import lib.run\n')
    assert giving(7, 'm').text('two\n\nlines').startswith('# two\n#\n# lines\nimport lib.run\n')


def test_the_order_of_what_goes_in(tmp_path):
    """Inputs crossed, used often, once and never."""
    x = P(D(0), P(D(1), D(2)))
    steps = [op(3, 'sub', P(D(2), D(0))), op(4, 'mul', P(D(3), D(3))), op(5, 'add', P(D(4), D(0)))]
    m = same(tmp_path, program((D(9), [op(0, 'fst', D(9)), op(8, 'snd', D(9)), op(1, 'fst', D(8)), op(2, 'snd', D(8)), *steps], P(D(5), P(D(2), D(4))))),
                [(3, (4, 9)), (1, (1, 1)), (8, (0, 2))])
    assert m.functions[0].inputs == 1
    # a function of three inputs, one unread, called with parts of a pair that is known and one that isn't
    f = (x, steps, P(D(5), D(2)))
    entry = (P(D(13), D(10)), [call(11, 0, P(D(13), P(S('unread'), S(12)))), call(12, 0, P(S(1), P(D(10), D(13))))], P(D(11), D(12)))
    m = same(tmp_path, program(entry, f), [(4, 7), (20, 1)])
    assert [g.inputs for g in m.functions] == [2, 3]


def test_a_call_gets_the_parts_of_what_it_is_given(tmp_path):
    f = (P(D(0), P(D(1), D(2))), [op(3, 'sub', P(D(0), D(1))), op(4, 'mul', P(D(3), D(2)))], P(D(4), D(0)))
    m = same(tmp_path, program((D(0), [call(1, 0, P(D(0), S((3, 5)))), call(2, 0, P(S(9), P(D(0), D(0))))], P(D(1), D(2))), f), [4, 0, 20])
    assert [g.name for g in m.functions] == ['m', 'm_made_0']


def test_the_main_function_is_the_entry_when_it_only_calls_it(tmp_path):
    f = (P(D(0), D(1)), [op(2, 'sub', P(D(0), D(1)))], D(2))
    assert len(exported(program((P(D(0), D(1)), [call(2, 0, P(D(0), D(1)))], D(2)), f), 'm', ()).functions) == 1
    crossed = program((P(D(0), D(1)), [call(2, 0, P(D(1), D(0)))], D(2)), f)
    assert len(same(tmp_path, crossed, [(3, 9), (9, 3)]).functions) == 2
    assert len(exported(program((P(D(0), D(1)), [call(2, 0, P(D(0), D(1)))], P(D(2), S(1))), f), 'm', ()).functions) == 2


def test_choices_inside_choices(tmp_path):
    every = [(a, (b, c)) for a in (0, 2) for b in (0, 3) for c in (5, 6)]
    inner = choice(5, D(1), ([op(6, 'add', P(D(0), D(1)))], P(D(6), D(2))), ([], P(D(2), D(0))))
    outer = choice(4, D(0), ([inner, op(7, 'snd', D(5))], P(D(7), D(5))), ([op(8, 'mul', P(D(2), D(1)))], D(8)))
    m = same(tmp_path, program((P(D(0), P(D(1), D(2))), [outer], P(D(4), D(1)))), every)
    names = [f.name for f in m.functions]
    assert names == ['m', 'm_then1', 'm_then2', 'm_else2', 'm_else1'] and m.choices == [('m_then1', 'm_else1'), ('m_then2', 'm_else2')]
    start = [op(0, 'fst', D(20)), op(21, 'snd', D(20)), op(1, 'fst', D(21)), op(2, 'snd', D(21))]
    same(tmp_path, program((D(20), start + [outer], P(D(4), D(1)))), every)


def go(name):
    return 'call', Name(name)


def test_where_a_side_comes_from(tmp_path):
    """The proof needs the definition that a side calls and what it gets, and then the variables in that are the inputs."""
    half = ('seq', (('op', 'snd'), go('no')))
    yes, no = ([op(3, 'add', P(D(0), D(1)))], D(3)), ([], D(1))

    def origins(codes, shape, entry=P(D(0), P(D(1), D(2)))):
        m = same(tmp_path, program((entry, [choice(4, D(0), yes, no, (codes, shape))], P(D(4), D(2)))), [(a, (5, 6)) for a in (0, 2)])
        return m.functions[1].origin, m.functions[2].origin
    assert origins((go('yes'), half), P(D(1), D(0))) == (('branch', 'yes', P(D(1), D(0)), [1, 0]), ('branch', 'no', D(0), [1, 0]))
    assert origins((('seq', (('fork', (('id', 0), ('id', 0))), go('yes'))), half), P(D(1), D(0))) == (None, None)
    assert origins((go('yes'), ('id', 0)), P(D(1), D(0))) == (None, None)
    assert origins((go('yes'), half), P(D(1), S(0))) == (None, None)                  # a side needs input 0 too
    assert origins((go('yes'), half), P(D(1), P(D(0), D(77)))) == (None, None)        # nothing makes 77
    assert origins((('seq', (('const', (7, 8)), half)), half), P(D(1), D(0)))[0] is None


def test_ite_on_values(tmp_path):
    same(tmp_path, program((D(0), [op(1, 'fst', D(0)), op(2, 'snd', D(0)), op(3, 'ite', P(D(1), D(2)))], D(3))), [(0, (4, 5)), (1, (4, 5))])


def test_what_is_not_needed(tmp_path):
    """An operation that nobody needs is left out. A call is only left out if it is known to end."""
    ends = (D(0), [op(1, 'add', P(D(0), D(0)))], D(0))
    around = (D(0), [call(1, 0, D(0))], D(1))
    for f in (down_to(0), ends):
        prog = program((D(0), [op(1, 'add', P(D(0), D(0))), call(2, 0, D(0))], D(0)), f)
        m = same(tmp_path, prog, [3])
        assert [f.name for f in m.functions] == ['m'] and m.boxes() == 0
        # a choice may hold such a call
        assert exported(program((D(0), [choice(1, D(0), ([call(2, 0, D(0))], S(0)), ([], S(0)))], D(0)), f), 'm', ()).boxes() == 0
    m = exported(program((D(0), [op(1, 'add', P(D(0), D(0))), call(2, 0, D(0))], D(0)), around), 'm', ())
    assert [f.name for f in m.functions] == ['m', 'm_made_0'] and m.functions[0].body.num_edges() == 1 + 2      # copy, the call, del
    assert 'def m = copy ; m_made_0 * id ; del * id\n' in m.text('')
    # one circle of two that ends, called by one that doesn't
    two = [(D(0), [call(1, 1, D(0))], D(1)), (D(0), [call(1, 0, D(0))], D(1)), down_to(2), (D(0), [call(1, 2, D(0)), call(2, 0, D(0))], D(1))]
    m = exported(program((D(0), [call(1, 2, D(0)), call(2, 3, D(0))], S(5)), *two), 'm', ())
    assert [(f.name, [str(f.body.edge_data(e).value) for e in f.body.edges()].count('m_made_2')) for f in m.functions][0] == ('m', 0)


NEVER = 'around', 'choice', 'erases', 'stops', 'runs'


@pytest.mark.parametrize('kind', ['ends', 'part', *NEVER])
def test_which_calls_have_to_stay(kind):
    """The entry erases a call of function 0."""
    functions = {
        'ends': [down_to(0)],
        'part': [(D(0), [op(6, 'snd', S((0, 1))), op(5, 'lt', P(S(0), D(0))),                       # counts down by the half of a known pair
                         choice(2, D(5), ([op(3, 'sub', P(D(0), D(6))), call(4, 0, D(3))], D(4)), ([], S(0)))], D(2))],
        'around': [(D(0), [call(1, 0, D(0))], D(1))],
        'choice': [(D(0), [choice(2, D(0), ([call(4, 0, D(0))], D(4)), ([], S(0)))], D(2))],
        'erases': [(D(0), [call(1, 1, D(0))], D(0)), (D(0), [call(1, 1, D(0))], D(1))],
        'stops': [(D(0), [op(1, 'stop', D(0))], D(0))],
        'runs': [(P(D(0), D(1)), [op(2, 'run', P(D(0), D(1)))], D(2))]}[kind]
    x = P(D(0), D(0)) if kind == 'runs' else D(0)
    m = exported(program((D(0), [call(1, 0, x)], D(0)), *functions), 'm', ())
    assert ['m_made_0' in f.name for f in m.functions][:2] == ([False, True] if kind in NEVER else [False])


def test_an_answer_that_is_used_or_not(tmp_path):
    m = exported(program((D(0), [op(1, 'stop', D(0))], D(1))), 'm', ())
    assert 'def m = stop\n' in m.text('')
    m = exported(program((D(0), [op(1, 'stop', D(0))], D(0))), 'm', ())
    assert 'def m = copy ; stop * id ; del * id\n' in m.text('')


def down_to(n):
    """Function n counts down to 0. It is known to end."""
    more = [op(3, 'sub', P(D(0), S(1))), call(4, n, D(3))]
    return D(0), [op(5, 'lt', P(S(0), D(0))), choice(2, D(5), (more, D(4)), ([], S(0)))], D(2)


def test_a_result_that_is_erased_after_something_else_was(tmp_path):
    """The first function runs for ever if its input is not 0, and only needs its second input for a call that ends."""
    f = (P(D(0), D(1)), [call(2, 1, D(1)), op(3, 'add', P(D(0), S(1)))], D(3))
    big = program((P(D(0), D(1)), [op(3, 'mul', P(D(1), D(1))), call(2, 0, P(D(0), D(3)))], P(D(2), S(0))), f, down_to(1))
    m = same(tmp_path, big, [(4, 5)], drop=True)
    assert [f.inputs for f in m.functions] == [2, 1]
    # the same beside a call that has to stay
    big = program((P(D(0), D(1)), [op(3, 'mul', P(D(1), D(1))), call(2, 0, P(D(0), D(3))), call(4, 2, D(0))], P(D(2), S(0))), f, down_to(1),
                  (D(0), [call(1, 2, D(0))], D(1)))
    assert [f.inputs for f in exported(big, 'm', (), True).functions] == [2, 1, 0]


@pytest.mark.parametrize('box', sorted(PRIMS.keys() - {'copy', 'del', 'body', 'checked', 'dyn', 'cons'}))
def test_every_box_can_be_written(tmp_path, box):
    """The file has the box with as many inputs as it takes, and says where it comes from."""
    ins = D(0) if PRIMS[box][0] == 1 else P(D(0), D(1)) if PRIMS[box][0] == 2 else P(D(0), P(D(1), D(2)))
    m = exported(program((P(D(0), P(D(1), D(2))), [op(4, box, ins)], D(4))), 'm', ())
    read(tmp_path, m)
    assert box in m.text('').split('def m = ')[1].split()


def test_what_cannot_be_written():
    f = P(D(0), D(1)), [], D(0)
    for prog, why in [(program((D(0), [], S(('call', (Name('a'), 1))))), 'no chyp constant'),
                      (program((D(0), [op(1, 'body', D(0))], D(1))), 'looks up definitions'),
                      (program((D(0), [op(1, 'checked', D(0))], D(1))), 'start of a program'),
                      (program((D(0), [op(1, 'ite', D(0))], D(1))), 'unknown triple'),
                      (program((D(0), [call(1, 0, D(0)), op(2, 'add', P(D(1), D(1)))], D(2)), f), 'does not fit'),
                      (program((D(0), [call(1, 0, S(4)), op(2, 'add', P(D(1), D(1)))], D(2)), f), 'does not fit')]:
        with pytest.raises(Unsupported, match=why):
            exported(prog, 'm', ())


HEAD = 'import lib.run\ngen n.0 : 0 -> 1\ngen n.1 : 0 -> 1\ngen n.2 : 0 -> 1\n'
WHOLE = HEAD + '''gen power : 1 -> 1
gen quote.power.end : 0 -> 1
gen quote.power.more : 0 -> 1
let un = copy ; fst * snd
def power.end = del ; n.1
def power.more = un ; copy * id ; id * id * (id * n.1 ; sub) ; id * (cons ; power) ; mul
def power = copy ; (snd * quote.power.more * quote.power.end ; ite) * id ; run
def main = cons ; power
'''


def test_a_specialized_program_gives_the_same_answers(tmp_path):
    add_prelude(str(tmp_path), 'run')
    (tmp_path / 'p.chyp').write_text(WHOLE)
    prog = load(str(tmp_path / 'p.chyp'))
    assert not prog.errors
    rt = with_supercompiler(prog)

    def go():
        for known in (0, 1, 6):
            value = specialize(rt, 'main', [known])
            made = read(tmp_path, exported(value, 'm', ('call', 'main', P(S(known), D(0))), known > 1))
            for x in range(6):
                assert made.call('m', [x]) == known ** x
    deeply(go)


def random_program(rng):
    """Numbers only: operations, choices and calls to a function that comes later (so everything ends)."""
    count, fresh = rng.randrange(1, 4), [100]

    def new():
        fresh[0] += 1
        return fresh[0]

    def shape(ps, have):
        return P(shape(ps[1][0], have), shape(ps[1][1], have)) if ps[0] == 'P' else S(rng.randrange(4)) if rng.random() < 0.2 or not have else D(rng.choice(have))

    def block(have, i, deep):
        have, steps = list(have), []
        for _ in range(rng.randrange(0, 5)):
            k, r = new(), rng.random()
            if r < 0.5 or deep > 2:
                steps.append(op(k, rng.choice(['add', 'mul', 'sub', 'lt']), shape(P(D(0), D(0)), have)))
            elif r < 0.75 and i + 1 < count:
                n = rng.randrange(i + 1, count)
                steps.append(call(k, n, shape(inputs[n], have)))
            else:
                steps.append(choice(k, shape(D(0), have), block(have, i, deep + 1), block(have, i, deep + 1)))
            have.append(k)
        return steps, shape(D(0), have)
    inputs = [rng.choice([D(1), P(D(1), D(2)), P(P(D(3), D(1)), D(2)), P(D(2), P(D(1), S(0)))]) for _ in range(count)]
    functions = [(ps, *block(variables(ps), i, 0)) for i, ps in enumerate(inputs)]
    start = [op(0, 'fst', D(50)), op(1, 'snd', D(50))]
    steps, out = block([0, 1], -1, 0)
    return program((D(50), start + steps, out), *functions)


def variables(ps):
    return [ps[1]] if ps[0] == 'D' else variables(ps[1][0]) + variables(ps[1][1]) if ps[0] == 'P' else []


@pytest.mark.parametrize('seed', range(4))
def test_random_programs(tmp_path, seed):
    rng = random.Random(seed)
    for i in range(12):
        prog = random_program(rng)
        sizes = [same(tmp_path, prog, [(0, 0), (1, 3), (5, 2)], drop).boxes() for drop in (False, True)]
        assert sizes[1] <= sizes[0]


def test_long_texts_are_compared_without_a_deep_recursion():
    text = deeply(lambda: giving(as_list(range(3000)), 'm').text(''))
    assert text.count('cons') > 2999
