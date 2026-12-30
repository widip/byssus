"""What the supercompiler makes gives the same answers as the program that it was made from, also in the interpreter
that native programs have for it (lib/interpreter.chyp)."""
import random
import re
import shutil

import pytest

from byssus.loader import load
from byssus.runtime import Runtime, Stopped, deeply
from byssus.specialize import PRELUDE, specialize, with_supercompiler
from byssus.values import Name

from test_native import RECURSIVE, random_definitions

# programs that run other programs: known ones, partly known ones, and ones made on the way
RUNNING = '''
def g0 = copy ; ((fst ; id * n.2 ; mod) * quote.f0 * quote.f1 ; ite) * id ; run
def g1 = copy ; (fst ; quote.f2 * id ; pev) * snd ; run
def g2 = copy ; (del ; quote.f3 * quote.f4 ; comp) * id ; run
def g3 = quote.r1 * (copy ; snd * fst ; cons) ; run
def g4 = copy ; (fst ; id * quote.f5 ; cons ; snd) * snd ; run
def g5 = copy ; (copy ; (fst ; dyn) * snd ; cons ; r0) * (fst ; pairp) ; cons
def g6 = (s.seq * (quote.f6 * quote.f7 ; cons) ; cons) * id ; run
def g7 = copy ; (fst ; (s.op * s.fst ; cons) * (s.const * id ; cons) ; cons ; s.fork * id ; cons) * snd ; run
def g8 = (s.if * (quote.f0 * (quote.f1 * (s.id * n.0 ; cons) ; cons) ; cons) ; cons) * id ; run
def g9 = quote.f2 * id ; body * id ; run
'''


def program(rng, folder):
    text = '\n'.join([*random_definitions(rng, 8), RECURSIVE, RUNNING])
    gens = [f'gen {w} : 0 -> 1' for w in sorted(set(re.findall(r'(?:quote|n|s)\.\w[\w.]*', text)))]
    path = folder / 'random.chyp'
    path.write_text('\n'.join(['import lib.run', 'import lib.bits', 'import lib.interpreter', *gens, *(f'gen r{i} : 1 -> 1' for i in range(3)), text, '']))
    rt = with_supercompiler(load(str(path)))
    assert rt.prog.errors == []
    return rt


def value(rng, depth):
    if depth and rng.random() < .5:
        return value(rng, depth - 1), value(rng, depth - 1)
    return rng.choice([0, 1, 2, 3, 5, -4, 'nil', ('op', 'fst'), ('op', 'add')])


def code(rng, depth):
    """A program as a value, now and then one with a mistake in it."""
    kind = rng.choice(['seq', 'fork', 'if', 'op', 'op', 'const', 'id', 'call', 'mcall', 'wrong'] if depth else ['op', 'const', 'id', 'wrong'])
    a, b, c = [code(rng, depth - 1) if depth else 0 for _ in 'abc']
    return {'seq': ('seq', (a, b)), 'fork': ('fork', (a, b)), 'if': ('if', (a, (b, c))), 'const': ('const', value(rng, 1)), 'id': ('id', 0),
            'op': ('op', rng.choice(['fst', 'snd', 'pairp', 'add', 'sub', 'eq', 'lt', 'dyn', 'cons', 'ite', 'run', 'pev', 'comp', 'assoc', 'body'])),
            'call': ('call', Name(f'f{rng.randrange(8)}')), 'mcall': ('mcall', Name(f'f{rng.randrange(8)}')),
            'wrong': rng.choice([0, 7, 'fst', (1, 2), ('seq', 1), ('fork', 'a'), ('if', 1), ('if', (('id', 0), 1)), ('op', 3), ('op', 'zork'), ('call', 'f0')])}[kind]


@pytest.mark.parametrize('smix', ['smix', 'smix.runs'])
@pytest.mark.parametrize('seed', range(3))
def test_random_programs(tmp_path, seed, smix):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    rng = random.Random(seed)

    def compare():
        for _ in range(6):
            rt = program(rng, tmp_path)
            for name in [*(f'f{i}' for i in range(8)), *(f'r{i}' for i in range(3)), *(f'g{i}' for i in range(10))]:
                for _ in range(4):
                    known = value(rng, 2) if name[0] != 'r' else rng.choice([0, 1, 2, 4, 7, (1, (2, 0))])
                    p = rt.run_code(('call', Name(f'supercompiler.{smix}')), (rt.quotes[name], known))
                    for x in [value(rng, 2) for _ in range(4)]:
                        want = rt.run_code(rt.quotes[name], (known, x))
                        assert rt.run_code(p, x) == want, (name, known, x)
                        assert rt.call('heap.run', [p, x]) == want, (name, known, x)
    deeply(compare)


@pytest.mark.parametrize('smix', ['smix', 'smix.runs'])
def test_any_value_as_a_program(tmp_path, smix):
    """`run` with a known program, which may not be one: then it gives 0."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    rng = random.Random(5)
    rt = program(rng, tmp_path)

    def compare():
        for _ in range(3000):
            p = code(rng, 3)
            made = rt.run_code(('call', Name(f'supercompiler.{smix}')), (('op', 'run'), p))
            for x in [value(rng, 3) for _ in range(3)]:
                assert rt.run_code(made, x) == rt.call('heap.run', [made, x]) == rt.call('heap.run', [p, x]) == rt.run_code(p, x), (p, x)
    deeply(compare)


LEFT = '''import lib.run
gen n.3 : 0 -> 1
gen n.7 : 0 -> 1
gen s.op : 0 -> 1
gen s.fst : 0 -> 1
gen s.seq : 0 -> 1
gen quote.twice : 0 -> 1
gen quote.pick.a : 0 -> 1
gen quote.pick.b : 0 -> 1
gen quote.down : 0 -> 1
gen quote.down.on : 0 -> 1
gen quote.down.off : 0 -> 1
gen quote.up.on : 0 -> 1
gen quote.up.off : 0 -> 1
gen down : 1 -> 1
gen loop : 1 -> 1
gen quote.loop.on : 0 -> 1
gen quote.loop.end : 0 -> 1
gen up : 1 -> 1
def twice = copy ; add
def pick.a = snd ; id * n.1 ; add
def pick.b = snd ; id * n.7 ; mul
def pick = cons ; copy ; (fst * quote.pick.a * quote.pick.b ; ite) * id ; run
def whole = copy ; fst * snd ; add
def down.off = snd
def down.on = copy ; (fst ; id * n.1 ; sub) * (snd ; id * n.3 ; mul) ; cons ; down
def down = copy ; (fst * quote.down.on * quote.down.off ; ite) * id ; run
def up.off = del ; n.0
def up.on = copy ; (copy ; fst * (snd ; id * n.1 ; sub) ; cons ; up) * fst ; add
def up = copy ; (snd * quote.up.on * quote.up.off ; ite) * id ; run
def knows.pair = cons ; pairp
def runs.known = run
def runs.quoted = (quote.twice * id ; run) * id ; add
def runs.made = (id * n.3 ; cons) * id ; del * (quote.twice * id ; run)
def runs.pair = s.op * del ; (id * s.fst ; cons) * n.0 ; run
def makes.program = (s.op * id ; cons) * id ; run
def takes.pair = id * copy ; cons * id ; (s.seq * id ; cons) * id ; run
def unrolls = cons ; down
def keeps.loop = cons ; up
def keeps.dyn = dyn * id ; cons ; down
def loop.end = snd ; snd ; fst
def loop.on = copy ; fst * (snd ; copy ; (fst ; id * n.1 ; sub) * (snd ; copy ; snd * (fst ; id * n.1 ; add) ; cons) ; cons) ; cons ; loop
def loop = copy ; ((snd ; fst) * quote.loop.on * quote.loop.end ; ite) * id ; run
def splits = cons ; loop
def many = copy * copy ; id * sw * id ; (cons ; up) * (cons ; up) ; add
'''


def left(p):
    """How many functions a program made by the supercompiler has, and which operations, `if` and calls are left."""
    found = []

    def block(b):
        steps = b[0]
        while steps:
            (_, what), steps = steps
            found.append(str(what[1][0]) if what[0] == 'op' else what[0])
            if what[0] == 'if':
                block(what[1][1][0])
                block(what[1][1][1][0])
    tag, (defs, (_, whole)) = p
    assert tag == 'rec'
    count = 0
    block(whole)
    while defs:
        (_, (_, b)), defs = defs
        block(b)
        count += 1
    return count, ' '.join(sorted(found))


@pytest.mark.parametrize('name, known, functions, operations', [
    ('pick', 1, 0, 'add'),
    ('pick', 0, 0, 'mul'),
    ('whole', 5, 0, 'add'),
    ('knows.pair', 1, 0, ''),
    ('runs.known', "'twice", 1, 'add call'),
    ('runs.known', "'down", 2, 'call call call fst fst if if mul mul snd snd sub sub'),
    ('runs.known', ('op', 'fst'), 0, 'fst'),
    ('runs.known', 5, 0, ''),
    ('runs.quoted', 1, 1, 'add call'),
    ('runs.made', 1, 1, 'add call'),
    ('makes.program', 'add', 0, 'add'),
    ('makes.program', 'dyn', 0, ''),
    ('takes.pair', "'twice", 0, 'run'),
    ('unrolls', 4, 1, 'call mul mul mul mul'),
    ('keeps.loop', 2, 1, 'add call call if sub'),
    ('keeps.dyn', 3, 1, 'call call dyn if mul sub'),
    ('many', 2, 1, 'add add call call call if sub'),
    ('splits', 7, 2, 'add add call call call fst fst fst fst if if snd snd snd snd sub sub'),
])
def test_what_is_left_to_do(tmp_path, name, known, functions, operations):
    """Whatever the supercompiler can work out beforehand is gone. The answers alone would not show that."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'left.chyp').write_text(LEFT)
    rt = with_supercompiler(load(str(tmp_path / 'left.chyp')))
    assert rt.prog.errors == []
    known = rt.quotes[known[1:]] if isinstance(known, str) and known[0] == "'" else known
    assert left(specialize(rt, name, [known])) == (functions, operations)


STATE = '''import lib.run
gen n.2 : 0 -> 1
gen quote.go.on : 0 -> 1
gen quote.go.end : 0 -> 1
gen go : 1 -> 1
def go.end = copy ; fst * (snd ; snd) ; cons
def go.pair = copy ; (copy ; fst * snd ; add) * (fst ; id * n.2 ; mul) ; cons
def go.on = copy ; (fst ; id * n.1 ; add) * (snd ; copy ; (fst ; id * n.1 ; sub) * (snd ; go.pair) ; cons) ; cons ; go
def go = copy ; ((snd ; fst ; n.0 * id ; lt) * quote.go.on * quote.go.end ; ite) * id ; run
def start = cons ; go
'''


def test_a_function_with_several_unknown_inputs(tmp_path, monkeypatch):
    """(k . (n . (a . b))): k is known and grows, n, a and b become inputs of their own. With so many different k,
    the limit on new functions is reached, and k is forgotten."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    tool = tmp_path / 'lib' / 'supercompiler.chyp'
    tool.write_text(tool.read_text().replace('n.3999', 'n.2'))
    monkeypatch.setattr('byssus.specialize.PRELUDE', str(tmp_path / 'lib'))
    (tmp_path / 'state.chyp').write_text(STATE)
    rt = with_supercompiler(load(str(tmp_path / 'state.chyp')))
    assert rt.prog.errors == []
    p = specialize(rt, 'start', [5])
    assert left(p)[0] <= 4
    for n in range(8):
        a, b = 3, 10
        for _ in range(n):
            a, b = a + b, 2 * a
        assert rt.run_code(p, (n, (3, 10))) == rt.call('start', [5, (n, (3, 10))]) == (5 + n, (a, b))


UNUSED = '''import lib.run
import lib.interpreter
gen quote.f.on : 0 -> 1
gen quote.f.end : 0 -> 1
gen f : 1 -> 1
gen quote.stop.now : 0 -> 1
gen quote.go.on : 0 -> 1
gen n.3 : 0 -> 1
let waste = copy ; (copy ; ((id * n.3 ; eq) * quote.stop.now * quote.go.on ; ite) * id ; run) * id ; cons ; snd      # stops at 3
def stop.now = stop ; id * n.1 ; add
def go.on = id * n.1 ; add
def f.end = snd
def f.on = copy ; (fst ; id * n.1 ; sub) * (snd ; waste ; id * n.1 ; add) ; cons ; f
def f = copy ; (fst * quote.f.on * quote.f.end ; ite) * id ; run
def start = cons ; copy ; fst * (snd ; copy ; fst * snd ; cons) ; del * f
'''


def test_steps_that_nothing_needs_run_too(tmp_path):
    """They may stop the program, or never end."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'unused.chyp').write_text(UNUSED)
    rt = with_supercompiler(load(str(tmp_path / 'unused.chyp')))
    assert rt.prog.errors == []
    p = specialize(rt, 'start', [1])
    assert 'stop' in left(p)[1]
    for x, answer in {(0, 5): 5, (4, 5): 9, (2, 1): 3}.items():
        assert rt.call('heap.run', [p, x]) == rt.run_code(p, x) == rt.call('start', [1, x]) == answer
    for run in (lambda x: rt.call('heap.run', [p, x])), (lambda x: rt.run_code(p, x)), (lambda x: rt.call('start', [1, x])):
        for x in (4, 1), (1, 3):
            with pytest.raises(Stopped):
                run(x)
