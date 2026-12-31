"""numbers/sizes, numbers/cuts and lenses/processor are about boxes of byssus. Their laws are not proved, so here each one is tried on random values with what byssus
runs. And each theorem that is a rule of byssus is compared with it, so that the two can't drift apart. Needs byssus: the folder above, or installed."""
import os
import random
import re
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(HERE, 'tools'), os.path.dirname(HERE)]
pytest.importorskip('byssus')
from byssus import runtime                       # noqa: E402
from byssus.loader import load                   # noqa: E402
from byssus.specialize import PRELUDE            # noqa: E402
from theories import CASES, places               # noqa: E402

TIMES = 2000
WORDS = 'nothing', 'low_8', 'low_16'


def equations(name, part):
    laws = [l.split(' : ')[0] for l in CASES[name][part].split('\n')]
    return {law: CASES[name].equations[law] for law in laws}


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    d = tmp_path_factory.mktemp('all')
    os.symlink(PRELUDE, d / 'lib')
    (d / 'all.chyp').write_text('import lib.x86.memory.overlap\nimport lib.x86.registers.width\nimport lib.array\n')
    return runtime.Runtime(load(str(d / 'all.chyp')))


def boxes(rt):
    n, call = runtime._num, lambda f: lambda *a: rt.call(f, list(a))
    peek, poke = runtime.MORE['peek'], runtime.MORE['poke']

    def get(lens, s):
        if lens == 'low_8': return n(s) % 2 ** 8
        if lens == 'low_16': return n(s) % 2 ** 16
        return peek(lens[1:], s) if lens[0] == 'place' else rt.call('array.at', [s, lens[1]])

    def put(lens, a, s):
        if lens in ('low_8', 'low_16'): return rt.call('x86_put' + lens[4:], [s, a])
        return poke((lens[1:], a), s) if lens[0] == 'place' else rt.call('array.put', [s, lens[1], a])
    return {
        'wrap': lambda a, b: runtime._wrap(n(a), n(b)), 'mod': runtime._mod, 'add': lambda a, b: n(a) + n(b), 'sub': lambda a, b: n(a) - n(b),
        'pow': lambda a: 2 ** n(a) if n(a) >= 0 else 0, 'half': lambda a: 2 ** (n(a) - 1) if n(a) > 0 else 0,
        'mul': lambda a, b: n(a) * n(b), 'band': lambda a, b: n(a) & n(b), 'bor': lambda a, b: n(a) | n(b), 'bxor': lambda a, b: n(a) ^ n(b),
        'cons': lambda a, b: (a, b), 'peek': peek, 'poke': poke, 'get': get, 'put': put, 'place': lambda a, k: ('place', a, k), 'entry': lambda i: ('entry', i),
        'tidied': call('x86_memory'), 'x86_put8': call('x86_put8'), 'x86_put16': call('x86_put16'), 'array_at': call('array.at'), 'array_put': call('array.put')}


def value(t, box, env):
    if t[0] == 'v': return env[t[1]]
    if len(t) > 1: return box[t[0]](*(value(a, box, env) for a in t[1:]))
    return t[0] if t[0] in WORDS else int(t[0][2:].replace('m', '-'))


def number(r):
    k = r.choice((1, 5, 8, 16, 31, 32, 33, 63, 64, 65, 130))
    return r.choice((-1, 1)) * r.getrandbits(k) + r.choice((0, 0, 1, -1))


def place(r): return r.choice((0, 0, 0, 2 ** 62, -2 ** 62)) + r.randrange(-12, 12), r.choice((1, 2, 4, 8, 8, 4, 3, 0, -1, 9))


def memory(r):
    m = r.choice((0, 0, 0, 5, (1, 2)))              # also what is no memory
    for _ in range(r.randrange(5)): m = runtime.MORE['poke']((place(r), number(r)), m)
    return m


def array(r):
    x = 0
    for _ in range(r.randrange(5)): x = (r.choice((number(r), number(r), (1, 2))), x)
    return r.choice((x, x, x, 7))


CUTS = {f'{theory} {law}': e for theory, part in (('numbers/sizes', 'axioms'), ('numbers/sizes', 'defs'), ('numbers/sizes', 'goals'), ('numbers/cuts', 'axioms'))
        for law, e in equations(theory, part).items()}


@pytest.mark.parametrize('law', CUTS)
def test_a_law_about_cuts(rt, law):
    """also for sizes of 0 and less. The wrap that numbers/sizes defines is the one of byssus up to 65,536 bits"""
    left, right = CUTS[law]
    r, box = random.Random(law), boxes(rt)
    where = places(left, right)
    sizes = {i for i, x in where.items() if x & {('wrap', 0), ('pow', 0), ('half', 0)}}
    for _ in range(TIMES):
        env = [r.choice((0, -3, 1, 2, 7, 8, 16, 31, 32, 64, 65, 300)) if i in sizes else number(r) for i in range(len(where))]
        assert value(left, box, env) == value(right, box, env), env


LENS = {**{f'{k} {x}': (v, x) for k, v in equations('lenses/laws', 'axioms').items() for x in ('memory', 'low_8', 'low_16', 'array')},
        **{k: (v, 'memory') for k, v in equations('lenses/processor', 'axioms').items()}}


# what goes into a box at some place, if it is not a number of any size
REGISTER = lambda r, *_: r.choice((number(r), (1, 2)))
SOME = [({('mod', 0), ('x86_put8', 0), ('x86_put16', 0)}, REGISTER), ({('peek', 1), ('poke', 1), ('tidied', 0)}, lambda r, *_: memory(r)), ({('array_at', 0), ('array_put', 0)}, lambda r, *_: array(r)),
        ({('place', 0)}, lambda r, lens, whole, where: where[0]), ({('place', 1)}, lambda r, lens, whole, where: where[1]), ({('entry', 0)}, lambda r, *_: r.randrange(-2, 7)),
        ({('get', 0), ('put', 0)}, lambda r, lens, whole, where: lens), ({('get', 1), ('put', 2)}, lambda r, lens, whole, where: whole)]


@pytest.mark.parametrize('law', LENS)
def test_a_law_about_lenses(rt, law):
    (left, right), kind = LENS[law]
    r, box = random.Random(law), boxes(rt)
    for _ in range(TIMES if kind != 'array' else TIMES // 10):
        where = place(r)
        lens = {'memory': ('place', *where), 'array': ('entry', r.randrange(-2, 7))}.get(kind, kind)
        whole = {'memory': memory, 'array': array}.get(kind, lambda r: r.choice((number(r), number(r), (1, 2))))(r)
        env = []
        for _, at in sorted(places(left, right).items()):
            for places_, thing in SOME:
                if at & places_: env.append(thing(r, lens, whole, where)); break
            else: env.append(number(r))
        assert value(left, box, env) == value(right, box, env), env


def terms(g):
    """what comes out of a diagram, as terms: copy and del disappear"""
    val = {v: ('v', i) for i, v in enumerate(g.inputs())}
    todo = list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        for t in d.t: val[t] = val[d.s[0]] if d.value == 'copy' else (re.sub(r'\W', '_', d.value), *(val[v] for v in d.s))
    return [val[v] for v in g.outputs()]


@pytest.fixture(scope='module')
def rules():
    """the rules of byssus that are on trust, by name: a name can be in several files"""
    out = {}
    for folder, _, files in os.walk(PRELUDE):
        for f in files:
            path = os.path.join(folder, f)
            if f.endswith('.chyp') and '/x86/' in path or path.endswith(('lens/word.chyp',)):
                prog = load(path)
                for n, rule in prog.state.rules.items():
                    if n[0] != '-' and prog.state.where.get(n, (None,))[0] == prog.path: out.setdefault(re.sub(r'\W', '_', n), []).append(rule)
    return out


@pytest.mark.parametrize('theory', ['numbers/cuts', 'lenses/processor'])
def test_the_theorems_are_rules_of_byssus(rules, theory):
    count = 0
    for name, sides in equations(theory, 'goals').items():
        name = name.removeprefix('got_')
        same = rules.get(name) or rules.get(re.sub(r'_\d+$', '', name))
        if name.startswith('array_') or not same: continue           # array.at is array_at here, and the others are steps on the way
        both = [[terms(r.lhs), terms(r.rhs)] for r in same]
        assert any(b in ([[sides[0]], [sides[1]]], [[sides[1]], [sides[0]]]) for b in both), name
        count += 1
    assert count == {'numbers/cuts': 175, 'lenses/processor': 50}[theory]
