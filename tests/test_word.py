"""Bounds and two's complement for any size (lib/category/numbers/ranges.chyp, twos.chyp), in n bits (lib/machine/word.chyp), and in the registers of x86-64
(lib/x86/arithmetic/never.chyp). And `holding.never` and `holding.half`, with which `byssus compile` decides, against them at many sizes."""
import functools
import itertools
import os
import random
import re

import pytest

from byssus.backed import backend
from byssus.check import check_file, outcome
from byssus.loader import Translator, constant, load, prim_name, topological
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.x86 import holding
from byssus.x86.moves import WORD
from edges import BEYOND, EDGES

NUMBERS, DERIVED = 'category/numbers/', 'x86/flags/derived/'
HAVE = {NUMBERS + 'ranges': (30, 1), NUMBERS + 'twos': (37, 4), NUMBERS + 'bounds': (196, 4), 'machine/word': (24, 1), 'machine/bounds': (28, 2),
        'machine/results': (249, 10), 'machine/limits': (12, 0), NUMBERS + 'derived/linear': (1049, 0), NUMBERS + 'derived/quotients': (110, 0),
        'machine/derived/choices': (17, 0), 'machine/derived/picks': (13, 10), 'machine/derived/joins': (69, 0), 'machine/derived/numbers/definitions': (26, 7), 'machine/derived/numbers/division': (1058, 0),
        'machine/derived/numbers/signed': (27, 0), 'machine/derived/numbers/shifted': (268, 0), 'machine/derived/numbers/multiples': (436, 0),
        'machine/derived/numbers/divides': (77, 0), 'machine/derived/numbers/carries': (204, 0), 'machine/derived/numbers/digits': (165, 0),
        'machine/derived/numbers/flags': (813, 3), 'machine/derived/numbers/beyond': (124, 0), 'machine/derived/numbers/powers': (7, 10), 'machine/derived/numbers/grown': (40, 0),
        'machine/derived/division': (481, 0), 'machine/derived/signed': (343, 0), 'machine/derived/shifted': (285, 0), 'machine/derived/remainders': (34, 0),
        'machine/derived/numbers/odd': (179, 0), 'machine/derived/numbers/apart': (114, 10), 'machine/derived/multiples': (570, 0), 'machine/derived/carries': (102, 0), 'machine/derived/halves': (51, 1), 'machine/derived/digits': (292, 0), 'machine/derived/branches': (8, 2),
        'machine/derived/divides': (94, 0), 'x86/arithmetic/never': (11, 7),
        NUMBERS + 'boxes': (16, 0),
        NUMBERS + 'derived/orders': (118, 0),
        NUMBERS + 'derived/boxes': (20, 0),
        'machine/derived/floor': (183, 1), NUMBERS + 'odd': (20, 0), 'machine/derived/parity': (10, 0), 'machine/derived/narrow': (182, 0), 'machine/derived/high': (59, 0)}          # at least so many proofs, and so many laws on trust


DIGITS = {'cons', 'bxor', 'fst', 'wrap', 'band', 'bor', 'shr', 'shl', 'peek', 'x86_rem', 'x86_div'}         # what z3 has no whole numbers for, or takes too long about


def path(name):
    return os.path.join(PRELUDE, name + '.chyp')


@functools.cache
def checked(name):
    return check_file(path(name))


@pytest.mark.parametrize('name', HAVE)
def test_the_proofs(name):
    r = checked(name)
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    prog, here = rules(name)
    proved = {p.name for p in r.proofs}
    assert set(here) == {n for n in prog.state.rules if not n.endswith('_def') and prog.state.where.get(n, ('',))[0] == prog.path} - proved
    assert len(proved) >= HAVE[name][0] and len(here) == HAVE[name][1]


def rules(name):
    """The program, and the rules that the file assumes. The proofs are not checked again for this: `test_the_proofs` does it, and that nothing else is assumed."""
    with open(path(name)) as f:
        return load(path(name)), re.findall(r'(?m)^rule (\S+)', f.read())


def below(prog, name):
    """The boxes in a rule, and in their definitions."""
    seen, todo = set(), [prog.state.rules[name].lhs, prog.state.rules[name].rhs]
    while todo:
        g = todo.pop()
        for box in {str(g.edge_data(e).value) for e in g.edges()} - seen:
            seen.add(box)
            todo += [prog.defs[box]] if box in prog.defs else []
    return seen


# ------------------------------------------------------------ the rules, for all whole numbers at once
@pytest.mark.parametrize('name', [NUMBERS + 'ranges', NUMBERS + 'twos', NUMBERS + 'bounds', NUMBERS + 'truths', 'machine/bounds', 'machine/results', 'machine/derived/numbers/definitions', DERIVED + 'facts'])
def test_the_rules_hold_for_all_whole_numbers(name):
    """z3 with whole numbers that have no size. `mod` is what is left over: x = q * m + r, with r from 0 to m - 1, or from m + 1 to 0; and 0 if m is 0."""
    z3 = pytest.importorskip('z3')
    prog, here = rules(name)
    here = [n for n in here if not DIGITS & below(prog, n)]          # the others: the next test
    assert here
    for n in here:
        known, rests = [], {}

        def parts(x, m):
            key = z3.simplify(x, som=True).sexpr(), z3.simplify(m, som=True).sexpr()
            if key not in rests:
                q, r = z3.Int(f'q{len(rests)}'), z3.Int(f'r{len(rests)}')
                known.append(z3.Implies(m > 0, z3.And(x == q * m + r, r >= 0, r < m)))
                known.append(z3.Implies(m < 0, z3.And(x == q * m + r, r <= 0, r > m)))
                known.append(z3.Implies(m == 0, z3.And(q == 0, r == 0)))
                rests[key] = q, r
            return rests[key]
        yes = lambda c: z3.If(c, z3.IntVal(1), z3.IntVal(0))
        do = {'add': lambda x, y: x + y, 'sub': lambda x, y: x - y, 'mul': lambda x, y: x * y, 'mod': lambda x, m: parts(x, m)[1],
              'div': lambda x, m: parts(x, m)[0],
              'eq': lambda x, y: yes(x == y), 'lt': lambda x, y: yes(x < y), 'ite': lambda c, x, y: z3.If(c != 0, x, y)}

        def value(g, given):
            v = dict(zip(g.inputs(), given))
            for e in topological(g):
                box, xs = str(g.edge_data(e).value), [v[i] for i in g.source(e)]
                if box in prog.defs:
                    out = value(prog.defs[box], xs)
                elif constant(box) is not None:
                    out = [z3.IntVal(constant(box))]
                else:
                    box = prim_name(box)
                    out = xs * 2 if box == 'copy' else [] if box == 'del' else [do[box](*xs)]
                v.update(zip(g.target(e), out))
            return [v[o] for o in g.outputs()]
        rule = prog.state.rules[n]
        given = z3.Ints(' '.join(f'x{i}' for i in range(len(rule.lhs.inputs())))) if rule.lhs.inputs() else []
        left, right = value(rule.lhs, given), value(rule.rhs, given)
        s = z3.Solver()
        s.set('timeout', 20_000)
        s.add(*known, z3.Or(*(z3.simplify(a - b, som=True) != 0 for a, b in zip(left, right)), False))
        assert s.check() == z3.unsat, n


NEAR = [*EDGES, *BEYOND, 5, 65, 2**64 + 3]


@pytest.mark.parametrize('name', ['machine/results', 'machine/derived/floor', 'machine/derived/branches', DERIVED + 'facts'])
def test_the_rules_about_digits(name):
    """All small numbers, and random ones near the edges of words. A premise is seldom true for random numbers: so wires often get the same or the next one."""
    prog, here = rules(name)
    here = [n for n in here if DIGITS & below(prog, n)]
    assert here
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rnd = random.Random(1)
    for n in here:
        rule = prog.state.rules[n]
        sides, k = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)], len(rule.lhs.inputs())
        small = range(-2, 9) if k <= 3 else ()
        near = [[] for _ in range(1500 if k else 0)]
        for xs in near:
            for _ in range(k):
                xs.append(xs[-1] + rnd.choice((-1, 0, 0, 1, 2)) if xs and rnd.random() < .5 else rnd.choice(NEAR) * rnd.choice((1, 1, -1)) + rnd.choice((-1, 0, 0, 1)))
        for xs in itertools.chain(itertools.product(small, repeat=k), near):
            x = xs[-1] if k else ()
            for a in reversed(xs[:-1]):
                x = (a, x)
            left, right = (outcome(rt, side, x) for side in sides)
            assert left == right, (n, xs)


@pytest.mark.parametrize('name', [*HAVE, DERIVED + 'shown', DERIVED + 'facts', DERIVED + 'uses', DERIVED + 'paths'])
def test_the_rules_hold_for_pairs_and_equal_inputs(name):
    """A wire can hold a pair, which the boxes read as 0. `only_u` was false for two equal pairs, and no test with whole numbers could show it."""
    prog, here = rules(name)
    rt, tr, tried = Runtime(prog), Translator(prog), 0
    tr.kinds()
    tr.comp_branch['?'] = -1
    for n in here:
        rule, rnd = prog.state.rules[n], random.Random(n)
        sides, k = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)], len(rule.lhs.inputs())
        some = (0, 1, -1, 2, 3, 7, 8, (1, 2), (0, 0), (0, 1), (1, (2, 3)))
        few = itertools.product((0, 1, 2, (1, 2)) if k <= 5 else (0, 1, (1, 2)), repeat=k) if k <= 7 else ()          # all of them: `no_rest` was false in one of 729 cases
        mixed = ([rnd.choice(pool) for _ in range(k)] for _ in range(400 if k else 1) for pool in [[rnd.choice(some) for _ in range(rnd.choice((1, 2, 2, 3)))]])
        for xs in itertools.chain(few, mixed):
            x = xs[-1] if k else ()
            for a in reversed(xs[:-1]):
                x = (a, x)
            left, right = (outcome(rt, side, x) for side in sides)
            tried += 1
            assert left == right, (n, xs)
    assert tried or not here


@pytest.mark.parametrize('name', ['machine/derived/numbers/definitions', 'machine/derived/division'])
def test_the_rules_about_digits_in_small_words(name):
    """Words of 2, 3 and 4 bits, and every number that fits or almost does: here a premise is often true."""
    prog, here = rules(name)
    here = [n for n in here if DIGITS & below(prog, n) and len(prog.state.rules[n].lhs.inputs()) > 1]
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    for name in here:
        rule = prog.state.rules[name]
        left, right = (tr.translate('?', g) for g in (rule.lhs, rule.rhs))
        k, held = len(rule.lhs.inputs()) - 1, set()
        for n in (2, 3, 4) if k < 3 else (2, 3):
            for xs in itertools.product(range(-(1 << n) - 1, (1 << n) + 2), repeat=k):
                x = xs[-1]
                for a in (*reversed(xs[:-1]), n):
                    x = (a, x)
                a, b = outcome(rt, left, x), outcome(rt, right, x)
                assert a == b, (name, n, xs)
                held.add(repr(a))
        assert held != {'0'}, name                                                     # the premise was true


@pytest.mark.parametrize('n', [1, 2, 3, 7, 8, 16, 31, 32, 63, 64, 65, 100, 128])
def test_the_last_n_bits_are_the_arithmetic(n):
    """What a register does, keep the last n bits and read them with a sign, and what twos.chyp says, for all numbers of n + 70 bits."""
    z3 = pytest.importorskip('z3')
    w = n + 72
    x, h = z3.BitVec('x', w), z3.BitVecVal(1 << n - 1, w)
    kept = z3.SignExt(w - n, z3.Extract(n - 1, 0, x))
    s = z3.Solver()
    s.add(x < 1 << w - 2, x > -(1 << w - 2), kept != ((x + h) & ((1 << n) - 1)) - h)       # mod 2^n is the last n bits
    assert s.check() == z3.unsat


# ------------------------------------------------------------ the boxes and the code, against the theorems
FILE = '''import lib.x86.arithmetic.never
def by.twos = copy * id ; word.top * word.given ; twos.cut
def by.wrap = wrap
def by.add = add
def by.sub = sub
def by.mul = mul
def size = x86.word
'''


@pytest.fixture(scope='module')
def call(tmp_path_factory):
    d = tmp_path_factory.mktemp('word')
    (d / 'lib').symlink_to(PRELUDE)
    (d / 'a.chyp').write_text(FILE)
    prog = load(str(d / 'a.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog).call


def test_wrap_is_twos(call):
    sizes = [*range(-2, 70), 100, 127, 128, 129, 65535, 65536, 65537, 70000]
    for n in sizes:
        h = 1 << n - 1 if n > 0 else 1
        for x in {k * h + d for k in (-5, -4, -3, -2, -1, 0, 1, 2, 3, 4) for d in (-2, -1, 0, 1, 2)}:
            assert call('by.twos', [n, x]) == call('by.wrap', [n, x]), (n, x)


def test_the_size_of_a_register(call):
    assert call('size', []) == WORD == 64
    for n in range(1, 130):
        assert call('word.half', [n]) == holding.half(n) and call('word.top', [n]) == holding.half(n) - 1


@pytest.mark.parametrize('bits', [1, 2, 3])
def test_never_at_small_sizes(call, bits):
    """All ranges of numbers of this many bits. `never` says 1 where no sum fits at all, and where one of the theorems says so: not more and not less."""
    h = holding.half(bits)
    ranges = [(a, b) for a in range(-h, h) for b in range(a, h)]
    signs = {4: 'by.add', 5: 'by.sub', 7: 'by.mul'}
    fits = {v: call('by.wrap', [bits, v]) == v for v in range(-2 * h * h - 9, 2 * h * h + 9)}
    seen = {k: set() for k in signs}
    with backend('both'):
        for box, (x, y) in itertools.product(signs, itertools.product(ranges, ranges)):
            both = [call(signs[box], [b, a] if box == 5 else [a, b]) for a in range(x[0], x[1] + 1) for b in range(y[0], y[1] + 1)]
            found = holding.never(box, x, y, bits)
            assert found == (not any(fits[v] for v in both)), (box, x, y)
            seen[box].add(found)
    assert all(s == {0, 1} for s in seen.values())


@pytest.mark.parametrize('bits', [8, 16, 32, 64, 128])
def test_never_is_the_theorems(bits):
    """At the sizes of real words: `never` says 1 exactly where the bound that a theorem names is outside. Source first: a difference is y - x."""
    h = holding.half(bits)
    ends = [-h, 1 - h, -(1 << bits // 2), -3, -1, 0, 1, 2, 1 << bits // 2 - 1, h // 2, h - 1]
    ranges = [(a, b) for a in ends for b in ends if a <= b]
    for x, y in itertools.product(ranges, ranges):
        assert holding.never(4, x, y, bits) == (x[0] + y[0] >= h or x[1] + y[1] < -h)
        assert holding.never(5, x, y, bits) == (y[0] - x[1] >= h or y[1] - x[0] < -h)
        high = x[0] >= 0 <= y[0] and x[0] * y[0] >= h or x[1] <= 0 >= y[1] and x[1] * y[1] >= h
        low = x[1] <= 0 <= y[0] and x[1] * y[0] < -h or x[0] >= 0 >= y[1] and x[0] * y[1] < -h
        assert holding.never(7, x, y, bits) == (high or low), (x, y)
