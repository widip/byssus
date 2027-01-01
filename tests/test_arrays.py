"""Arrays as values: what they mean in the Python runtime, their laws, and native programs with them."""
import os
import random
import shutil
import time

import pytest

from byssus.check import check_file, quick
from byssus.cli import main
from byssus.diagram import Diagram, term
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from test_native import EXAMPLES, HERE, HIGH, PRELUDE, native, needs_tools, reference


def lst(xs):
    v = 0
    for x in reversed(xs):
        v = (x, v)
    return v


@pytest.fixture
def folder(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


def write(folder, name, text, native_too=True):
    (folder / f'{name}.chyp').write_text(f'import lib.run\nimport lib.array{"_native" * native_too}\n{text}\n')
    return str(folder / f'{name}.chyp')


def runtime(path):
    prog = load(path)
    assert not prog.errors, prog.errors
    rt = Runtime(prog)
    return rt, lambda name, *args: deeply(lambda: rt.call(name, list(args)))


def test_meaning(folder):
    rt, call = runtime(write(folder, 'm', 'gen quote.sq : 0 -> 1\ndef sq = copy ; mul\ndef keep = quote.sq * id ; array.map', False))
    rng = random.Random(1)
    for _ in range(60):
        n = rng.randrange(6)
        b, c = ([rng.randrange(-9, 10) for _ in range(n)] for _ in range(2))
        i, k = rng.randrange(-2, 8), rng.randrange(-5, 6)
        assert call('array.add', lst(b), lst(c)) == lst([x + y for x, y in zip(b, c)])
        assert call('array.sub', lst(b), lst(c)) == lst([x - y for x, y in zip(b, c)])
        assert call('array.mul', lst(b), lst(c)) == lst([x * y for x, y in zip(b, c)])
        assert call('array.add', lst(b), lst([*c, 1])) == 0                    # they do not fit together
        assert call('array.times', k, lst(b)) == lst([k * x for x in b])
        assert call('keep', lst(b)) == lst([x * x for x in b])
        assert call('array.sum', lst(b)) == sum(b)
        assert call('array.size', lst(b)) == n
        assert call('array.stored', lst(b)) == lst(b)
        assert call('array.at', lst(b), i) == (b[i] if 0 <= i < n else 0)
        assert call('array.put', lst(b), i, k) == lst([k if j == i else x for j, x in enumerate(b)])
        assert call('array.make', i, rt.quotes['sq']) == lst([j * j for j in range(i)])
    assert call('array.stored', lst(['a', 4, (1, 2)])) == lst([0, 4, 0])


def scans(f, xs):
    out = []
    for x in xs:
        out.append(f(out[-1], x) if out else x)
    return out


def taken(k, xs, pad=0):
    padded = xs + [pad] * (abs(k) - len(xs)) if k >= 0 else [pad] * (-k - len(xs)) + xs
    return padded[:k] if k >= 0 else padded[len(padded) + k:]


def test_boxes_of_apl(folder):
    rt, call = runtime(write(folder, 'm', 'gen quote.less : 0 -> 1\ndef less = sub', False))
    less, rng = rt.quotes['less'], random.Random(3)
    for _ in range(80):
        b, c = ([rng.randrange(-9, 10) for _ in range(rng.randrange(6))] for _ in range(2))
        k = rng.randrange(-8, 9)
        assert call('array.reverse', lst(b)) == lst(b[::-1])
        assert call('array.take', k, lst(b)) == lst(taken(k, b))
        assert call('array.take.or', 7, k, lst(b)) == lst(taken(k, b, 7))
        assert call('array.drop', k, lst(b)) == lst(b[k:] if k >= 0 else b[:k])
        assert call('array.outer', less, lst(b), lst(c)) == lst([x - y for x in b for y in c])
        assert call('array.scan', less, lst(b)) == lst(scans(lambda x, y: x - y, b))
        assert call('array.highs', lst(b)) == lst(scans(max, b)) and call('array.lows', lst(b)) == lst(scans(min, b))
        assert call('array.highest', lst(b)) == max(b, default=0) and call('array.lowest', lst(b)) == min(b, default=0)
    assert call('array.scan', less, lst([4, 'a', (1, 2), 1])) == lst([4, 4, 4, 3])       # what is not a number counts as 0
    assert call('array.reverse', lst(['a', 1])) == lst([1, 0])


def rows(sizes, b):
    """b cut in rows: a size below 0 counts as 0, and a row ends where b ends"""
    out, at = [], 0
    for n in sizes:
        out.append(b[at:at + max(n, 0)])
        at += len(out[-1])
    return out


def test_folds_of_rows(folder):
    rt, call = runtime(write(folder, 'm', 'gen quote.less : 0 -> 1\ndef less = sub', False))
    rng = random.Random(4)
    for _ in range(80):
        sizes, b = [rng.randrange(-1, 5) for _ in range(rng.randrange(5))], [rng.randrange(-9, 10) for _ in range(rng.randrange(9))]
        cut = rows(sizes, b)
        assert call('array.fold.rows', rt.quotes['less'], 7, lst(sizes), lst(b)) == lst([7 - sum(r) for r in cut])
        assert call('array.rows.end', len(sizes), lst(sizes), len(b)) == sum(map(len, cut))
        assert call('array.rows.flat', rt.quotes['less'], 7, len(sizes), lst(sizes), len(b), lst(b)) == 7 - sum(map(sum, cut))


def product(k, p, q, b, c):
    """What array.matmul is, with lists of Python."""
    k, p, q = (max(n, 0) for n in (k, p, q))
    if not k * p * q or len(c) != k * p * q or len(b) % (k * p):
        return []
    r = len(b) // (k * p)
    return [sum(b[(m * r + i) * p + s] * c[(m * p + s) * q + j] for s in range(p)) for m in range(k) for i in range(r) for j in range(q)]


def matrices(rng, k, p, q, s):
    """Numbers for b, c and d: most of them fit together."""
    k, p, q, s = (max(n, 0) for n in (k, p, q, s))
    sizes = [k * p * rng.choice([0, 1, 1, 2, 3]), k * p * q, k * q * s]
    if rng.random() < .25:
        sizes[rng.randrange(3)] += rng.choice([1, 2])
    return [[rng.randrange(-9, 10) for _ in range(n)] for n in sizes]


def some_size(rng):
    return rng.choice([1, 1, 2, 2, 3, 3, 0, -1])


def test_products_of_matrices(folder):
    """The meaning, and that all ways to group three of them are the same, where the sizes fit and where they do not."""
    rt, call = runtime(write(folder, 'm', '''
def left = id * id * id * array.matmul * id ; array.matmul
def right = id * id * id * id * array.matmul ; array.matmul''', False))
    rng, full = random.Random(5), 0
    for _ in range(1500):
        k, p, q, s = (some_size(rng) for _ in range(4))
        k2, q2, s2 = (n if rng.random() < .8 else some_size(rng) for n in (k, q, s))
        b, c, d = matrices(rng, k, p, q, s)
        bc, cd = product(k, p, q, b, c), product(k, q, s, c, d)
        assert call('array.matmul', k, p, q, lst(b), lst(c)) == lst(bc)
        three = product(k, q, s, bc, d)
        assert three == product(k, p, s, b, cd)                         # array_matmul_group
        assert call('array.matmul.three', k, p, q, s, lst(b), lst(c), lst(d)) == lst(three)
        full += len(three) > 0
        given = [k, p, q, lst(b), lst(c), lst(d)]
        assert call('left', k2, q2, s, *given) == call('array.matmul.from.left', k2, q2, s, *given) == lst(product(k2, q2, s, bc, d))
        assert call('right', k2, p, s2, lst(b), k, q, s, lst(c), lst(d)) == call('array.matmul.from.right', k2, s2, s, *given) == (
            lst(product(k2, p, s2, b, cd)))
    assert full > 200
    assert call('array.matmul.fewer', 100, 1, 100, 1) == 1 and call('array.matmul.fewer', 1, 100, 1, 100) == 0      # r, p, q, s


def test_laws_are_checked():
    report = quick(lambda: check_file(os.path.join(HERE, '..', 'examples', 'native', 'lib', 'array_laws.chyp')))
    assert report.ok and {p.name for p in report.proofs} >= {
        'array_old_b', 'array_old_b_same', 'array_add_at', 'array_reverse_size', 'array_reverse_at', 'array_reverse_twice', 'array_outer_size'}


def test_laws_on_arrays(folder):
    """`check` tries the laws on any values. Here with arrays, mostly of the same size."""
    text = 'import lib.array_laws\n'
    rules = ('size_sized', 'at_sized', 'size_stored', 'at_stored', 'add_turn', 'add_group', 'mul_turn', 'mul_group', 'times_add', 'size_count', 'sizes_count', 'at_number',
             'at_place', 'at_inside', 'run_reverse_at', 'run_take_at', 'reverse_add', 'reverse_take', 'reverse_drop', 'take_drop', 'outer_sum',
             'scan_times', 'scan_add', 'rows_sum', 'matmul_group', 'matmul_three', 'matmul_left', 'matmul_right')
    prog = load(os.path.join(HERE, '..', 'examples', 'native', 'lib', 'array_laws.chyp'))
    kinds = {'size_sized': 'nf', 'at_sized': 'nfi', 'size_stored': 'a', 'at_stored': 'ai', 'add_turn': 'aa', 'add_group': 'aaa',
             'mul_turn': 'aa', 'mul_group': 'aaa', 'times_add': 'naa', 'size_count': 'a', 'sizes_count': 'aa', 'at_number': 'ai', 'at_place': 'ai',
             'at_inside': 'ai', 'run_reverse_at': 'pi', 'run_take_at': 'pi', 'reverse_add': 'aa', 'reverse_take': 'ka', 'reverse_drop': 'ka',
             'take_drop': 'ka', 'outer_sum': 'aa', 'scan_times': 'ka', 'scan_add': 'aa', 'rows_sum': 'aa',
             'matmul_group': 'mmmmaaa', 'matmul_three': 'mmmmaaa', 'matmul_left': 'mmmmmmaaa', 'matmul_right': 'mmmammmaa'}
    for r in rules:
        rule = prog.state.rules['array_' + r]
        text += f'def left.{r} = {term(rule.lhs)}\ndef right.{r} = {term(rule.rhs)}\n'
    (folder / 'both.chyp').write_text(text)
    rt, call = runtime(str(folder / 'both.chyp'))
    rng = random.Random(2)
    for r in rules:
        for _ in range(40):
            n = rng.randrange(5)
            make = {'n': lambda: rng.randrange(-2, 6), 'i': lambda: rng.randrange(-2, 7), 'f': lambda: ('op', rng.choice(['fst', 'pairp', 'add'])) if
                    rng.random() < .3 else rt.quotes['array.count'],
                    'a': lambda: lst([rng.randrange(-9, 10) for _ in range(n + (rng.random() < .1))])}
            make['m'] = lambda: rng.choice([1, 1, 1, 2, 0, -1])
            make['k'], make['p'] = lambda: rng.randrange(-7, 8), lambda: (make['i'](), make['a']())
            args = [make[k]() for k in kinds[r]]
            assert call('left.' + r, *args) == call('right.' + r, *args), (r, args)


@needs_tools
def test_examples(folder, capsys):
    for name in ('add', 'axpy'):
        shutil.copy(os.path.join(EXAMPLES, name + '.chyp'), folder)
        path = str(folder / f'{name}.chyp')
        assert main(['compile', path]) == 0
        for args in ([1, 2, 3, 10, 20, 30], [], [5, -7], [1], [HIGH, 1], [HIGH - 3, 1], ['x', 1], list(range(-40, 40))):
            args = [str(a) for a in args]
            got = native(path, *args)
            if HIGH - 3 not in map(int, (a for a in args if a != 'x')) and str(HIGH) not in args:
                assert got == reference(path, *args)
        assert b'does not fit' in native(path, str(HIGH), '1')[2]
    assert native(str(folder / 'add.chyp'), '1', '2', '3', '10', '20', '30') == (0, b'(11 22 33)\n', b'')
    # one loop for 3 * b + c, and it reads the two arrays directly
    text = (folder / 'build' / 'axpy.s').read_text()
    assert text.count('# counted.more (') == 1 and 'array.times:' not in text
    loop = text.split('.Lcounted.more:')[1].split('.Lcounted.end:')[0]
    assert loop.count(',8)') == 3 and 'call' not in loop


@needs_tools
def test_a_program_that_uses_arrays_in_every_way(folder):
    strict(folder)
    path = write(folder, 'ways', '''
gen quote.dec : 0 -> 1
gen quote.yes : 0 -> 1
gen quote.no : 0 -> 1
gen grow : 1 -> 1
gen quote.grow.more : 0 -> 1
gen quote.grow.end : 0 -> 1
def dec = id * n.1 ; sub
def yes = quote.dec * id ; array.map
def no = copy ; array.mul
# --- the same array again and again: (rounds . array) -> array + array + ...
def grow.end = snd
def grow.more = unpair ; (id * n.1 ; sub) * (copy ; array.add) ; cons ; grow
def grow = copy ; (fst * quote.grow.more * quote.grow.end ; ite) * id ; run
# --- one of two programs, or one of two arrays, that is only known when the program runs
def pick = copy ; ((id * n.0 ; array.at) * quote.yes * quote.no ; ite) * id ; run
def one = copy * id ; (id * n.1 ; array.at) * id * id ; ite
def differ = copy * copy ; id * sw * id ; eq * (array.stored * id ; eq) ; cons
def lists = copy ; fst * (snd ; pairp) ; cons
def all = copy * copy ; sw[0, 2, 1, 3] ; one * (copy * copy ; sw[0, 2, 1, 3] ; differ * (array.add ; copy ; pick * (copy ; lists * (n.2 * id ; cons ; grow) ; cons) ; cons) ; cons) ; cons
def main = two.arrays ; all * id ; print.value
''')
    assert main(['compile', path]) == 0
    for args in ((), (1, 2), (0, 5, 0, 5), (1, 2, 3, 4), (3, 0, 7, 9), (1, 1, 1, 1, 1, 2), (0, 0)):
        args = [str(a) for a in args]
        assert native(path, *args) == reference(path, *args)


def moved(rng):
    """A diagram from an array to one of the same size, with the boxes of APL."""
    k = rng.choice(['n.1', 'n.2', 'n.m2', 'n.7'])
    f = rng.choice(['quote.array.minus', 'quote.array.plus', 'quote.f.two'])
    return rng.choice([
        'array.reverse', 'array.reverse', f'{f} * id ; array.scan', f'{f} * id ; array.scan',
        f'copy ; array.size * ({k} * id ; array.drop) ; array.take',
        f'copy ; ({k} * id ; array.take ; array.sum ; id * n.7 ; mod) * id ; array.times',
        f'copy ; copy * id ; id * array.reverse * ({f} * id ; array.scan) ; id * array.{rng.choice(["add", "sub"])} ; array.sub',
        f'copy ; array.size * (copy ; ({k} * id ; array.take) * (n.1 * id ; array.drop) ; {f} * id * id ; array.outer) ; array.take'])


def expression(rng, depth, apl=False):
    """A diagram from two arrays to one."""
    if depth == 0:
        return rng.choice(['id * del', 'del * id'])
    r = rng.random()
    a = expression(rng, depth - 1, apl)
    if apl and r < .45:
        return f'(({a}) ; {moved(rng)})'
    if r < .5:
        b = expression(rng, rng.randrange(depth), apl)
        return f'(copy * copy ; sw[0, 2, 1, 3] ; ({a}) * ({b}) ; array.{rng.choice(["add", "sub", "mul"])})'
    if r < .6:
        return f'(({a}) ; n.{rng.randrange(4)} * id ; array.times)'
    if r < .7:
        return f'(({a}) ; quote.f * id ; array.map)'
    if r < .8:
        return f'(({a}) ; id * n.{rng.randrange(3)} * n.7 ; array.put)'
    if r < .87:
        return f'(({a}) ; array.stored)'
    if r < .94:
        return f'(({a}) ; copy ; (array.sum ; id * n.5 ; mod) * id ; array.times)'
    return f'(({a}) ; array.size * quote.f ; array.make)'


def strict(folder):
    """Spoil the numbers of a row that is freed, so that reading it later gives something wrong, and end the
    process if a row is given back more often than it was handed on."""
    path = folder / 'lib' / 'array_native.chyp'
    text = path.read_text()
    release = 'def heap.array.release = unpair ; '
    less = 'def heap.array.less = unpair ; '
    assert text.count(release) == text.count(less) == 1
    # an empty row has no first number: then the word before it, which nothing uses
    first = 'copy * copy ; id * ((id * n.m24 ; add) * id ; heap.word ; n.1 * id ; lt ; id * n.0 * n.m8 ; ite) * id ; add * id'
    text = text.replace(release, 'gen n.24 : 0 -> 1\n' + release +
                        'copy * id ; id * (copy * id ; id * (' + first + ' ; id * n.32 * id ; heap.store) ; (id * n.m32 ; add) * n.0 * id ; heap.store) ; ')
    text = text.replace(less, less + 'copy * copy ; id * sw * id ; (heap.array.count ; id * n.1 ; lt) * id * id ; (id * n.0 * id ; ite) * id ; ')
    path.write_text(text)


@needs_tools
def test_memory_is_used_again(folder):
    path = write(folder, 'rounds', '''
gen quote.same.number : 0 -> 1
gen rounds : 1 -> 1
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
def same.number = id
def rounds.end = snd ; snd ; array.sum
def rounds.more = unpair ; (id * n.1 ; sub) * unpair ; id * copy * id ; id * id * (array.add ; array.stored) ; id * cons ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
def main = two.arguments ; (id * (id * quote.same.number ; array.make ; array.stored ; copy ; cons) ; cons ; rounds) * id ; print
''')
    assert main(['compile', path]) == 0
    assert 'heap.array.store.over:' in (folder / 'build' / 'rounds.s').read_text()             # into a itself
    assert native(path, '1000', '1000000')[1] == f'{1001 * sum(range(10**6))}\n'.encode()      # 8 GB in all


@needs_tools
@pytest.mark.parametrize('seed', range(8))
def test_random_programs_with_loops(folder, seed):
    strict(folder)
    rng = random.Random(100 + seed)
    two = 'copy * copy ; sw[0, 2, 1, 3]'
    path = write(folder, 'some', f'''
gen n.3 : 0 -> 1
gen n.4 : 0 -> 1
gen n.5 : 0 -> 1
gen n.7 : 0 -> 1
gen quote.f : 0 -> 1
gen loop : 1 -> 1
gen deep : 1 -> 1
gen quote.loop.more : 0 -> 1
gen quote.loop.end : 0 -> 1
gen quote.deep.more : 0 -> 1
gen quote.deep.end : 0 -> 1
gen quote.one : 0 -> 1
gen quote.other : 0 -> 1
gen quote.look : 0 -> 1
let small = quote.f * id ; array.map
def f = copy ; (id * n.3 ; mod) * id ; sub ; id * n.7 ; mod
# --- each number of b, and one from another place of b: b may not be written over here
def look = id * (copy ; (id * n.3 ; mod) * id) ; array.at * id ; sub
let around = copy ; (quote.look * id ; pev) * id ; array.map
def one = unpair ; ({expression(rng, 2)}) ; around
def other = unpair ; {expression(rng, 1)}
def either = {two} ; (del * id ; id * n.0 ; array.at ; id * n.2 ; mod) * cons ; (id * quote.one * quote.other ; ite) * id ; run ; small
# (rounds . (b . c)), b and c change in every round
def loop.end = snd ; unpair ; {expression(rng, 1)}
def loop.more = unpair ; (id * n.1 ; sub) * (unpair ; {two} ; (({expression(rng, 2)}) ; small ; array.stored) * either ; cons) ; cons ; loop
def loop = copy ; (fst * quote.loop.more * quote.loop.end ; ite) * id ; run
# the same, with something left to do after the call
def deep.end = snd ; fst
def deep.more = unpair ; (id * n.1 ; sub) * copy ; id * id * (unpair ; either) ; (cons ; deep) * id ; {rng.choice(['id * id', 'sw'])} ; array.add ; small
def deep = copy ; (fst * quote.deep.more * quote.deep.end ; ite) * id ; run
def all = cons ; copy ; (n.5 * id ; cons ; loop) * (n.4 * id ; cons ; deep) ; cons
def main = two.arrays ; all * id ; print.value
''')
    assert main(['compile', path]) == 0
    for n in (0, 1, 2, 3, 6):
        args = [str(rng.randrange(-6, 7)) for _ in range(2 * n)]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
@pytest.mark.parametrize('seed', range(8))
def test_random_programs(folder, seed):
    strict(folder)
    rng = random.Random(seed)
    path = write(folder, 'some', f'''
gen n.5 : 0 -> 1
gen n.7 : 0 -> 1
gen quote.f : 0 -> 1
def f = copy ; (id * n.3 ; mod) * id ; sub
def e = {expression(rng, 3)}
def g = {expression(rng, 2)}
def main = two.arrays ; (copy * copy ; sw[0, 2, 1, 3] ; e * g ; copy * id ; id * (array.add ; copy ; id * array.sum ; cons) ; cons) * id ; print.value
''')
    assert main(['compile', path]) == 0
    for n in (0, 1, 2, 3, 5):
        args = [str(rng.randrange(-6, 7)) for _ in range(2 * n)]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
@pytest.mark.parametrize('seed', range(10))
def test_random_programs_of_apl(folder, seed):
    """Reversed, shortened, scanned and multiplied out, while others still need the same arrays."""
    strict(folder)
    rng = random.Random(1300 + seed)
    path = write(folder, 'some', f'''
gen n.7 : 0 -> 1
gen n.m2 : 0 -> 1
gen quote.f : 0 -> 1
gen quote.f.two : 0 -> 1
def f = copy ; (id * n.3 ; mod) * id ; sub
def f.two = (id * n.2 ; mul) * id ; sub
def e = {expression(rng, 3, True)}
def g = {expression(rng, 2, True)}
def main = two.arrays ; (copy * copy ; sw[0, 2, 1, 3] ; e * g ; copy * id ; id * (array.add ; copy ; id * array.sum ; cons) ; cons) * id ; print.value
''')
    assert main(['compile', path]) == 0
    for n in (0, 1, 2, 3, 5, 9):
        args = [str(rng.randrange(-6, 7)) for _ in range(2 * n)]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
def test_a_sum_that_is_worked_out_needs_no_cut(folder):
    """x - 0 is x, so nothing is left there for `wrap` to be one instruction with."""
    path = write(folder, 'some', 'gen n.7 : 0 -> 1\ndef main = two.arrays ; (del * id ; copy ; (n.7 * id ; array.take ; array.sum) * id ; array.times) * id ; print.value\n')
    assert main(['compile', path]) == 0
    for args in ('1 2 3 4', '', '1 -2 3 4 5 -6', ' '.join(map(str, range(18)))):
        assert native(path, *args.split()) == reference(path, *args.split()), args


@needs_tools
@pytest.mark.parametrize('body', [
    'copy ; WIDE * id ; quote.array.plus * id * id ; array.outer',
    'copy ; id * WIDE ; quote.array.plus * id * id ; array.outer',
    'copy ; WIDE * WIDE ; quote.array.plus * id * id ; array.outer',
    # the program has three numbers in it
    'copy ; (copy ; array.sum * (copy ; array.size * (id * n.1 ; array.at))) * (copy ; WIDE * id) ; '
    'quote.f * id * id * id * id * id ; pev * id * id * id * id ; pev * id * id * id ; pev * id * id ; array.outer',
    'WIDE ; quote.array.plus * id ; array.scan',
], ids=['first', 'second', 'both', 'program', 'scan'])
def test_expressions_of_many_arrays(folder, body):
    """A loop has room for eight numbers. An array that needs more goes in memory first, and isn't lost."""
    wide = 'id'
    for k in range(1, 5):
        wide = f'(copy ; {wide} * (n.{k} * id ; array.times ; array.stored) ; array.add)'
    path = write(folder, 'wide', f'''
gen quote.f : 0 -> 1
def f = id * id * id * mul ; id * id * add ; id * sub ; add
def main = one.array ; ({body.replace('WIDE', wide)}) * id ; print.array
''')
    assert main(['compile', path]) == 0
    for args in ('', '7', '4 5', '1 2 3 10 20 30'):
        assert native(path, *args.split()) == reference(path, *args.split()), args


@needs_tools
@pytest.mark.parametrize('seed', range(4))
def test_loops_put_together(folder, seed):
    """array.fold of what array.scan, array.outer or array.take gives, with programs for which the order matters. The first
    number says how many array.take takes, so that is only known when the program runs."""
    strict(folder)
    rng = random.Random(2100 + seed)
    f = [rng.choice(['quote.array.minus', 'quote.f', 'quote.pairs', 'quote.last']) for _ in range(8)]
    start = [rng.choice(['n.0', 'n.7', 'n.0 * n.7 ; cons']) for _ in f]
    change = rng.choice(['id', 'array.reverse', 'n.3 * id ; array.times', 'copy ; array.add', 'n.m2 * id ; array.drop'])
    more = rng.choice(['id', 'array.stored', 'n.2 * id ; array.times', 'array.reverse', 'n.4 * id ; array.take'])

    def fold(k, array):
        return f'({f[k]} * ({start[k]}) * ({array}) ; array.fold)'
    path = write(folder, 'folds', f'''
gen n.4 : 0 -> 1
gen n.7 : 0 -> 1
gen n.m2 : 0 -> 1
gen n.100 : 0 -> 1
gen quote.f : 0 -> 1
gen quote.pairs : 0 -> 1
gen quote.last : 0 -> 1
def f = (id * n.3 ; mul ; id * n.100 ; mod) * id ; sub
def last = del * id
def pairs = cons
def from.scan = ({change}) ; copy ; {fold(0, 'quote.array.minus * id ; array.scan')} * {fold(1, f'quote.f * id ; array.scan ; {more}')} ; cons
def from.outer = copy ; id * ({change}) ; copy * copy ; sw[0, 2, 1, 3] ; {fold(2, 'quote.array.minus * id * id ; array.outer')} * {fold(3, 'quote.f * id * id ; array.outer')} ; cons
def from.take = id * ({change}) ; copy * copy ; sw[0, 2, 1, 3] ; {fold(4, 'array.take')} * (array.take ; copy ; id * {fold(5, 'id')} ; cons) ; cons
def few = copy ; {fold(6, 'n.3 * id ; array.take ; quote.f * id ; array.scan')} * {fold(7, 'n.m2 * id ; array.take ; copy ; quote.f * id * id ; array.outer')} ; cons
def all = id * copy ; from.take * (copy ; copy * copy ; (from.scan * from.outer ; cons) * (few * array.sum ; cons) ; cons) ; cons
def main = one.array ; (copy ; (id * n.0 ; array.at) * (n.1 * id ; array.drop ; array.stored) ; all) * id ; print.value
''')
    assert main(['compile', path]) == 0
    text = (folder / 'build' / 'folds.s').read_text()
    assert '# heap.array.scan.fold.more (' in text and '# heap.array.outer.fold.more (' in text
    for n in (0, 1, 2, 3, 6, 11):
        for k in (0, 2, 4, 14, -1, -4, -13):
            args = [str(k), *(str(rng.randrange(-6, 7)) for _ in range(n))]
            assert native(path, *args) == reference(path, *args), args


@needs_tools
@pytest.mark.parametrize('seed', range(3))
def test_loops_over_rows(folder, seed):
    """array.fold of what array.fold.rows gives, and its numbers, with programs for which the order matters."""
    strict(folder)
    rng = random.Random(3100 + seed)
    names = ['quote.array.minus', 'quote.f', 'quote.array.plus', 'quote.array.product', '(n.7 ; quote.g * id ; pev)']
    f, start = [rng.choice(names) for _ in range(6)], [rng.choice(['n.0', 'n.1', 'n.7']) for _ in range(6)]
    sizes = rng.choice(['id', 'array.reverse', 'copy ; array.add'])
    change = rng.choice(['id', 'array.reverse', 'n.3 * id ; array.times', 'n.m2 * id ; array.drop'])

    def folded(k):
        return f'({f[k]} * {start[k]} * ({sizes}) * ({change}) ; array.fold.rows)'
    path = write(folder, 'rows', f'''
gen n.7 : 0 -> 1
gen n.m2 : 0 -> 1
gen n.100 : 0 -> 1
gen quote.f : 0 -> 1
gen quote.g : 0 -> 1
gen quote.pairs : 0 -> 1
def f = (id * n.3 ; mul ; id * n.100 ; mod) * id ; sub
def g = id * (id * n.100 ; mod) * id ; id * add ; sub
def pairs = cons
let two = copy * copy ; id * sw * id
def sums = quote.array.plus * n.0 * (quote.array.plus * n.0 * id * id ; array.fold.rows) ; array.fold
def products = quote.array.product * n.7 * (quote.array.product * n.1 * ({sizes}) * id ; array.fold.rows) ; array.fold
def rest = two ; ({folded(0)} ; copy ; array.sum * id ; cons) * ({f[1]} * {start[1]} * {folded(2)} ; array.fold) ; cons
def pairs.too = two ; (quote.pairs * n.7 * {folded(3)} ; array.fold) * ({f[4]} * n.1 * {folded(5)} ; array.fold) ; cons
def all = two ; (two ; sums * products ; cons) * (two ; rest * pairs.too ; cons) ; cons
def main = one.array ; (copy ; (id * n.0 ; array.at ; copy) * (n.1 * id ; array.drop ; array.stored ; copy) ; id * sw * id ; array.take * array.drop ; all) * id ; print.value
''')
    assert main(['compile', path]) == 0
    assert '# heap.array.rows.flat (' in (folder / 'build' / 'rows.s').read_text()
    for k in (0, 1, 2, 3, 5):
        for n in (0, 1, 4, 9):
            args = [str(k), *(str(rng.randrange(-1, 4)) for _ in range(k)), *(str(rng.randrange(-3, 4)) for _ in range(n))]
            assert native(path, *args) == reference(path, *args), args


@needs_tools
def test_one_loop_over_rows_stops_where_the_rows_do(folder):
    """One loop meets other sums on its way. If one of them does not fit, the rows are added one by one, so an answer is not lost."""
    path = write(folder, 'sums', '''
def sums = quote.array.plus * n.0 * (quote.array.plus * n.0 * id * id ; array.fold.rows) ; array.fold
def main = one.array ; (copy ; (id * n.0 ; array.at ; copy) * (n.1 * id ; array.drop ; array.stored ; copy) ; id * sw * id ; array.take * array.drop ; sums) * id ; print
''')
    assert main(['compile', path]) == 0
    # one pass over the numbers, with one addition and nothing else for each
    loops = [p for p in (folder / 'build' / 'sums.s').read_text().split('heap.array.rows.flat:')[1].split('\n\n') if '# counted.more ' in p]
    assert [x.split()[0] for x in loops[0].split(':\n')[-1].splitlines()] == ['movq', 'addq', 'jo', 'addq', 'cmpq', 'jl']
    big = 2**63 - 1

    def fits(sizes, b):
        total = 0
        for row in rows(sizes, b):
            here = 0
            for x in row:
                here += x
                if not -big - 1 <= here <= big:
                    return None
            total += here
            if not -big - 1 <= total <= big:
                return None
        return total
    rng, lost = random.Random(8), 0
    given = [([1, 2], [big, 1, -1]), ([1, 1], [big, 1]), ([2, 1], [big, 1, -1]), ([1, 2, 1], [-big, -5, 4, 1])]
    given += [([rng.randrange(4) for _ in range(3)], [rng.choice([big, -big, big // 2, 5, -7]) for _ in range(rng.randrange(8))]) for _ in range(40)]
    for sizes, b in given:
        status, out, err = native(path, *map(str, [len(sizes), *sizes, *b]))
        want = fits(sizes, b)
        assert (status, out) == ((0, b'%d\n' % want) if want is not None else (1, b'')), (sizes, b, err)
        lost += want is None
    assert 5 < lost < 40


@needs_tools
def test_a_row_of_a_matrix_is_read_in_three_loops(folder):
    """array.take of array.drop or of array.reverse reads the numbers that are there without asking for each one."""
    path = write(folder, 'part', '''
gen n.7 : 0 -> 1
def part = (id * n.7 ; mul) * id ; array.drop ; n.7 * id ; array.take ; array.sum
def back = id * array.reverse ; array.take ; quote.array.minus * n.0 * id ; array.fold
def main = one.array ; (copy ; (id * n.0 ; array.at ; copy) * copy ; id * sw * id ; part * back ; cons) * id ; print.value
''')
    assert main(['compile', path]) == 0
    assert 'array.at' not in (folder / 'build' / 'part.s').read_text().split('part:')[1].split('back:')[0].replace('array.at.or', '')
    for args in ([], [0], [1, *range(30)], [2, *range(16)], [-1, 4, 5], [3, 1], [-30, 2, 9]):
        args = [str(a) for a in args]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
def test_the_largest_number_as_a_counter(folder):
    """There is no overflow check where a counter was just tested, and one everywhere else."""
    path = write(folder, 'count', '''
gen count : 1 -> 1
gen quote.count.more : 0 -> 1
gen quote.count.end : 0 -> 1
def count.more = unpair ; (id * n.1 ; add) * unpair ; id * id * (id * n.1 ; add) ; id * cons ; cons ; count
def count.end = snd ; snd
def count = copy ; ((copy ; fst * (snd ; fst) ; lt) * quote.count.more * quote.count.end ; ite) * id ; run
def main = two.arguments ; (copy * id ; id * sw ; id * id * id ; id * cons ; cons ; count) * id ; print
''')
    assert main(['compile', path]) == 0
    big = 2**63 - 1
    for first, end in ((big - 3, big), (big, big), (big, 5), (-big - 1, -big + 2), (3, 7)):      # the second number is also counted up
        assert native(path, str(first), str(end)) == reference(path, str(first), str(end)), (first, end)
    # one more than a number that is only tested later, and is made in the same piece
    path = write(folder, 'early', '''
gen quote.less : 0 -> 1
gen quote.more : 0 -> 1
def less = fst
def more = snd
def main = two.arguments ; (add ; copy ; id * (copy ; (id * n.1 ; add) * id ; cons) ; (id * n.0 ; lt) * id ; id * quote.less * quote.more * id ; ite * id ; run) * id ; print
''')
    assert main(['compile', path]) == 0
    assert b'does not fit' in native(path, str(big - 1), '1')[2]
    for a, b in ((big - 2, 1), (-5, 1), (-big, 0), (3, 3)):
        assert native(path, str(a), str(b)) == reference(path, str(a), str(b)), (a, b)


@needs_tools
def test_a_scan_is_written_over_its_array(folder):
    """`b` is not needed after its running totals, so there is one array in all. And they are one loop."""
    path = write(folder, 'totals', '''
gen quote.array.count : 0 -> 1
def last = copy ; (array.size ; id * n.1 ; sub) * id ; sw ; array.at
def main = one.argument ; (id * quote.array.count ; array.make ; quote.array.plus * id ; array.scan ; quote.array.plus * id ; array.scan ; last) * id ; print
''')
    assert main(['compile', path]) == 0
    assert 'heap.array.scan.over:' in (folder / 'build' / 'totals.s').read_text()
    n = 10**6
    assert native(path, str(n))[1] == f'{(n - 1) * n * (n + 1) // 6}\n'.encode()
    assert b'does not fit' in native(path, str(2**23))[2]


@needs_tools
def test_memory_runs_out(folder):
    path = write(folder, 'big', '''
gen quote.same.number : 0 -> 1
def same.number = id
def main = one.argument ; (id * quote.same.number ; array.make ; array.stored ; copy ; array.sum * (id * n.3 ; array.at) ; cons) * id ; print.value
''')
    assert main(['compile', path]) == 0
    assert native(path, '1000000') == (0, f'({sum(range(10**6))} . 3)\n'.encode(), b'')
    assert native(path, str(2**27 - 4))[1] == f'({sum(range(2**27 - 4))} . 3)\n'.encode()      # exactly 1 GB
    for n in (2**27 - 3, 2**40, 2**62):
        assert b'no memory left' in native(path, str(n))[2]
    assert native(path, '-5') == (0, b'(0)\n', b'')


ROUNDS = '''
gen quote.first.numbers : 0 -> 1
gen n.7 : 0 -> 1
gen rounds : 1 -> 1
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
def first.numbers = id * n.1 ; add
def rounds.end = snd
# (rounds . a): a(rounds - 1) = 7 * rounds, and so on
def rounds.more = unpair ; (id * n.1 ; sub) * id ; copy * id ; id * copy * id ; id * id * (id * n.7 ; mul) * id ; sw[0, 3, 1, 2] ; id * array.put ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
'''


@needs_tools
def test_one_number_is_changed_in_place(folder):
    """Nobody else needs the array, so each change is one store. With a new array each time this would be 80 GB of stores."""
    strict(folder)
    path = write(folder, 'puts', ROUNDS + '''
def main = one.argument ; (copy ; id * (id * quote.first.numbers ; array.make ; array.stored) ; cons ; rounds ; array.sum) * id ; print
''')
    assert main(['compile', path]) == 0
    start = time.time()
    assert native(path, '100000')[1] == f'{7 * sum(range(100000))}\n'.encode()
    assert time.time() - start < 1


@needs_tools
def test_the_old_array_stays_if_something_needs_it(folder):
    strict(folder)
    path = write(folder, 'old', ROUNDS + '''
# the old array, the changed one, and the old one again after that; a place that does not exist; the same place twice
def twice = id * n.1 * n.7 ; array.put ; id * n.1 * n.3 ; array.put
def none = copy ; (id * n.7 * n.1 ; array.put) * (id * n.m1 * n.1 ; array.put) ; cons
def all = array.stored ; copy ; id * copy ; id * id * copy ; id * id * id * copy ; id * (copy ; array.size * id ; cons ; rounds) * twice * none * id ; id * id * id * cons ; id * id * cons ; id * cons ; cons
def main = two.arrays ; (array.add ; all) * id ; print.value
''')
    assert main(['compile', path]) == 0
    for args in ((), (1, 2), (1, 2, 3, 4), range(20)):
        args = [str(a) for a in args]
        assert native(path, *args) == reference(path, *args)


@needs_tools
@pytest.mark.parametrize('seed', range(8))
def test_random_changes(folder, seed):
    """Changes at places that are only known when the program runs, of arrays that others may still need."""
    strict(folder)
    rng = random.Random(500 + seed)

    def change(depth):                           # two arrays -> an array
        r = rng.random()
        if depth == 0 or r < .15:
            return rng.choice(['id * del', 'del * id'])
        a, b = change(depth - 1), change(rng.randrange(depth))
        if r < .7:                               # the place and the number come from another array, maybe the same one
            return (f'(copy * copy ; sw[0, 2, 1, 3] ; ({a}) * ({b}) ; id * copy ; id * (id * n.{rng.randrange(3)} ; array.at ; id * n.4 ; mod)'
                    f' * (id * n.{rng.randrange(3)} ; array.at) ; array.put)')
        if r < .85:
            return f'(copy * copy ; sw[0, 2, 1, 3] ; ({a}) * ({b}) ; array.{rng.choice(["add", "sub"])})'
        return f'(({a}) ; copy ; (copy ; id * id * n.0 * n.5 ; id * array.put ; array.add) * id ; array.sub)'
    pair = 'copy * copy ; sw[0, 2, 1, 3]'
    path = write(folder, 'some', f'''
gen n.4 : 0 -> 1
gen n.5 : 0 -> 1
gen loop : 1 -> 1
gen quote.loop.more : 0 -> 1
gen quote.loop.end : 0 -> 1
gen quote.low : 0 -> 1
def cut = quote.low * id ; array.map
def low = id * n.5 ; mod
def loop.end = snd
def loop.more = unpair ; (id * n.1 ; sub) * (unpair ; {pair} ; ({change(3)} ; cut) * ({change(2)} ; cut) ; cons) ; cons ; loop
def loop = copy ; (fst * quote.loop.more * quote.loop.end ; ite) * id ; run
def all = {pair} ; ({change(3)}) * (cons ; n.4 * id ; cons ; loop) ; cons
def main = two.arrays ; all * id ; print.value
''')
    assert main(['compile', path]) == 0
    for n in (0, 1, 2, 3, 6):
        args = [str(rng.randrange(-6, 7)) for _ in range(2 * n)]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
def test_a_few_numbers_stay_in_registers(folder):
    path = write(folder, 'pair', '''
gen n.1000003 : 0 -> 1
gen quote.itself : 0 -> 1
gen rounds : 1 -> 1
gen quote.rounds.more : 0 -> 1
gen quote.rounds.end : 0 -> 1
def itself = id
def rounds.end = snd ; id * n.0 ; array.at
# (a b) -> (b a+b)
def step = copy ; id * copy ; (id * n.1 ; array.at) * (id * n.0 ; array.at) * id ; copy * id * id ; id * add * id ; id * (id * n.1000003 ; mod) * id ; sw[2, 0, 1] ; id * n.0 * id * id ; array.put * id ; id * n.1 * id ; array.put
def rounds.more = unpair ; (id * n.1 ; sub) * step ; cons ; rounds
def rounds = copy ; (fst * quote.rounds.more * quote.rounds.end ; ite) * id ; run
def main = one.argument ; (id * (n.2 * quote.itself ; array.make) ; cons ; rounds) * id ; print
''')
    assert main(['compile', path]) == 0
    text = (folder / 'build' / 'pair.s').read_text()
    assert 'heap.array' not in text.split('# rounds.more')[1]              # no array in memory
    for n in (0, 1, 2, 30, 1000):
        a, b = 0, 1
        for _ in range(n):
            a, b = b, (a + b) % 1000003
        assert native(path, str(n)) == (0, f'{a}\n'.encode(), b'')


def small(rng, depth):
    """A diagram from two numbers and an array to an array."""
    if depth == 0 or rng.random() < .1:
        return 'del * del * id'
    a, b = small(rng, depth - 1), small(rng, rng.randrange(depth))
    two = 'copy * copy * copy ; sw[0, 2, 4, 1, 3, 5]'
    return rng.choice([
        f'({two} ; ({a}) * ({b}) ; array.{rng.choice(["add", "sub", "mul"])} ; cut)',
        f'({two} ; ({a}) * id * id * del ; array.put)',                      # a place that is only known when the program runs
        f'(({a}) ; id * n.{rng.randrange(7)} * n.3 ; array.put)',
        f'(copy * id * id ; (id * n.2 ; lt) * ({two} ; ({a}) * ({b})) ; ite)',
        f'(({a}) ; copy ; (id * n.{rng.randrange(7)} ; array.at) * id ; array.times ; cut)'])


@needs_tools
@pytest.mark.parametrize('seed', range(8))
def test_random_small_arrays(folder, seed):
    """Arrays of 0 to 6 numbers, some in registers and some in memory, that meet others."""
    strict(folder)
    rng = random.Random(900 + seed)
    path = write(folder, 'few', f'''
gen n.4 : 0 -> 1
gen n.5 : 0 -> 1
gen n.6 : 0 -> 1
gen n.7 : 0 -> 1
gen quote.low : 0 -> 1
gen quote.twice : 0 -> 1
gen loop : 1 -> 1
gen quote.loop.more : 0 -> 1
gen quote.loop.end : 0 -> 1
def low = id * n.7 ; mod
def cut = quote.low * id ; array.map
def twice = id * n.2 ; mul
def f = {small(rng, 3)}
def g = {small(rng, 2)}
# (rounds . (a number . (an array . another one)))
def loop.end = snd ; snd
def loop.more = unpair ; (id * n.1 ; sub) * (unpair ; id * unpair) ; (copy ; id * copy) * (copy ; id * copy) * id * id ; sw[0, 3, 1, 4, 6, 2, 5, 7] ; id * id * f * g ; id * id * cons ; id * cons ; cons ; loop
def loop = copy ; (fst * quote.loop.more * quote.loop.end ; ite) * id ; run
def all = add ; n.4 * id * (n.{rng.randrange(7)} * quote.twice ; array.make) * (n.{rng.randrange(7)} * quote.twice ; array.make) ; id * id * cons ; id * cons ; cons ; loop ; unpair ; copy * copy ; sw[0, 2, 1, 3] ; cons * array.add ; cons
def main = two.arguments ; all * id ; print.value
''')
    assert main(['compile', path]) == 0
    for args in ((0, 0), (1, 1), (3, 2), (5, -1), (6, 5)):
        args = [str(a) for a in args]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
def test_sieve(folder):
    shutil.copy(os.path.join(EXAMPLES, 'sieve.chyp'), folder)
    path = str(folder / 'sieve.chyp')
    assert main(['compile', path]) == 0
    for n in (-1, 0, 2, 3, 30):
        assert native(path, str(n)) == reference(path, str(n))
    assert native(path, '1000000') == (0, b'78498\n', b'')


@needs_tools
def test_highest_and_padding(folder):
    """The boxes for the larger and the smaller of two, and a take with a number of one's own where the array has no more."""
    path = write(folder, 'high', '''
gen n.9 : 0 -> 1
gen n.m3 : 0 -> 1
def padded = copy ; (n.9 * n.4 * id ; array.take.or ; array.stored) * (n.9 * n.m3 * id ; array.take.or ; array.stored) ; cons
def so.far = copy ; array.highs * array.lows ; array.add ; array.stored
def ends = copy ; array.highest * array.lowest ; cons
def main = one.array ; (copy ; (copy ; padded * so.far ; cons) * ends ; cons) * id ; print.value''')
    assert main(['compile', path]) == 0
    for args in ([], [5], [-5, -7], [3, 1, 4, 1, 5], [2, 2, -9, 8, 0, 1]):
        args = [str(a) for a in args]
        assert native(path, *args) == reference(path, *args), args


@needs_tools
def test_examples_from_apl(folder):
    cases = {'average': ([3, 1, 4, 1, 6], [], [-7, 2]), 'totals': ([3, 1, 4, 1, 5], [], [7]), 'table': ([3], [0], [-2], [9]),
             'weeks': ([3, 1, 4, 1, 5, 9, 2, 6, 5, 3], [], [4], list(range(14)), list(range(22))),
             'water': ([0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 2, 1], [5, 0, 5], [], [1, 2, 3], [3, 0, 1, 0, 2, 4, 1, 3])}
    for name, inputs in cases.items():
        shutil.copy(os.path.join(EXAMPLES, name + '.chyp'), folder)
        path = str(folder / f'{name}.chyp')
        assert main(['compile', path]) == 0
        for args in inputs:
            args = [str(a) for a in args]
            assert native(path, *args) == reference(path, *args), (name, args)
    assert native(str(folder / 'water.chyp'), *'0 1 0 2 1 0 1 3 2 1 2 1'.split())[1] == b'6\n'
    # the last loop of water reads the heights and both arrays of highest walls, one of them from the end, and adds
    assert (folder / 'build' / 'water.s').read_text().split('\nlevel:')[0].count('# array.fold (') == 1
    # the inner loop of table is one multiplication for each number, without a call or a division
    inner = [p for p in (folder / 'build' / 'table.s').read_text().split('\n\n') if 'imulq' in p and '# counted.more ' in p]
    assert len(inner) == 1 and 'call' not in inner[0] and 'idivq' not in inner[0]


def of_matrices(shape, known):
    """A program that finds the sizes in its first array, and the numbers of three arrays one after the other in its second."""
    d = Diagram(2)
    h, x = d.inputs

    def box(name, *args):
        return d.box(name, list(args))[0]
    k, p, q, s, *many = [d.value(known[i]) if known and i < 4 else box('array.at', h, d.value(i)) for i in range(7)]
    arrays = []
    for n in many:
        arrays.append(box('array.take', n, x))
        x = box('array.drop', n, x)
    b, c, e = arrays
    k2 = box('array.at', h, d.value(7)) if shape == 'left of another size' else k

    def matmul(*args):
        return box('array.matmul', *args)
    if shape.startswith('left'):
        r = matmul(k2, q, s, matmul(k, p, q, b, c), e)
    elif shape == 'right':
        r = matmul(k, p, s, b, matmul(k, q, s, c, e))
    elif shape == 'three':
        r = box('array.matmul.three', k, p, q, s, b, c, e)
    else:                                        # all of them, while others still need the same arrays
        r = box('array.add', matmul(k, q, s, matmul(k, p, q, b, c), e), matmul(k, p, s, b, matmul(k, q, s, c, e)))
        twice = matmul(k, p, q, box('array.add', b, b), box('array.reverse', c))
        r = box('cons', box('array.outer', box('quote.array.plus'), r, box('array.take', d.value(2), c)), twice)
    return term(d.graph([box('cons', r, box('array.sum', b))]))


@needs_tools
@pytest.mark.parametrize('shape, known', [('left', None), ('right', None), ('three', None), ('left of another size', None), ('all', None),
                                          ('left', (2, 3, 2, 1)), ('right', (1, 1, 3, 1)), ('three', (3, 2, 1, 2))])
def test_native_products_of_matrices(folder, shape, known, capsys):
    strict(folder)
    rng = random.Random(50)
    path = write(folder, 'some', ''.join(f'gen n.{i} : 0 -> 1\n' for i in range(3, 8)) + f'''
def all = {of_matrices(shape, known)}
def main = two.arrays ; all * id ; print.value''')
    assert main(['compile', path]) == 0
    assert ('so the way with fewer multiplications is taken' in capsys.readouterr().out) == (shape != 'three')
    for _ in range(12):
        k, p, q, s = known or [some_size(rng) for _ in range(4)]
        arrays = matrices(rng, k, p, q, s)
        first, second = [k, p, q, s, *map(len, arrays), rng.choice([k, 1])], [n for a in arrays for n in a]
        n = max(len(first), len(second))
        args = [str(x) for xs in (first, second) for x in [*xs, *[0] * (n - len(xs))]]
        assert native(path, *args) == reference(path, *args), args
