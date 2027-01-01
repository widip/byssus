"""`byssus compile` divides by a known number with a product and shifts, and uses the test of a test at once."""
import random
import re
import shutil
import subprocess

import pytest
from test_o3_rules import TOP, numbers, rules

from byssus.cli import main
from byssus.numbers import magic, power_of_two
from byssus.specialize import PRELUDE
from byssus.x86.build import Rejected
from byssus.x86.dividing import LEAST, MOST, Dividing
from byssus.x86.moves import left_over
from byssus.files import loaded

DIVISORS = [2, 3, 5, 6, 7, 8, 10, 60, 100, 128, 400, 641, 2**32 + 1, 2**61, 2**62, TOP - 25, TOP - 1]


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


def built(work, text, name='p'):
    (work / f'{name}.chyp').write_text(text)
    assert main(['compile', str(work / f'{name}.chyp')]) == 0
    return (work / 'build' / f'{name}.s').read_text()


def printed(work, *args, name='p'):
    return subprocess.run([str(work / 'build' / name), *map(str, args)], capture_output=True, text=True).stdout


def test_the_rules_hold():
    rt, both = rules('arithmetic/floor')
    rng = random.Random(1)
    fits = 0
    for d in [*DIVISORS, 1, TOP, TOP + 5, *(rng.getrandbits(62) >> rng.randrange(60) or 9 for _ in range(12))]:
        for x in numbers(d, rng):
            if d > 1 and (found := magic(d, True)):
                for off in (0, 1, -1):
                    args = [d, found[0] + off, found[1]]
                    fits += rt.call('x86_fits_div', args)
                    assert len(set(both('floor_by_magic', [x, *args]))) == 1, (x, args)
            s = d.bit_length() - 1
            for name in ('floor_by_shift', 'left_by_mask'):
                assert len(set(both(name, [x, d, s]))) == len(set(both(name, [x, d, s - 1]))) == 1, (name, x, d)
            for by in (d, -d, 0):
                assert len(set(both('left_by_div', [x, by]))) == 1, (x, by)
    assert fits


def test_why_floor_by_magic_holds():
    """The same claim for words of 3 to 6 bits: every number, every divisor, and every m and s that pass the test."""
    seen = 0
    for n in range(3, 7):
        for d in range(1, 2**n):
            for s in range(n - 1):
                for m in range(2**n):
                    if not 0 < m * d - 2**(n + s) <= 2**(s + 1):
                        continue
                    seen += 1
                    for x in range(-2**(n - 1), 2**(n - 1)):
                        sign = x >> n - 1
                        assert ((x ^ sign) * m >> n + s) ^ sign == x // d, (n, d, m, s, x)
    assert seen > 100


def test_every_divisor_has_a_theorem():
    """Or no rule at all, and then the program divides as before."""
    known = Dividing(loaded(f'{PRELUDE}/x86/pick_checked.chyp'))
    rng = random.Random(3)
    for d in [*DIVISORS, *(rng.getrandbits(63) >> rng.randrange(61) | 2 for _ in range(8))]:
        assert known.knows('div', d) and known.knows('mod', d)
        for kind in ('floor', 'left', *['both', 'both_turned'] * (power_of_two(d) < 0)):
            assert known.lemma(kind, d).rule.name == f'known.{kind}_{d}'
    assert not any(known.knows(box, d) for box in ('div', 'mod') for d in (0, 1, -1, -2, -10, MOST + 1)) and LEAST == 2


@pytest.mark.parametrize('part', range(3))
def test_divided_on_the_processor(part, work):
    """Quotient and rest of numbers near a multiple, and near the ends, against what Python gives."""
    rng = random.Random(part)
    for d in DIVISORS[part::3]:
        code = built(work, f'import lib.process\ngen n.{d} : 0 -> 1\n'
                     f'def f = copy ; (id * n.{d} ; div) * (id * n.{d} ; mod)\n'
                     'def main = one.argument ; f * id ; id * (print ; snd) ; print\n')
        assert 'idivq' not in re.sub(r'(?s)\nshow:.*?\tret', '', code), d
        for x in numbers(d, rng)[::3]:
            assert printed(work, x) == f'{x % d}\n{x // d}\n', (x, d)


def test_one_division_gives_both(work):
    head = 'import lib.process\ngen n.10 : 0 -> 1\n'
    code = built(work, head + 'def f = copy ; (id * n.10 ; mod) * (id * n.10 ; div) ; bxor\ndef main = one.argument ; f * id ; print\n')
    f = code[code.index('\n.Lmain:') if '\n.Lmain:' in code else 0:]
    assert f.count('$7378697629483820647') == 1
    for x in (0, 7, 12345, -1, -10, TOP - 1, -TOP):
        assert printed(work, x) == f'{x % 10 ^ x // 10}\n'


TESTS = {
    'eq * n.0 ; eq': lambda x, y: x != y, 'lt * n.0 ; eq': lambda x, y: x >= y,
    'eq * n.0 ; eq ; id * n.0 ; eq': lambda x, y: x == y, 'lt * n.0 ; eq ; id * n.0 ; eq': lambda x, y: x < y,
    'eq * n.1 * n.0 ; ite': lambda x, y: x == y, 'eq * n.0 * n.1 ; ite': lambda x, y: x != y,
    'lt * n.1 * n.0 ; ite': lambda x, y: x < y, 'lt * n.0 * n.1 ; ite': lambda x, y: x >= y,
    'lt * n.0 ; eq ; id * n.1 * n.0 ; ite': lambda x, y: x >= y, 'lt * n.0 ; eq ; id * n.0 * n.1 ; ite': lambda x, y: x < y,
    'sub ; id * n.1 * n.0 ; ite': lambda x, y: x != y, 'sub ; id * n.0 * n.1 ; ite': lambda x, y: x == y,
}


def test_the_test_of_a_test_is_one_comparison(work):
    """A program that prints all of them, so that it is compiled once."""
    kinds = list(TESTS)
    text = 'import lib.process\n' + ''.join(f'def t{i} = {k}\n' for i, k in enumerate(kinds))
    text += 'def show.all = ' + ' ; '.join(
        [f'copy * copy * id ; id * sw * id * id ; id * id * t{i} * id ; id * id * (print ; snd)' for i in range(len(kinds))]) + '\n'
    code = built(work, text + 'def main = two.arguments ; show.all ; del * del * id ; exit.zero\n')
    assert re.search(r'\tset[gl]e\t', code) and '\tsetne\t' in code
    for x, y in ((1, 2), (2, 1), (3, 3), (-TOP, -1), (0, 0), (TOP - 1, 5), (-TOP, -TOP)):
        assert printed(work, x, y).split() == [str(int(TESTS[k](x, y))) for k in kinds], (x, y)


def test_a_loop_ends_with_its_own_test(work):
    """`while b != 0` jumps on the comparison itself."""
    code = built(work, 'import lib.process\ngen quote.f.more : 0 -> 1\ngen quote.f.done : 0 -> 1\ngen f : 2 -> 1\n'
                 'def f.more = unpair ; copy * id ; id * add ; (id * n.1 ; sub) * id ; f\ndef f.done = snd\n'
                 'def f = copy * id ; (id * n.0 ; eq ; id * n.0 ; eq) * cons ; (id * quote.f.more * quote.f.done ; ite) * id ; run\n'
                 'def main = one.argument ; n.0 * id * id ; sw * id ; f * id ; print\n')
    assert printed(work, 10) == '55\n'
    assert 'sete' not in code[code.index('\nf'):] if '\nf' in code else True


@pytest.mark.parametrize('name, wrong', [
    ('left_by_div', ('x86_by_left', '(del * id)')),
    ('pick_no_l', ('= x86.if_ge', '= x86.if_l')),
    ('pick_yes_l', ('= x86.if_l ', '= x86.if_ge')),
])
def test_a_wrong_rule_is_noticed(name, wrong, work, capsys):
    """By trying the rule. The assembly is compared with the diagram that the rules made, so it cannot see this."""
    from byssus.check import check_file
    path = next(p for p in (work / 'lib' / 'x86').rglob('*.chyp') if f'rule {name}' in p.read_text() and p.name in ('floor.chyp', 'pick_checked.chyp'))
    lines = path.read_text().splitlines()
    i = next(i for i, l in enumerate(lines) if re.match(rf'rule {name}\s*:', l))
    assert wrong[0] in lines[i]
    lines[i] = lines[i].replace(*wrong)
    path.write_text('\n'.join(lines) + '\n')
    assert not check_file(str(path)).ok


def test_numbers_that_change_nothing(work):
    """x*1, 1*x, x - 0, x // 1, x*0, x % 1 and x + 0, of numbers that are at the ends of what fits."""
    ways = ['id * n.1 ; mul', 'n.1 * id ; mul', 'id * n.0 ; sub', 'id * n.1 ; div', 'id * n.0 ; add', 'id * n.0 ; mul', 'id * n.1 ; mod']
    text = 'import lib.process\n' + ''.join(f'def w{i} = {w}\n' for i, w in enumerate(ways))
    text += 'def all = ' + ' ; '.join(f'copy * id ; id * (w{i} * id ; print ; snd)' for i in range(len(ways))) + '\n'
    code = built(work, text + 'def main = one.argument ; all ; del * id ; exit.zero\n')
    assert '$1, %' not in ''.join(l for l in code.splitlines(True) if 'imulq' in l)
    for x in (5, -5, 0, TOP - 1, -TOP):
        assert printed(work, x).split() == [str(x)] * 5 + ['0', '0']


def test_only_what_is_left_of_a_division_has_its_range():
    """`left_over` in moves.py lets the compiler leave out checks, so it may only say yes to x - d * (x / d)."""
    d = 1000
    m, s = magic(d, True)
    right = {'x': 'x', 'other': 'other', 'sign': ('x86.sarq', [63, 'x']), 'turned': ('x86.xorq', ['sign', 'x']), 'high': ('x86.mulq.1', [m, 'turned']),
             'down': ('x86.shrq', [s, 'high']), 'quotient': ('x86.xorq', ['sign', 'down']), 'product': ('x86.imulq', [d, 'quotient']), 'rest': ('x86.subq', ['product', 'x'])}

    def says(**changed):
        made = {**right, **changed}
        return left_over(lambda v: made.get(v, v), 'rest')
    assert says() == d and says(turned=('x86.xorq', ['x', 'sign'])) == d and says(high=('x86.mulq.1', ['turned', m])) == d
    assert says(high=('x86.mulq.1', [m - 2**64, 'turned'])) == d                       # the same bits, read with a sign
    for name, (box, args) in ((n, w) for n, w in right.items() if isinstance(w, tuple)):
        assert says(**{name: ('x86.addq', args)}) == 0
        for i, a in enumerate(args):
            for wrong in ([a - 1, a + 1] if isinstance(a, int) else ['other', *({'sign', 'x'} & {a} and {'sign', 'x'} - {a})]):
                assert says(**{name: (box, [*args[:i], wrong, *args[i + 1:]])}) == 0, (name, args, wrong)
    assert says(rest=('x86.subq', ['x', 'product'])) == 0
