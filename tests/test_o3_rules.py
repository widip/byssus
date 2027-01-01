"""The rules found by comparing byssus's assembly with what gcc and clang -O3 make of it."""
import random
import shutil

import pytest

from byssus.x86.draw import assemble
from byssus.check import check_file, outcome, quick
from byssus.cli import main
from byssus.loader import Translator, load
from byssus.numbers import magic
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE
from edges import TOP

# what gcc -O0 makes of f(n, x)
HEAD = '\t.globl\tf\nf:\n\tpushq\t%rbp\n\tmovq\t%rsp, %rbp\n\tmovq\t%rdi, -8(%rbp)\n\tmovq\t%rsi, -16(%rbp)\n'
DIVIDE = HEAD + '\tmovq\t-16(%rbp), %rax\n\tcqto\n\tidivq\t-8(%rbp)\n{}\tpopq\t%rbp\n\tret\n'
UNSIGNED = HEAD + '\tmovq\t-16(%rbp), %rax\n\tmovl\t$0, %edx\n\tdivq\t-8(%rbp)\n{}\tpopq\t%rbp\n\tret\n'
REST = '\tmovq\t%rdx, %rax\n'


def signed(n):
    return (n + TOP) % 2**64 - TOP


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


def optimized(work, text, *known):
    """The instructions that byssus writes for f, and a function that runs them."""
    (work / 'in.s').write_text(text)
    assert main(['optimize', str(work / 'in.s'), 'f', *map(str, known), '--as', 'fast']) == 0
    code = (work / 'fast.s').read_text()
    source, _ = assemble(code, 'fast', 'g')
    (work / 'g.chyp').write_text(source)
    rt = Runtime(load(str(work / 'g.chyp')))
    names = [l.split()[0] for l in code.splitlines() if l.startswith('\t') and l[1] != '.']
    return names, lambda *xs: deeply(lambda: rt.call('g', list(xs)))


def numbers(d, rng):
    near = [k * d + i for k in (1, -1, (TOP - 1) // d, -(TOP // d)) for i in (-1, 0, 1)]
    return [x for x in [0, 1, -1, TOP - 1, -TOP, *near] if -TOP <= x < TOP] + [signed(rng.getrandbits(64)) >> rng.randrange(64) for _ in range(20)]


def rules(name='arithmetic/division'):
    prog = load(f'{PRELUDE}/x86/{name}.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1

    def both(name, args):
        x = args[-1]
        for a in reversed(args[:-1]):
            x = (a, x)
        rule = prog.state.rules[name]
        return [outcome(rt, tr.translate('?', g), x) for g in (rule.lhs, rule.rhs)]
    return rt, both


def test_the_division_rules_hold():
    """With numbers that fit, and with numbers next to them that may not."""
    rt, both = rules()
    rng = random.Random(1)
    fits = {'x86_fits_div': 0, 'x86_fits_udiv': 0, 'x86_is_power': 0}
    for d in [2, 3, 5, 6, 7, 8, 10, 11, 25, 100, 641, 2**32 + 1, 2**62, TOP - 1, *(rng.getrandbits(62) >> rng.randrange(60) or 9 for _ in range(12))]:
        for x in numbers(d, rng):
            for signs, test, name in ((True, 'x86_fits_div', 'div_by_magic'), (False, 'x86_fits_udiv', 'udiv_by_magic')):
                if d > 1 and (found := magic(d, signs)):
                    for off in (0, 1, -1):
                        args = [d, found[0] + off, found[1]]
                        fits[test] += rt.call(test, args)
                        assert len(set(both(name, [x, *args]))) == 1, (name, x, args)
            s = d.bit_length() - 1
            fits['x86_is_power'] += rt.call('x86_is_power', [d, s])
            for name in ('div_by_shift', 'rem_by_mask', 'udiv_by_shift', 'urem_by_mask'):
                assert len(set(both(name, [x, d, s]))) == 1, (name, x, d)
            for name in ('rem_by_div', 'urem_by_div'):
                assert len(set(both(name, [x, d]))) == len(set(both(name, [x, -d]))) == len(set(both(name, [x, 0]))) == 1, (name, x, d)
        assert len(set(both('sign_top', [x]))) == 1
    assert all(fits.values())


def test_a_number_that_does_not_fit_is_refused():
    """The test in the rule is what makes it true, so it may not say yes too often."""
    rt, _ = rules()
    m, s = magic(10, True)
    assert rt.call('x86_fits_div', [10, m, s]) == 1
    for d, m2, s2 in ((10, m - 1, s), (10, m + 1, s), (11, m, s), (10, m, s + 1), (10, m, 63), (10, 2**64 + 1, 3), (0, 0, 0)):
        assert rt.call('x86_fits_div', [d, m2, s2]) == 0
    assert [rt.call('x86_is_power', [d, s]) for d, s in ((8, 3), (8, 2), (1, 0), (2**63, 63), (0, 5))] == [1, 0, 0, 0, 0]


def test_the_numbers_that_fit_are_those_of_the_proof():
    """The comment in x86/arithmetic/division.chyp says why the rules hold: for these m and s. Here are the nearest ones on both sides."""
    rt, _ = rules()
    rng = random.Random(2)
    seen = set()
    for _ in range(300):
        d, s = rng.getrandbits(rng.randrange(1, 63)) + 1, rng.randrange(-1, 66)
        for name, slack in ('x86_fits_div', 2**(s + 1) if s >= 0 else 0), ('x86_fits_udiv', 2**s if s >= 0 else 0):
            top = 2**(64 + s)
            for m in {(top + k) // d + i for k in (0, slack) for i in (-1, 0, 1, 2)} | {2**64 - 1, 2**64, 2**64 + 1}:
                want = 0 <= s < 63 and top < m * d <= top + slack and m < 2**64
                assert rt.call(name, [d, m, s]) == want, (name, d, m, s)
                seen.add((name, want))
    # the largest that fits, exactly: 3 divides 2^63 + 1, and 274177 divides 2^64 + 1
    for name, d, m in ('x86_fits_div', 3, 2 * (2**63 + 1) // 3), ('x86_fits_udiv', 274177, (2**64 + 1) // 274177):
        assert [rt.call(name, [d, m + i, 0]) for i in (0, 1)] == [1, 0]
    assert len(seen) == 4


@pytest.mark.parametrize('d', [7, 8, 10])
@pytest.mark.parametrize('rest', [False, True])
def test_dividing_by_a_known_number(d, rest, work):
    names, run = optimized(work, DIVIDE.format(REST if rest else ''), d)
    assert 'idivq' not in names
    for x in numbers(d, random.Random(d)):
        q = abs(x) // d * (1 if x >= 0 else -1)
        assert run(x) == (x - q * d if rest else q)


@pytest.mark.parametrize('d', [8, 10])
@pytest.mark.parametrize('rest', [False, True])
def test_dividing_without_a_sign(d, rest, work):
    names, run = optimized(work, UNSIGNED.format(REST if rest else ''), d)
    assert 'divq' not in names
    for x in numbers(d, random.Random(d)):
        assert run(x) == signed(x % 2**64 % d if rest else x % 2**64 // d)


@pytest.mark.parametrize('body, n, count, f', [
    ('\tmovq\t%rdi, %rax\n' + '\taddq\t%rdi, %rax\n' * 4, 1, 2, lambda x: 5 * x),                          # x+x+x+x+x
    ('\timulq\t$4, %rdi, %rax\n\timulq\t$3, %rdi, %rcx\n\taddq\t%rcx, %rax\n\taddq\t%rdi, %rax\n', 1, 2, lambda x: 8 * x),
    ('\tleaq\t0(,%rdi,8), %rax\n\tsubq\t%rdi, %rax\n', 1, 2, lambda x: 7 * x),                             # 8x - x
    ('\timulq\t$5, %rdi, %rax\n\taddq\t$1, %rax\n\timulq\t$6, %rax\n\taddq\t$2, %rax\n', 1, 3, lambda x: 30 * x + 8),
    ('\timulq\t$6, %rdi, %rax\n\timulq\t$6, %rsi, %rcx\n\taddq\t%rcx, %rax\n', 2, 3, lambda x, y: 6 * (x + y)),
    ('\tmovq\t%rdi, %rax\n\tnegq\t%rax\n', 1, 3, lambda x: -x),
])
def test_multiples_are_joined(body, n, count, f, work):
    names, run = optimized(work, f'\t.globl\tf\nf:\n{body}\tret\n')
    assert len(names) <= count + 1 and names.count('imulq') <= 1
    rng = random.Random(3)
    for _ in range(20):
        xs = [signed(rng.getrandbits(64)) for _ in range(n)]
        assert run(*xs) == signed(f(*xs))


def test_shifts_and_sums_equal_a_product(work, capsys):
    """gcc writes 7*x as 8*x - x. `equal` could not prove that before."""
    (work / 'a.s').write_text('\t.globl\tf\nf:\n\tleaq\t0(,%rdi,8), %rax\n\tsubq\t%rdi, %rax\n\tret\n')
    (work / 'b.s').write_text('\t.globl\tg\ng:\n\timulq\t$7, %rdi, %rax\n\tret\n')
    assert main(['equal', str(work / 'a.s'), 'f', str(work / 'b.s'), 'g', '--as', 'same', '--dir', str(work)]) == 0


def test_comparing_and_choosing_in_one_go(work):
    names, run = optimized(work, HEAD + '\tmovq\t-8(%rbp), %rax\n\tcmpq\t%rax, -16(%rbp)\n\tcmovle\t-16(%rbp), %rax\n\tpopq\t%rbp\n\tret\n', 10)
    assert len(names) <= 5 and 'testq' not in names and not any(n.startswith('set') for n in names)
    assert [run(x) for x in (-TOP, 3, 10, 11, TOP - 1)] == [-TOP, 3, 10, 10, 10]


def test_the_rules_for_multiples_are_proved():
    r = quick(lambda: check_file(f'{PRELUDE}/x86/arithmetic/multiples.chyp'))
    assert r.ok and not r.assumed and len(r.proofs) >= 20


def test_a_product_with_a_sign_reads_back(work):
    # gcc -O1 of (x & 255) / 10: imulq takes its two factors in any order
    names, run = optimized(work, '\t.globl\tf\nf:\n\tmovzbl\t%dil, %edx\n\tmovabsq\t$7378697629483820647, %rcx\n\tmovq\t%rdx, %rax\n'
                           '\timulq\t%rcx\n\tmovq\t%rdx, %rax\n\tsarq\t$2, %rax\n\tret\n')
    assert [run(x) for x in (0, 9, 10, 255, 266, -1)] == [0, 0, 1, 25, 1, 25]


@pytest.mark.parametrize('compare, set_, answer', [('cmpq', 'setl', lambda a, b: a < b), ('cmpq', 'sete', lambda a, b: a == b), ('cmpq', 'setbe', lambda a, b: a % 2**64 <= b % 2**64),
                                                   ('cmpl', 'setne', lambda a, b: (a - b) % 2**32 != 0), ('cmpl', 'setg', lambda a, b: low32(a) > low32(b))])
def test_a_comparison_is_a_number_and_a_condition(compare, set_, answer, work):
    """`testq %rcx, %rcx` where %rcx is needed afterwards too."""
    of = (lambda r: '%e' + r) if compare == 'cmpl' else (lambda r: '%r' + r)
    _, f = optimized(work, f'\t.globl\tf\nf:\n\txorl\t%ecx, %ecx\n\t{compare}\t{of("si")}, {of("di")}\n\t{set_}\t%cl\n\tmovq\t%rsi, %rax\n\ttestq\t%rcx, %rcx\n'
                           '\tcmovne\t%rdx, %rax\n\taddq\t%rcx, %rax\n\taddq\t%rcx, %rdx\n\timulq\t%rdx, %rax\n\tret\n')
    r = random.Random(1)
    for _ in range(40):
        a, b, c = [r.choice([0, 1, -1, 5, 2**32, TOP - 1, -TOP, signed(r.getrandbits(64))]) for _ in range(3)]
        yes = int(answer(a, b))
        assert signed(f(a, b, c)) == signed(((c if yes else b) + yes) * (c + yes))


def low32(n):
    return (n + 2**31) % 2**32 - 2**31
