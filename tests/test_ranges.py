"""Choices that are made already, the smaller of two numbers, known ranges, and what a test has shown."""
import random
import re
import shutil

import pytest

from byssus.x86.draw import assemble
from byssus.check import check_file, outcome, quick
from byssus.cli import main
from byssus.loader import Translator, load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE
from edges import BEYOND, EDGES, TOP



@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


class Rules:
    def __init__(self, name):
        self.prog = load(f'{PRELUDE}/x86/flags/{name}.chyp')
        self.rt, tr = Runtime(self.prog), Translator(self.prog)
        tr.kinds()
        tr.comp_branch['?'] = -1
        text = open(self.prog.path).read()
        self.own = {name: [int(sign.replace('m', '-') + n) for sign, n in re.findall(r'\bn\.(m?)(\d+)', body)] or [0]
                    for name, body in re.findall(r'^(?:rule|rewrite) (\w+) *:(.*?)(?=^rule |^rewrite |\Z)', text, re.M | re.S)}
        here = list(self.own)          # those with a proof too
        self.sides = {n: [tr.translate('?', g) for g in (r.lhs, r.rhs)] for n in here for r in [self.prog.state.rules[n]]}

    def both(self, name, args):
        x = args[-1]
        for a in reversed(args[:-1]):
            x = (a, x)
        return [outcome(self.rt, c, x) for c in self.sides[name]]

    def size(self, name):
        return len(self.prog.state.rules[name].lhs.inputs())


def near(rng, x):
    return max(-TOP, min(TOP - 1, x + rng.choice([0, 0, 1, -1, 5, -30])))


def inputs(rng, n, own=(0,)):
    """Numbers that are close to each other or to those in the rule (`own`), and often ranges that fit."""
    def some():
        return rng.choice(EDGES) if rng.random() < 0.5 else max(-TOP, min(TOP - 1, rng.choice(own) + rng.choice([-1, 0, 1])))
    found = [some()]
    while len(found) < n:
        found.append(near(rng, rng.choice(found)) if rng.random() < 0.5 else some())
    if n in (6, 8) and rng.random() < 0.7:
        x, y = found[:2]
        found[-4:] = [min(x, near(rng, x)), max(x, near(rng, x)), min(y, near(rng, y)), max(y, near(rng, y))]
    return found


def around(rules, rng, rule, args):
    """For a rule about the range of a box: ask for a range that ends close to what the box gives."""
    box = 'x86_' + rule.removeprefix('range_').removeprefix('full_').removesuffix('_x')
    if not rule.startswith('range_') or box not in rules.prog.defs:
        return
    takes = len(rules.prog.defs[box].inputs())
    v = rules.rt.call(box, args[:takes])
    if isinstance(v, int) and len(args) >= takes + 2:
        below, above = max(-TOP, v - rng.choice([0, 0, -1, 1, 9])), min(TOP - 1, v + rng.choice([0, 0, -1, 1, 9]))
        args[takes:takes + 2] = rng.choice([(-TOP, above), (below, TOP - 1), (below, above)])


def holds(rules, rng, rule, times):
    for _ in range(times):
        args = inputs(rng, rules.size(rule), rules.own[rule])
        if 'load' in rule:
            args[1] = rules.rt.call('x86_store64', [rng.choice(EDGES), args[0], 0])
        if rng.random() < 0.8:
            around(rules, rng, rule, args)
        if 'load' not in rule and rng.random() < 0.15:                  # what is not a number has to be left alone
            args[rng.randrange(len(args))] = rng.choice(['a', 'b', (3, 'a')])
        left, right = rules.both(rule, args)
        assert left == right, (rule, args)


def test_what_a_range_is():
    """x86_between and x86_covers decide what the rules may do, so they are compared with Python."""
    call, rng = Rules('ranges').rt.call, random.Random(8)
    wide = EDGES + BEYOND + [2 * TOP + 7]
    for _ in range(3000):
        x, lo, hi = [near(rng, rng.choice(EDGES)) if rng.random() < 0.6 else rng.choice(wide) for _ in range(3)]
        assert call('x86_between', [x, lo, hi]) == (-TOP <= lo <= x <= hi < TOP), (x, lo, hi)
        lo, a, b, hi = [near(rng, v) if rng.random() < 0.6 else rng.choice(wide) for v in (lo, lo, hi, hi)]
        assert call('x86_covers', [lo, a, b, hi]) == (-TOP <= lo < TOP and lo <= a and b <= hi and -TOP <= hi < TOP), (lo, a, b, hi)


@pytest.mark.parametrize('name', ['choices', 'ranges'])
def test_the_rules_hold(name):
    rules, rng = Rules(name), random.Random(5)
    for rule in rules.sides:
        holds(rules, rng, rule, 2000)


def test_the_rules_for_branches_hold():
    rules, rng = Rules('paths'), random.Random(6)
    taken = set()
    for rule in rules.sides:
        for _ in range(120):
            args = inputs(rng, rules.size(rule))
            if rule.startswith('path_'):
                # programs that show what they are given
                args[2:4] = [rng.choice([('op', 'fst'), ('op', 'add')]) if len(args) == 5 and rng.random() < 0.7 else
                             ('op', rng.choice(['sub', 'fst', 'snd'])) if rule == 'path_less_two_last' else
                             rules.rt.op('pev', (('op', o), 3)) for o in rng.sample(['add', 'sub', 'cons'], 2)]
                taken.add((rule, rules.rt.call('x86_' + rule.split('_')[1], args[:2])))
            left, right = rules.both(rule, args)
            assert left == right, (rule, args)
    assert len(taken) == 2 * sum(r.startswith('path_') for r in rules.sides)


@pytest.mark.parametrize('rule, right, wrong', [
    ('less_yes', [16, 17, 0, 16, 17, 17], [17, 17, 0, 17, 17, 17]),          # x < y is only sure when b < c
    ('less_no', [17, 17, 17, 20, 0, 17], [16, 17, 16, 20, 0, 17]),
    ('fits_zero8', [255], [256]),
    ('fits_low8', [127], [128]),
    ('fits_urem64', [9, 10], [10, 10]),
    ('fits_and', [7, 7], [8, 7]),
])
def test_a_range_is_exact(rule, right, wrong):
    """At the last number that fits the short way is taken, and one further it would be wrong."""
    rules = Rules('ranges')
    between = rules.rt.call
    for args in (right, wrong):
        left, after = rules.both(rule, args)
        assert left == after
    assert between('x86_between', [255, 0, 255]) == 1 and between('x86_between', [256, 0, 255]) == 0
    assert between('x86_between', ['a', 0, 255]) == 0                        # only numbers are in a range


def optimized(work, body, *known):
    (work / 'in.s').write_text(f'\t.globl\tf\nf:\n{body}')
    assert main(['optimize', str(work / 'in.s'), 'f', *map(str, known), '--as', 'fast']) == 0
    code = (work / 'fast.s').read_text()
    runs = []
    for name, text in (('f', (work / 'in.s').read_text()), ('fast', code)):
        source, _ = assemble(text, name, 'g_' + name)
        (work / f'g_{name}.chyp').write_text(source)
        rt = Runtime(load(str(work / f'g_{name}.chyp')))
        runs.append(lambda *xs, rt=rt, name=name: deeply(lambda: rt.call('g_' + name, list(xs))))
    return [' '.join(l.split()) for l in code.splitlines() if l.startswith('\t') and l[1] != '.'], *runs


# what is optimized, how many instructions may be left, what must be gone, and how many arguments there are
CASES = {
    # x < y ? (x < y ? b : a) : x, with the test done twice
    'the same test twice': ('\tcmpq\t%rsi, %rdi\n\tmovq\t%rdx, %rax\n\tcmovl\t%rcx, %rax\n\tcmpq\t%rsi, %rdi\n\tcmovge\t%rdi, %rax\n\tret\n', 4, None, 4),
    # min (min (x, 100), 200)
    'the smaller of two': ('\tmovl\t$100, %eax\n\tcmpq\t%rax, %rdi\n\tcmovle\t%rdi, %rax\n\tmovl\t$200, %edx\n\tcmpq\t%rdx, %rax\n\tcmovg\t%rdx, %rax\n\tret\n', 4, '$200', 1),
    # t = x & 15; t < 20 ? t + 1 : 7
    'a mask decides a test': ('\tandl\t$15, %edi\n\tleaq\t1(%rdi), %rax\n\tcmpq\t$20, %rdi\n\tmovl\t$7, %edx\n\tcmovge\t%rdx, %rax\n\tret\n', 3, 'cmpq', 1),
    # (x & 255) / 8, as for a number with a sign
    'no sign to look after': ('\tmovzbl\t%dil, %edi\n\tleaq\t7(%rdi), %rax\n\ttestq\t%rdi, %rdi\n\tcmovns\t%rdi, %rax\n\tsarq\t$3, %rax\n\tret\n', 3, 'testq', 1),
    # if (x < 17) { if (x < 20) return y + 1; return y * y; } return 3;
    'a test inside a branch': ('\tcmpq\t$16, %rdi\n\tjg\t.L2\n\tcmpq\t$19, %rdi\n\tjg\t.L3\n\tleaq\t1(%rsi), %rax\n\tret\n'
                               '.L3:\n\tmovq\t%rsi, %rax\n\timulq\t%rsi, %rax\n\tret\n.L2:\n\tmovl\t$3, %eax\n\tret\n', 6, 'imulq', 2),
    # if (x < y) { if (x < y) return x; return 5; } if (x < y) return 6; return y;
    'two unknown values': ('\tcmpq\t%rsi, %rdi\n\tjge\t.L2\n\tcmpq\t%rsi, %rdi\n\tjge\t.L3\n\tmovq\t%rdi, %rax\n\tret\n.L3:\n\tmovl\t$5, %eax\n\tret\n'
                           '.L2:\n\tcmpq\t%rsi, %rdi\n\tjl\t.L4\n\tmovq\t%rsi, %rax\n\tret\n.L4:\n\tmovl\t$6, %eax\n\tret\n', 6, '$6', 2),
    # if ((unsigned long) x < 8) return x & 7; return 0;
    'without a sign': ('\tcmpq\t$7, %rdi\n\tja\t.L2\n\tandq\t$7, %rdi\n\tmovq\t%rdi, %rax\n\tret\n.L2:\n\tmovl\t$0, %eax\n\tret\n', 6, 'andq', 1),
    # if (x == 5) return x * y; return y;
    'an equal number': ('\tcmpq\t$5, %rdi\n\tjne\t.L2\n\tmovq\t%rdi, %rax\n\timulq\t%rsi, %rax\n\tret\n.L2:\n\tmovq\t%rsi, %rax\n\tret\n', 6, 'imulq', 2),
    # if ((unsigned) x <= 1000) { y ^= x; return ((unsigned) x * 2^32 >> 64) + y; } return y + 7;
    'a product that fits, and the rest': ('\tmovl\t%edi, %eax\n\tcmpl\t$1000, %edi\n\tja\t.L2\n\txorq\t%rdi, %rsi\n\tmovabsq\t$4294967296, %rcx\n\tmulq\t%rcx\n'
                                          '\tleaq\t(%rdx,%rsi), %rax\n\tret\n.L2:\n\tleaq\t7(%rsi), %rax\n\tret\n', 9, 'mul', 2),
}


@pytest.mark.parametrize('case', CASES)
def test_what_is_known_is_used(work, case):
    body, most, gone, count = CASES[case]
    code, old, new = optimized(work, body)
    assert len(code) <= most and not any(gone and gone in l for l in code), code
    r = quick(lambda: check_file(str(work / 'fast_proof.chyp')))
    assert r.ok and not r.assumed
    rng = random.Random(7)
    near = [0, 5, 7, 8, 15, 16, 17, 19, 20, 99, 100, 101, 200, 255, 256, -1, -8, TOP - 1, -TOP]
    for _ in range(60):
        xs = [rng.choice(near) for _ in range(count)]
        if count > 1 and rng.random() < 0.3:
            xs[1] = xs[0]
        assert old(*xs) == new(*xs), xs


def test_a_range_that_does_not_decide_changes_nothing(work):
    # t = x & 31; t < 20 ? t + 1 : 7
    code, old, new = optimized(work, CASES['a mask decides a test'][0].replace('$15', '$31'))
    assert any(l.startswith('cmp') for l in code)
    assert [new(x) for x in (0, 19, 20, 31, 32)] == [old(x) for x in (0, 19, 20, 31, 32)] == [1, 20, 7, 7, 1]


def test_a_last_argument_that_is_not_needed(work):
    # (y & 0) + x: y is not used in what is written
    code, old, _ = optimized(work, '\tandq\t$0, %rsi\n\tleaq\t(%rdi,%rsi), %rax\n\tret\n')
    assert code == ['movq %rdi, %rax', 'ret'] and old(3, 4) == 3


# x <= MOST ? (x * 11808276480) >> 64 : 0, for a test of 32 or of 64 bits. 1562187682 * 11808276480 is the last product below 2^64
FITS = '\tmov%s\t%s\n\tcmp%s\t$%d, %s\n\tja\t.L2\n\tmovabsq\t$11808276480, %%rcx\n\tmulq\t%%rcx\n\tmovq\t%%rdx, %%rax\n\tret\n.L2:\n\txorl\t%%eax, %%eax\n\tret\n'
WIDTHS = {'l': ('%edi, %eax', '%edi'), 'q': ('%rdi, %rax', '%rdi')}
LAST = 1562187682


@pytest.mark.parametrize('size', WIDTHS)
def test_a_product_that_always_fits(work, size):
    copy, x = WIDTHS[size]
    code, old, new = optimized(work, FITS % (size, copy, size, LAST, x))
    assert len(code) == 2 and new(LAST) == old(LAST) == old(LAST + 1) == 0, code
    r = quick(lambda: check_file(str(work / 'fast_proof.chyp')))
    assert r.ok and not r.assumed
    code, old, new = optimized(work, FITS % (size, copy, size, LAST + 1, x))
    assert any(l.startswith('mul') for l in code) and new(LAST + 1) == old(LAST + 1) == 1 and new(LAST) == 0


@pytest.mark.parametrize('size', WIDTHS)
def test_two_programs_where_the_product_always_fits(work, monkeypatch, size):
    monkeypatch.chdir(work)
    copy, x = WIDTHS[size]
    for most, code in ((LAST, 0), (LAST + 1, 1)):
        (work / 'in.s').write_text(f'\t.globl\tf\nf:\n{FITS % (size, copy, size, most, x)}\t.globl\tzero\nzero:\n\txorl\t%eax, %eax\n\tret\n')
        assert main(['equal', str(work / 'in.s'), 'f', str(work / 'in.s'), 'zero', '--as', 'same']) == code
