"""Functions that store through pointers. Pointers may overlap, unless a box in front of the function says that they do not."""
import ctypes
import os
import random
import shutil
import subprocess

import pytest

from byssus.check import check_file, outcome, quick
from byssus.cli import main
from byssus.loader import Translator, load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

# gcc -O3 of: void f(long *a, long *b) { *a = *a + *b; *a = *a + *b; }
TWICE_C = '\tmovq\t(%rdi), %rax\n\taddq\t(%rsi), %rax\n\tmovq\t%rax, (%rdi)\n\taddq\t(%rsi), %rax\n\tmovq\t%rax, (%rdi)\n\tret\n'
# gfortran -O3 of the same, where a and b cannot overlap
TWICE_F = '\tmovq\t(%rsi), %rax\n\taddq\t%rax, %rax\n\taddq\t%rax, (%rdi)\n\tret\n'
# long f(long *a, long n, long *b) { a[1] = n; b[0] = 7; a[1] = n + 1; return a[1] + b[0]; }
MIXED = ('\tmovq\t%rsi, 8(%rdi)\n\taddq\t$1, %rsi\n\tmovq\t$7, (%rdx)\n\tmovq\t%rsi, 8(%rdi)\n'
         '\tmovq\t(%rdx), %rax\n\taddq\t8(%rdi), %rax\n\tret\n')
APART = 'id * id * n.8 ; x86_places'
TOP = 2**62


# ------------------------------------------------------------ the rules
def test_the_rules_hold_near_their_numbers():
    prog = load(f'{PRELUDE}/x86/memory/overlap.chyp')
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rng = random.Random(1)
    edge = [0, 1, -1, 7, 8, 9, -8, 24, 32, 33, 2**60, -2**60, TOP - 8, TOP - 1, TOP, -TOP, 2 * TOP - 1, -2 * TOP]

    def memory():
        m = 0
        for _ in range(rng.randrange(5)):
            m = rt.call(f'x86_store{rng.choice([8, 16, 32, 64])}', [rng.randrange(-2**63, 2**63), rng.choice([-24, -16, -12, -8, -4, 0, 4, 8, 100]), m])
        return m
    names = [n for n in prog.state.rules if prog.state.where.get(n, ('',))[0].endswith('overlap.chyp') and not n.endswith('_def')]
    assert len(names) > 30
    for n in names:
        rule = prog.state.rules[n]
        sides = [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]
        for _ in range(250):
            base = rng.choice([100, 0, 2**40, TOP - 64, rng.randrange(TOP)])
            args = [rng.choice([base + rng.randrange(-40, 40), rng.choice(edge), rng.randrange(-2, 40), memory()]) for _ in rule.lhs.inputs()]
            if ('stor' in n or 'memory' in n or 'kept' in n or 'loaded' in n) and args and rng.random() < 0.8:
                args[-1] = memory()
            x = args[-1] if args else 0
            for a in reversed(args[:-1]):
                x = (a, x)
            left, right = [outcome(rt, side, x) for side in sides]
            assert left == right, (n, args)


def test_apart_means_that_no_byte_is_shared():
    rt = Runtime(load(f'{PRELUDE}/x86/memory/overlap.chyp'))
    for p, q, n in [(100, 108, 8), (100, 107, 8), (100, 101, 1), (108, 100, 8), (100, 132, 32), (100, 131, 32), (5, 5, 0), (5, 5, 1)]:
        shared = set(range(p, p + n)) & set(range(q, q + n))
        assert rt.call('x86_separate', [p, q, n]) == (not shared)
    assert rt.call('x86_separate', [-8, 100, 8]) == 0         # the stack is not a place for data


# ------------------------------------------------------------ old and new code on the processor
@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


def write(work, file, body):
    (work / file).write_text(body if '.globl' in body else f'\t.globl\tf\nf:\n{body}')
    return str(work / file)


def code(work):
    return [' '.join(l.split()) for l in (work / 'fast.s').read_text().splitlines() if l.startswith('\t') and l[1] != '.']


def optimized(work, body, *options):
    assert main(['optimize', write(work, 'in.s', body), 'f', *options, '--as', 'fast']) == 0
    return code(work)


def needs_gcc():
    if not shutil.which('gcc') or os.uname().machine != 'x86_64':
        pytest.skip('needs gcc on x86-64')


def compiled(c, level):
    return subprocess.run(['gcc', f'-O{level}', '-S', '-o', '-', '-x', 'c', '-', '-fno-stack-protector', '-fcf-protection=none',
                           '-fno-asynchronous-unwind-tables', '-fno-strict-aliasing'], input=c, text=True, capture_output=True, check=True).stdout


def together(work):
    """in.s and fast.s as a library, with a new name each time: one that is loaded may not change."""
    path = work / f'both{len(list(work.glob("both*.so")))}.so'
    subprocess.run(['gcc', '-shared', '-o', path, work / 'in.s', work / 'fast.s'], check=True)
    return ctypes.CDLL(str(path))


def the_same(work, pointers, others, apart=0, void=False, runs=400):
    """Run f and fast on 256 random bytes, with pointers that overlap in all ways, or that are `apart` bytes apart."""
    lib = together(work)
    rng = random.Random(3)
    buffer = ctypes.create_string_buffer(256)
    start = ctypes.addressof(buffer)
    for _ in range(runs):
        before = rng.randbytes(256)
        at = [40 + apart * k for k in rng.sample(range(5), pointers)] if apart else [64 + rng.choice([0, 0, 8, 16, 4, 1, 7, -8]) for _ in range(pointers)]
        rest = [rng.choice([rng.getrandbits(64), rng.randrange(300), 2**63, 2**32 - 1]) for _ in range(others)]
        got = []
        for name in ('f', 'fast'):
            ctypes.memmove(start, before, 256)
            run = getattr(lib, name)
            run.restype = ctypes.c_long
            run.argtypes = [ctypes.c_ulong] * (pointers + others)
            r = run(*[start + a for a in at], *rest)
            got.append((0 if void else r, buffer.raw))
        if got[0] != got[1]:
            return False
    return True


WRITERS = {
    'one value':       (1, 1, 'long f(long *p, long x) { *p = x; return x + 1; }'),
    'swap':            (2, 0, 'long f(long *p, long *q) { long t = *p; *p = *q; *q = t; return t; }'),
    'four':            (2, 0, 'long f(long *p, long *q) { p[0] = q[0]; p[1] = q[1]; p[2] = q[2]; return 0; }'),
    'int in a struct': (1, 1, 'struct s { int a; long b; char c; }; long f(struct s *p, int x) { p->a = x; p->b += x; p->c = 1; return x; }'),
    'short and long':  (2, 1, 'long f(short *p, long *q, long x) { *q = x; *p = 7; return *q; }'),
    'own stack':       (1, 0, 'long f(long *p) { long t[3]; t[0] = p[0]; t[1] = p[1]; t[2] = t[0] + t[1]; p[2] = t[2]; return t[1]; }'),
    'calls':           (1, 0, 'static long __attribute__((noinline)) h(long *q, long v) { *q = v; return v + 1; } long f(long *p) { return h(p, 3) + h(p + 1, 4); }'),
    'unknown place':   (1, 0, 'long f(long *p) { p[*p & 3] = 5; return 0; }'),
}


@pytest.mark.parametrize('name, level', [(n, l) for n in WRITERS for l in (0, 2) if (n, l) != ('calls', 0)])        # that one takes minutes
def test_every_write_is_kept(work, capsys, name, level):
    needs_gcc()
    pointers, others, c = WRITERS[name]
    optimized(work, compiled(c, level))
    shown = capsys.readouterr().out
    assert 'and checked it' in shown and 'assumes' not in shown          # nothing is taken for granted about the pointers
    assert the_same(work, pointers, others)


def test_c_becomes_as_short_as_fortran_if_the_caller_says_so(work, capsys):
    assert len(optimized(work, TWICE_C, '--void')) > 4       # b could be a
    needs_gcc()
    assert the_same(work, 2, 0, void=True)
    short = optimized(work, TWICE_C, APART, '--void')
    assert len(short) == 4 and sum('(%rsi)' in l for l in short) == 1        # b is loaded once
    assert the_same(work, 2, 0, apart=8, void=True)
    assert not the_same(work, 2, 0, void=True)               # what the caller says is needed
    r = quick(lambda: check_file(str(work / 'fast_proof.chyp')))
    assert r.ok and not r.assumed and 'x86_places' in r.meaning


def test_a_value_between_pointers(work):
    short = optimized(work, MIXED)
    assert any(l.startswith('movq $7') for l in short)
    needs_gcc()
    lib = together(work)
    for d in (0, 1, 2):                                      # b is a, or a + 1, or a + 2
        got = []
        for name in ('f', 'fast'):
            m = (ctypes.c_long * 4)(1, 2, 3, 4)
            run = getattr(lib, name)
            run.restype = ctypes.c_long
            got.append((run(m, ctypes.c_long(41), ctypes.byref(m, 8 * d)), list(m)))
        assert got[0] == got[1]


def test_loads_alone(work):
    """Memory that is only read needs no option, either."""
    needs_gcc()
    optimized(work, compiled('long f(long *p, int *q) { return p[0] + p[1] + q[1]; }', 0))
    assert the_same(work, 2, 0)


@pytest.mark.parametrize('c, options, why', [
    ('long f(long a, long b, long c, long d, long e, long g, long h) { return a + h; }', [], 'seventh argument'),
    ('void f(long *p, long x) { if (x > 3) *p = x; }', ['--void'], 'a test or a loop that stays'),
    ('void f(long *p, long n) { for (long i = 0; i < n; i++) p[i] = i; }', ['--void'], 'loop'),
    ('long f(long a) { return a; }', ['--void'], 'this one does not'),
])
def test_what_is_not_supported_is_refused(work, capsys, c, options, why):
    needs_gcc()
    assert main(['optimize', write(work, 'in.s', compiled(c, 1)), 'f', *options, '--as', 'fast']) != 0
    shown = capsys.readouterr()
    assert why in shown.out + shown.err
    assert not (work / 'fast.s').exists()


# ------------------------------------------------------------ equal
def equal(work, one, two, *options):
    a, b = write(work, 'one.s', one), write(work, 'two.s', two)
    return main(['equal', a, 'f', b, 'f', *options, '--as', 'same', '--dir', str(work / 'out')]) == 0


def test_equal_needs_what_the_caller_says(work):
    assert equal(work, TWICE_C, TWICE_F, APART, '--void')
    assert not equal(work, TWICE_C, TWICE_F, '--void')


SWAP = '\tmovq\t(%rsi), %rdx\n\tmovq\t(%rdi), %rax\n\tmovq\t%rdx, (%rdi)\n\tmovq\t%rax, (%rsi)\n'


def test_a_pointer_that_the_new_function_ignores(work):
    assert optimized(work, SWAP + SWAP + '\tret\n', APART, '--void') == ['ret']
    assert equal(work, SWAP + SWAP + '\tret\n', '\tret\n', APART, '--void')


def test_equal_levels_and_the_way_back(work):
    needs_gcc()
    c = WRITERS['own stack'][2]
    assert equal(work, compiled(c, 1), compiled(c, 2), '--back')
    assert quick(lambda: check_file(str(work / 'out' / 'same_back.chyp'))).ok


NOTHING = '\tmovq\t%rdi, %rax\n\tret\n'


@pytest.mark.parametrize('body, why', [
    ('\tmovq\t%rdi, %rax\n\tmovq\t$5, 0\n\tret\n', 'different'),                     # writes address 0
    ('\tmovq\t%rdi, %rax\n\tmovq\t$5, (%rsi)\n\tret\n', 'different'),                # writes through a pointer
    ('\tmovq\t%rdi, %rbx\n\tmovq\t%rbx, %rax\n\tret\n', 'rbx'),
    ('\tmovq\t%rdi, %rax\n\taddq\t$8, %rsp\n\tret\n', 'stack pointer'),
])
def test_equal_looks_at_more_than_the_answer(work, capsys, body, why):
    assert not equal(work, body, NOTHING)
    shown = capsys.readouterr()
    assert why in shown.out + shown.err


def test_equal_allows_registers_that_are_given_back(work, capsys):
    assert equal(work, '\tpushq\t%rbx\n\tmovq\t%rdi, %rbx\n\tmovq\t%rbx, %rax\n\tpopq\t%rbx\n\tret\n', NOTHING)
    assert 'division by 0' in capsys.readouterr().out          # what is not proved is said


def test_other_bits_of_what_is_stored_are_no_difference(work):
    """gcc writes the 2 bytes of 4294954258 as -13038."""
    needs_gcc()
    optimized(work, '\tmovl\t$4294954258, %eax\n\tmovw\t%ax, (%rdi)\n\tmovb\t$-1, 2(%rdi)\n\tmovzbl\t3(%rdi), %eax\n\tret\n')
    assert the_same(work, 1, 0)


def test_what_a_loop_adds_up_for_nobody(work):
    """s is not used in the end. In the diagram it stays, and in the assembly nothing of it is left."""
    needs_gcc()
    c = 'long f(long b, long c) { long s = 0; for (long i = 0; i < (c & 15); i++) s += (short)b < 0 ? 41248 : b; return 4; }'
    lines = optimized(work, compiled(c, 0))
    assert not any('41248' in line for line in lines)
    assert the_same(work, 0, 2, runs=50)


def test_programs_that_differ_are_seen(work, monkeypatch):
    """What is read back has to be the same in the bits that are stored."""
    from byssus.x86 import assembly
    written = assembly.assembly

    def changed(*args):
        text = written(*args)
        assert '$5' in text
        return text.replace('$5', '$6')
    monkeypatch.setattr(assembly, 'assembly', changed)
    assert main(['optimize', write(work, 'in.s', '\tmovw\t$5, (%rdi)\n\tret\n'), 'f', '--as', 'fast', '--void']) == 1
