"""Machine code for programs made while running (prelude/jit.chyp), against the Python runtime."""
import ctypes
import mmap
import os
import random
import re
import shutil
import subprocess

import pytest

from byssus.x86 import build, program as native_module
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from test_native import (EDGES, EXAMPLES, HIGH, LOW, MADE_MAIN, PRELUDE, RECURSIVE, TOO_BIG, folder, native, needs_tools,  # noqa: F401
                         random_definitions, reference)

NAMES = {0: 'rax', 1: 'rcx', 2: 'rdx', 3: 'rbx', 5: 'rbp', 6: 'rsi', 7: 'rdi', **{r: f'r{r}' for r in range(8, 16)}}


@pytest.fixture(scope='module')
def rt():
    prog = load(os.path.join(PRELUDE, 'jit.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog)


def listed(v):
    out = []
    while v:
        out.append(v[0])
        v = v[1]
    return out


def written(v):
    """A text of jit.chyp: symbols, and numbers of characters."""
    return ''.join(chr(t) if isinstance(t, int) else str(t) for t in listed(v))


def assembled(text, tmp):
    """The machine code that `as` and `ld` make, with the arguments that jit.chyp gives them."""
    (tmp / 'a.s').write_text(text)
    subprocess.run(['as', '--64', '-o', 'a.o', 'a.s'], cwd=tmp, check=True)
    subprocess.run(['ld', '-e', '0', '--oformat', 'binary', '-o', 'a.bin', 'a.o'], cwd=tmp, check=True)
    return (tmp / 'a.bin').read_bytes()


def test_lines(rt):
    """The text of every instruction, with all registers."""
    def text(code):
        return [written(rt.call('jit.text.line', [line])).replace('\t', ' ').strip() for line in listed(code)]
    for to, a in NAMES.items():
        for source, b in NAMES.items():
            for op in ('movq', 'addq', 'subq', 'andq', 'orq', 'xorq', 'cmpq', 'testq', 'imulq'):
                assert text(rt.call(f'jit.{op}', [to, source])) == [f'{op} %{b},%{a}']
        for n in [*EDGES, 2**31 - 1, -2**31, 5000000000]:
            assert text(rt.call('jit.number', [to, n])) == [f'movq ${n},%{a}']
    for op in ('jmp', 'je', 'jo'):
        assert text(rt.call(f'jit.{op}', [120])) == [f'{op} .L120']
    assert text(rt.call('jit.label', [7])) == ['.L7:']


def test_arguments(rt):
    """What `as` and `ld` are started with, for the files 3, 4 and 15."""
    files = 3, (4, 15)
    assert [written(t) for t in listed(rt.call('jit.args.as', [files]))] == [
        t + '\0' for t in ('/usr/bin/as', '--64', '-o', '/proc/self/fd/4', '/proc/self/fd/3')]
    assert [written(t) for t in listed(rt.call('jit.args.ld', [files]))] == [
        t + '\0' for t in ('/usr/bin/ld', '-e', '0', '--oformat', 'binary', '-o', '/proc/self/fd/15', '/proc/self/fd/4')]


# ------------------------------------------------------------ programs at random, and their code run from here

OPS = ['add', 'sub', 'mul', 'eq', 'lt', 'band', 'bor', 'bxor', 'div', 'mod', 'dyn']


def number(v):
    return 'S', v


def program(rng):
    """A program as the supercompiler makes them: (rec . (defs . (params . block))), with only numbers inside."""
    count, defs = [0], []

    def new():
        count[0] += 1
        return count[0]

    def form(vs):
        if vs and rng.random() < .8:
            return 'D', rng.choice(vs[-rng.choice([2, 5, 40]):])
        return number(rng.choice([0, 1, 2, 3, -1, 7, 10, rng.choice(EDGES)]))

    def known(ps):
        return (known(ps[1][0]), known(ps[1][1])) if ps[0] == 'P' else rng.randrange(-5, 9)

    def given(ps, vs):                           # the input of a call
        if ps[0] != 'P':
            return form(vs)
        return number(known(ps)) if rng.random() < .1 else ('P', (given(ps[1][0], vs), given(ps[1][1], vs)))

    def block(vs, depth, upto, size):
        vs, steps = list(vs), 0
        for _ in range(rng.randrange(size)):
            r = rng.random()
            if r < .12 and depth:
                rhs = 'if', (form(vs), (block(vs, depth - 1, upto, size), (block(vs, depth - 1, upto, size), 0)))
            elif r < .25 and upto:
                f = defs[rng.randrange(upto)]
                rhs = 'call', (f[0], given(f[1][0], vs))
            else:
                op = rng.choice(OPS)
                b = number(rng.choice([2, 3, 7, 8, 10, 2**40])) if op in ('div', 'mod') else form(vs)
                rhs = 'op', (op, form(vs) if op == 'dyn' else ('P', (form(vs), b)))
            k = new()
            steps = (k, rhs), steps
            vs.append(k)
        return steps, form(vs)

    def params(depth):
        if depth and rng.random() < .6:
            return 'P', (params(depth - 1), params(depth - 1))
        return ('D', new()) if rng.random() < .85 else number(rng.randrange(9))

    def variables(p):
        return variables(p[1][0]) + variables(p[1][1]) if p[0] == 'P' else [p[1]] if p[0] == 'D' else []
    for i in range(rng.randrange(4)):
        p = params(2)
        defs.append((f'f{i}', (p, block(variables(p), 1, i, 5))))
    k, steps = new(), 0
    for d in defs:
        steps = d, steps
    return 'rec', (steps, (('D', k), block([k], 2, len(defs), rng.choice([4, 8, 20]))))


class TooBig(Exception):
    pass


def exact(rt, prog, x):
    """What the program gives, or TooBig if a step that is needed for something, or for a call, does not fit in 64 bits."""
    defs = dict(listed(prog[1][0]))

    def form(f, vs):
        return f[1] if f[0] == 'S' else vs[f[1]] if f[0] == 'D' else (form(f[1][0], vs), form(f[1][1], vs))

    def used(f, out):
        if f[0] == 'P':
            used(f[1][0], out)
            used(f[1][1], out)
        elif f[0] == 'D':
            out.add(f[1])

    def calls(tag, rest):
        return tag == 'call' or tag == 'if' and any(calls(*step) for b in (rest[1][0], rest[1][1][0]) for _, step in listed(b[0]))

    def needed(block, out):
        used(block[1], out)
        for k, (tag, rest) in listed(block[0]):
            if calls(tag, rest):
                out.add(k)
            if k in out and tag == 'if':
                used(rest[0], out)
                needed(rest[1][0], out)
                needed(rest[1][1][0], out)
            elif k in out:
                used(rest[1], out)
        return out

    def bind(p, v, vs):
        if p[0] == 'D':
            vs[p[1]] = v
        elif p[0] == 'P':
            bind(p[1][0], v[0], vs)
            bind(p[1][1], v[1], vs)
        return vs

    def run(block, vs):
        live = needed(block, set())
        for k, (tag, rest) in reversed(listed(block[0])):
            if k not in live:
                continue
            if tag == 'if':
                v = run(rest[1][0] if form(rest[0], vs) else rest[1][1][0], vs)
            elif tag == 'call':
                p, inner = defs[rest[0]]
                v = run(inner, bind(p, form(rest[1], vs), {}))
            else:
                v = form(rest[1], vs) if rest[0] == 'dyn' else rt.op(rest[0], form(rest[1], vs))
                if not LOW <= v <= HIGH:
                    raise TooBig
            vs[k] = v
        return form(block[1], vs)
    return run(prog[1][1][1], {prog[1][1][0][1]: x})


# go(kind, word, code, out): calls the code, and puts rax, rcx and rdx in out. interpreter: 9 in rdx
GO = """
	.globl	go, interpreter
go:	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	pushq	%rcx
	movq	%rdx, %rax
	movq	$1, %rdx
	call	*%rax
	popq	%rdi
	movq	%rax, (%rdi)
	movq	%rcx, 8(%rdi)
	movq	%rdx, 16(%rdi)
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
interpreter:
	movq	$9, %rdx
	ret
	.section	.note.GNU-stack,"",@progbits
"""


@pytest.fixture(scope='module')
def machine(tmp_path_factory):
    """Runs bytes as machine code: (code, kind, word) -> rax, rcx, rdx. And the address of `interpreter`."""
    if not shutil.which('as') or os.uname().machine != 'x86_64':
        pytest.skip('needs as and ld on x86-64')
    tmp = tmp_path_factory.mktemp('go')
    (tmp / 'go.s').write_text(GO)
    subprocess.run(['as', '--64', 'go.s', '-o', 'go.o'], cwd=tmp, check=True)
    subprocess.run(['ld', '-shared', 'go.o', '-o', 'go.so'], cwd=tmp, check=True)
    lib = ctypes.CDLL(str(tmp / 'go.so'))
    lib.go.argtypes = [ctypes.c_int64, ctypes.c_int64, ctypes.c_void_p, ctypes.c_void_p]
    lib.go.restype = None
    memory = mmap.mmap(-1, 1 << 16, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
    at = ctypes.addressof(ctypes.c_char.from_buffer(memory))

    def run(code, kind, x):
        memory[:len(code)] = code
        out = (ctypes.c_int64 * 3)()
        lib.go(kind, x, at, ctypes.addressof(out))
        return list(out)
    return run, ctypes.cast(lib.interpreter, ctypes.c_void_p).value


@pytest.mark.parametrize('seed', range(4))
def test_random_programs_as_machine_code(rt, machine, seed, tmp_path):
    run, interpreter = machine
    rng = random.Random(seed)
    made = big = 0
    for _ in range(300):
        prog = program(rng)
        s = deeply(lambda: rt.call('jit.code', [prog, 0x1234567, interpreter]))
        if s == 0:
            continue
        lines = listed(s[1][0])
        assert len(lines) == s[0]
        code = assembled(''.join(deeply(lambda: written(rt.call('jit.text.line', [line]))) for line in lines), tmp_path)
        made += 1
        for x in [*rng.sample(EDGES, 3), rng.randrange(-9, 30), rng.randrange(LOW, HIGH)]:
            got = run(code, 0, x)
            if got[2] == 3:                      # only if a number really does not fit
                big += 1
                with pytest.raises(TooBig):
                    exact(rt, prog, x)
            else:
                assert got == [0, rt.run_code(prog, x), 0], (prog, x)
        assert run(code, 1, 5)[2] == 9           # what is not a number goes to the interpreter
    assert made > 280 and big > 10


def test_left_to_the_interpreter(rt):
    """Programs that jit does not make code for come back as they are, and so does everything in the Python runtime."""
    x = 'D', 1

    def rec(steps, result, defs=0):
        return 'rec', (defs, (x, (steps, result)))
    loop = ('f', (x, (((2, ('call', ('f', x))), 0), ('D', 2)))), 0
    for prog in (('id', 0), ('call', 'f'), 7, 'red',
                 rec(0, ('P', (x, x))), rec(0, number('red')), rec(0, number((1, 2))),
                 rec(((2, ('op', ('fst', x))), 0), ('D', 2)),
                 rec(((2, ('op', ('div', ('P', (number(5), x))))), 0), ('D', 2)),
                 rec(((2, ('op', ('mod', ('P', (x, number(0)))))), 0), ('D', 2)),
                 rec(((2, ('call', ('g', x))), 0), ('D', 2)),
                 rec(((3, ('call', ('f', x))), 0), ('D', 3), loop),
                 rec(((3, ('call', ('f', x))), 0), x, loop),               # never ends, although nothing needs it
                 rec(((3, ('op', ('stop', x))), 0), x)):
        assert rt.call('jit.code', [prog, 1, 2]) == 0, prog
        assert rt.call('jit', [prog]) == prog
    assert rt.call('jit.code', [rec(0, x), 1, 2]) != 0
    assert rt.call('jit', [rec(0, x)]) == rec(0, x)


# ------------------------------------------------------------ native programs that do it

@needs_tools
def test_sums(folder, monkeypatch):  # noqa: F811
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    path = folder / 'sums.chyp'
    assert main(['compile', str(path)]) == 0
    for args in ('0 7', '1 9', '2 30', '5 12', '13 6', '3 -4'):
        assert native(path, *args.split()) == reference(path, *args.split())
    assert native(path, '2', '3000000') == (0, b'9000004500000500000\n', b'')
    assert native(path, '9', '1000') == TOO_BIG


@needs_tools
def test_no_room_for_machine_code(folder, monkeypatch):  # noqa: F811
    """Then the interpreter runs the program."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    monkeypatch.setattr(native_module, 'MACHINE', 61440 + 16)     # jit.all.room, and too little for a second one
    text = open(os.path.join(EXAMPLES, 'sums.chyp')).read().split('def main')[0]
    path = folder / 'small.chyp'
    path.write_text(text + """
# (n . x) -> ((program . the same program, made again) . x)
def twice = copy ; (fst ; copy ; special * special ; cons) * snd ; cons
def answers = copy ; (copy ; (fst ; fst) * snd ; run) * (copy ; (fst ; snd) * snd ; run) ; cons
def main = two.arguments ; (cons ; twice ; copy ; fst * answers ; cons) * id ; print.value
""")
    assert main(['compile', str(path)]) == 0
    status, out, _ = native(path, '5', '3')
    assert status == 0 and out.count(b'(mcall . jit)') == 1 and out.count(b'(rec ') + out.count(b' rec ') == 1
    assert out.endswith(b' 243 . 243)\n')
    if os.geteuid() == 0:                        # where there is no `as`, both programs are for the interpreter
        inside = folder / 'nothing.else'
        inside.mkdir()
        shutil.copy(folder / 'build' / 'small', inside)
        done = subprocess.run(['chroot', str(inside), '/small', '5', '3'], capture_output=True)
        assert done.returncode == 0 and b'mcall . jit' not in done.stdout and done.stdout.endswith(b' 243 . 243)\n')


def number_definitions(rng, count):
    """Definitions f0, f1, ... of a pair (known . x) of numbers, for programs that can be machine code."""
    defs = []

    def expr(depth, before):
        k = rng.random()
        if depth == 0 or k < .1:
            return rng.choice(['fst', 'snd', 'snd', '(del ; n.0)', '(del ; n.2)', '(del ; n.7)'])
        a, b = expr(depth - 1, before), expr(depth - 1, before)
        if k < .5:
            return f'(copy ; {a} * {b} ; {rng.choice(["add", "sub", "mul", "eq", "lt", "band", "bor", "bxor"])})'
        if k < .6:
            return f'({a} ; id * n.{rng.choice([2, 7])} ; {rng.choice(["div", "mod"])})'
        if k < .75 and before:
            return f'(copy ; {a} * {b} ; cons ; f{rng.randrange(before)})'
        if k < .8:
            return f'(copy ; copy * id ; {a} * {b} * {expr(depth - 1, before)} ; ite)'
        n = len(defs)
        defs.extend(['', ''])
        for i in (n, n + 1):
            defs[i] = f'def br{i} = {expr(depth - 1, before)}'
        return f'(copy ; ({a} * quote.br{n} * quote.br{n + 1} ; ite) * id ; run)'
    for i in range(count):
        defs.append(f'def f{i} = {expr(rng.randrange(2, 5), i)}')
    return defs


@needs_tools
@pytest.mark.parametrize('seed, definitions', [(0, number_definitions), (1, number_definitions), (2, random_definitions)])
def test_programs_made_and_turned_into_machine_code(folder, monkeypatch, seed, definitions):  # noqa: F811
    """Random definitions, specialized by the native program, with and without `jit`."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    rng = random.Random(seed)
    programs = [*(f'f{i}' for i in range(8)), 'r0', 'r1', 'r2']
    pick = ['def pick11 = del ; n.0']
    for i, name in reversed(list(enumerate(programs))):
        pick += [f'def pick{i} = copy ; ((id * n.{i} ; eq) * quote.found{i} * quote.pick{i + 1} ; ite) * id ; run', f'def found{i} = del ; quote.{name}']
    made = MADE_MAIN.split('# (p . (known . x))')[0] + """
# (program . (the same after jit . x)) -> what they give, and 2 if there is machine code or else 1
def test.run = copy ; (copy ; fst * (snd ; snd) ; run) * (copy ; (snd ; unpair ; run) * (snd ; fst ; fst ; id * s.mcall ; eq ; id * n.1 ; add) ; cons) ; cons
# (p . (known . x))
def test = copy ; (copy ; fst * (snd ; fst) ; smix.plain) * (snd ; snd) ; cons ; copy ; fst * (copy ; (fst ; jit) * snd ; cons) ; cons ; test.run
def main = two.arguments ; ((copy ; (id * n.11 ; mod ; pick) * (id * n.11 ; div ; value)) * value ; id * cons ; cons ; test) * id ; print.value
"""
    text = '\n'.join([*definitions(rng, 8), RECURSIVE, *pick, 'def pick = pick0', made])
    gens = [f'gen {w} : 0 -> 1' for w in sorted(set(re.findall(r'(?:quote|n|s)\.\w[\w.]*', text)))]
    path = folder / 'made.chyp'
    path.write_text('\n'.join(['import lib.run', 'import lib.process', 'import lib.mix', 'import lib.jit', *gens,
                               *(f'gen r{i} : 1 -> 1' for i in range(3)), text]))
    assert main(['compile', str(path)]) == 0
    count = 0
    for k in range(11 * 6):
        args = str(k), str(rng.randrange(-12, 20))
        (status, out, err), want = native(path, *args), reference(path, *args)
        if status and any(abs(int(n)) > HIGH for n in re.findall(rb'\d+', want[1])):
            continue
        count += out.endswith(b' . 2)\n')
        assert (status, re.sub(rb' \. [12]\)\n$', b'', out), err) == (0, re.sub(rb' \. 1\)\n$', b'', want[1]), b''), args
    if definitions is number_definitions:
        assert count > 25
