"""Programs with the program counter in their state: against the real processor, one instruction at a time, and against execute."""
import os
import random
import re
import shutil
import subprocess

import pytest

from byssus.check import check_file, quick
from byssus.cli import main
from byssus.export import exported
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE, specialize, with_supercompiler
from byssus.values import Name
from byssus.x86.counter import SIZE, Program, with_counter
from byssus.x86.execute import Lines, written
from byssus.x86.syntax import TEXT

HERE = os.path.dirname(os.path.abspath(__file__))
LINUX = os.path.join(HERE, '..', 'examples', 'linux')
FLAGS = ['-fno-stack-protector', '-fno-asynchronous-unwind-tables', '-fcf-protection=none', '-fno-inline', '-ffreestanding',
         '-fno-align-functions', '-fno-align-jumps', '-fno-align-loops', '-mgeneral-regs-only']
needs_gcc = pytest.mark.skipif(not shutil.which('gcc') or os.uname().machine != 'x86_64', reason='needs gcc on x86-64')
REGS = 16

LOOP = '''	.text
	.globl	_start
_start:
	movl	$5, %ebx
.L1:
	subl	$1, %ebx
	jne	.L1
	movl	$60, %eax
	movl	%ebx, %edi
	syscall
'''
CALLS = '''	.text
	.globl	_start
_start:
	movl	$5, %edi
	call	twice
	movq	%rax, %rdi
	call	twice
	movq	%rax, %rdi
	movl	$60, %eax
	syscall
twice:
	leaq	(%rdi,%rdi), %rax
	ret
'''


def source(name):
    with open(os.path.join(LINUX, name + '.s')) as f:
        return f.read()


def follow(text, folder, name='prog'):
    if not os.path.isdir(os.path.join(folder, 'lib')):
        shutil.copytree(PRELUDE, os.path.join(folder, 'lib'))
    return with_counter(folder, name, text, '_start')


def unlisted(v, n):
    out = []
    for _ in range(n - 1):
        out.append(v[0])
        v = v[1]
    return [*out, v]


# ------------------------------------------------------------ against the real processor
def natively(src, text, folder):
    """[(number of the instruction, registers)], what it printed, the exit status, and label -> address."""
    first = {line: k for k, (line, _, _) in enumerate(src.code)}
    marked = []
    for i, raw in enumerate(text.splitlines(), 1):
        if i in first:
            m = re.match(r'(\s*[\w.$]+\s*:)(.*)', raw)
            raw = f'{m[1]} at_{first[i]}: {m[2]}' if m else f'at_{first[i]}: {raw}'
        marked.append(raw)
    asm, obj, exe, step = [os.path.join(folder, n) for n in ('n.s', 'n.o', 'n', 'step')]
    with open(asm, 'w') as f:
        f.write('\n'.join(marked) + '\n')
    subprocess.run(['as', '-L', asm, '-o', obj], check=True)
    subprocess.run(['ld', '-static', obj, '-o', exe], check=True)
    subprocess.run(['gcc', os.path.join(HERE, 'step.c'), '-o', step], check=True)
    r = subprocess.run([step, exe], capture_output=True, check=True, timeout=60)
    *rows, last = r.stdout.decode().splitlines()
    names = {}
    for l in subprocess.run(['nm', exe], capture_output=True, text=True, check=True).stdout.splitlines():
        a, _, n = l.split()
        names[n] = int(a, 16)
    where = {a: int(n[3:]) for n, a in names.items() if re.fullmatch(r'at_\d+', n)}
    steps = [[int(x) for x in row.split()] for row in rows]
    return [(where[row[REGS]], row[:REGS]) for row in steps], r.stderr, int(last.split()[1]), names


def compare(text, folder):
    """The counter is the same at each step, and so is each register that has a value."""
    s = follow(text, folder)
    src = s.program.src
    states = deeply(lambda: list(s.states()))
    rows, printed, status, names = natively(src, text, folder)
    assert (s.status, b''.join(d for _, d in written(s.printed))) == (status, printed)
    assert [(state[0] - TEXT) // SIZE for state in states[:-1]] == [k for k, _ in rows]
    # where the model's addresses are on the real processor
    data = {a: names[n] for n, a in src.labels.items() if n in names and a < TEXT}
    code = {TEXT + SIZE * k: names[f'at_{k}'] for k in range(len(src.code))}
    apart = {}                                      # distances in a table of code, where instructions have other sizes
    for n, a in src.labels.items():
        for m, b in src.labels.items():
            if n in names and m in names:
                apart.setdefault((a - b) % 2**32, set()).add((names[n] - names[m]) % 2**32)
    top, unset = rows[0][1][7], set()
    for (k, regs), state in zip(rows, states):
        for reg, real, model in zip(ORDER, regs, unlisted(state, 20)[1:]):
            if reg not in unset:
                same = {model, model + 16 + top, code.get(model), *(at + model - a for a, at in data.items() if a <= model)}
                assert real in same or real % 2**32 in apart.get(model % 2**32, ()), (src.code[k], reg)
        for i in src.ins[k]:
            unset = unset - set(i.outs) | set(i.unset if i.kind == 'op' else i.outs)
            if i.kind == 'syscall':
                unset |= {'rcx', 'r11'}
    return s, {k for k, _ in rows}


ORDER = ['rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rbp', 'rsp', *(f'r{i}' for i in range(8, 16))]


@needs_gcc
@pytest.mark.parametrize('level', '0123')
@pytest.mark.parametrize('pic', ['-fno-pie', '-fPIE'])
@pytest.mark.parametrize('name', ['print_power', 'switch'])
def test_c(name, pic, level, tmp_path):
    """gcc makes a table of addresses for the switch, and calls through pointers."""
    path = os.path.join(HERE, 'switch.c') if name == 'switch' else os.path.join(LINUX, name + '.c')
    subprocess.run(['gcc', '-S', *FLAGS, '-O' + level, pic, path, '-o', str(tmp_path / 'p.s')], check=True)
    s, _ = compare((tmp_path / 'p.s').read_text(), str(tmp_path))
    if name == 'switch':
        assert any(a and a[0][0] == '*' for _, _, a in s.program.src.code)


@needs_gcc
def test_jumps(tmp_path):
    s, ran = compare(source('jumps'), str(tmp_path))
    never = {k for k, (_, _, a) in enumerate(s.program.src.code) if a and a[0] == '$120'}
    assert len(never) == 3 and not never & ran
    assert written(s.printed) == [(1, b'ab2\n')]


@needs_gcc
@pytest.mark.parametrize('text', [LOOP, CALLS, source('go_there')], ids=['loop', 'calls', 'go_there'])
def test_small(text, tmp_path):
    compare(text, str(tmp_path))


BYTE = {'rax': 'al', 'rbx': 'bl', 'rcx': 'cl', 'rdx': 'dl', 'rsi': 'sil', 'rdi': 'dil', 'r8': 'r8b', 'r9': 'r9b'}
OPS = ['addq', 'subq', 'xorq', 'andq', 'orq', 'imulq']


def program(rng):
    """Blocks in a random order. Each one does some arithmetic, counts r15 down, and picks the next one in some way."""
    n = rng.randint(4, 9)
    regs = list(BYTE)
    out = ['\t.text', '\t.globl _start', '_start:', f'\tmovl ${rng.randint(5, 40)}, %r15d']
    out += [f'\tmovq ${rng.randint(-2**31, 2**31 - 1)}, %{r}' for r in regs]
    for b in rng.sample(range(n), n):
        out.append(f'block{b}:')
        for _ in range(rng.randint(1, 4)):
            a, c = rng.choice(regs), rng.choice(regs)
            out.append(f'\t{rng.choice(OPS)} ' + (f'%{a}, %{c}' if rng.random() < .7 else f'${rng.randint(-99, 99)}, %{c}'))
        out += ['\tsubl $1, %r15d', '\tje stop']
        t, r = rng.randrange(n), rng.choice(regs)
        out += [
            # from a table, by a number that was worked out; the same with `ret`
            [f'\tmovq %{r}, %r10', '\tandl $7, %r10d', '\tjmp *table(,%r10,8)'],
            [f'\tmovq %{r}, %r10', '\tandl $7, %r10d', '\tleaq table(%rip), %r11', '\tpushq (%r11,%r10,8)', '\tret'],
            # one of two, without a conditional jump
            [f'\tleaq block{t}(%rip), %r12', f'\tleaq block{rng.randrange(n)}(%rip), %r13', f'\ttestb $1, %{BYTE[r]}',
             '\tcmovne %r13, %r12', '\tjmp *%r12'],
            # a call that never comes back here, and one that does
            [f'\tleaq block{t}(%rip), %r14', '\tcall *%r14'],
            ['\tcall helper', f'\tjmp block{t}'],
            [f'\tcmpq ${rng.randint(-50, 50)}, %{r}', f'\t{rng.choice(["jl", "jge", "je", "ja", "jbe"])} block{t}', f'\tjmp block{rng.randrange(n)}'],
            # the counter plus a number: over the jump that comes next
            [f'\tcall here{b}', f'here{b}:', '\tpopq %r14', f'\taddq $there{b}-here{b}, %r14', '\tjmp *%r14', '\tjmp stop', f'there{b}:',
             f'\tjmp block{t}'],
        ][rng.randrange(7)]
    out += ['helper:', '\taddq $3, %rax', '\tret', 'stop:', '\tmovl $60, %eax', '\tandl $127, %edi', '\tsyscall',
            '\t.data', 'table:', *(f'\t.quad block{rng.randrange(n)}' for _ in range(8))]
    return '\n'.join(out) + '\n'


@needs_gcc
@pytest.mark.parametrize('seed', range(int(os.environ.get('SEEDS', 16))))
def test_random(seed, tmp_path):
    compare(program(random.Random(seed)), str(tmp_path))


# ------------------------------------------------------------ the process of chapter 7
def test_trace_is_the_counter(tmp_path):
    s = follow(source('jumps'), str(tmp_path), 'jumps')

    def go():
        states = list(s.states())
        code, start = s.rt.call('jumps.code', []), s.rt.call('jumps.start', [])
        inputs = 0
        for _ in states[1:]:
            inputs = (code, inputs)
        end, outputs = s.rt.call('state.trace', [s.rt.quotes['pc.process'], start, inputs])
        assert end == states[-1]
        assert unlisted(outputs, len(states)) == [state[0] for state in states[1:]] + [0]
    deeply(go)


def test_other_code_while_it_runs(tmp_path):
    """The code is an input, so after two steps another one can come in: here one where nothing jumps back."""
    s = follow(LOOP, str(tmp_path))
    rt = s.rt

    def go():
        first = rt.call('prog.code', [])
        lines = unlisted(first, len(s.program.at) + 1)
        assert lines[2][1] == ('call', Name('do.jne.L1'))
        lines[2] = (lines[2][0], ('call', Name('pc.skip.one')))
        second = lines.pop()
        for line in reversed(lines):
            second = (line, second)
        state = rt.call('prog.start', [])
        for _ in range(2):
            state = rt.call('pc.step', [state, first])
        assert rt.call('pc.run', [state, first]) == (0, 0)
        assert rt.call('pc.run', [state, second]) == (4, 0)
    deeply(go)


def test_outside_of_the_code(tmp_path):
    rt = follow(LOOP, str(tmp_path)).rt
    code = deeply(lambda: rt.call('prog.code', []))
    assert rt.call('pc.step', [(TEXT + 1, 7), code]) == (0, -1)
    assert rt.call('pc.run', [(TEXT + 1, 7), code]) == -1
    assert rt.call('pc.skip.one', [(100, 7)]) == (104, 7)


# ------------------------------------------------------------ when the code is known
def left_over(s):
    """The program for this code and its first address, and in how many places it has an address of the code."""
    rt = with_supercompiler(s.rt.prog)
    name = s.program.name

    def go():
        ready = rt.call('pc.ready', [rt.call(name + '.code', [])])
        value = specialize(rt, 'pc.go', [ready, s.program.start])
        return ready, value, exported(value, name + '_known', ('call', 'pc.go', ('D', 0)))
    ready, value, module = deeply(go)
    code = {f'n.{TEXT + SIZE * k}' for k in range(len(s.program.at) + 1)}
    found = sum(str(f.body.edge_data(e).value) in code for f in module.functions for e in f.body.edges())
    return rt, ready, value, found


@pytest.mark.parametrize('text, gone', [(LOOP, True), (CALLS, False)], ids=['loop', 'calls'])
def test_known_code_and_execute(text, gone, tmp_path):
    """The counter disappears, unless there is a `ret`. From each state, what is left, the processor, and execute's line agree."""
    s = follow(text, str(tmp_path))
    rt, ready, left, found = left_over(s)
    assert (found == 0) == gone
    lines = Lines(text, '_start', 'drawn')
    (tmp_path / 'drawn.chyp').write_text(lines.text())
    drawn = load(str(tmp_path / 'drawn.chyp'))
    assert not drawn.errors
    other = Runtime(drawn)
    rng = random.Random(1)

    def go():
        code, start = rt.call('prog.code', []), rt.call('prog.start', [])
        assert rt.run_code(left, start[1]) == rt.call('prog', [])
        for counter, rest in list(s.states())[:-1]:
            tries = [rest]
            if gone:                                    # other registers too, small so that the loop ends soon
                for _ in range(3):
                    vs = unlisted(rest, 19)
                    v = vs[-1]
                    for x in reversed([*(rng.randint(1, 9) for _ in range(7)), *vs[7:-1]]):
                        v = (x, v)
                    tries.append(v)
            for r in tries:
                want = other.run_code(('call', Name(lines.at((counter - TEXT) // SIZE))), r)
                assert rt.call('pc.run', [(counter, r), code]) == want == rt.call('pc.go', [ready, counter, r])
    deeply(go)


# ------------------------------------------------------------ what is proved, and the command
def test_the_proofs(tmp_path):
    shutil.copytree(LINUX, tmp_path / 'linux')
    jump = tmp_path / 'linux' / 'go_there_jump.chyp'
    for path in (os.path.join(PRELUDE, 'processor_laws.chyp'), str(jump)):
        r = quick(lambda: check_file(path))
        assert r.ok, r.errors
    # to another line it does not go
    text = jump.read_text()
    assert text.count('; go_there.at_9\nproof') == 1
    jump.write_text(text.replace('; go_there.at_9\nproof', '; go_there.at_6\nproof'))
    assert not quick(lambda: check_file(str(jump))).ok


@pytest.mark.parametrize('name', ['jumps', 'go_there'])
def test_the_example_is_what_the_command_writes(name, tmp_path):
    shutil.copy(os.path.join(LINUX, name + '.s'), tmp_path)
    assert main(['execute', str(tmp_path / (name + '.s')), '--counter']) == 0
    with open(os.path.join(LINUX, name + '_counter.chyp')) as f:
        assert (tmp_path / f'{name}_counter.chyp').read_text() == f.read()


def test_command(tmp_path, capsys):
    p = tmp_path / 'jumps.s'
    p.write_text(source('jumps'))
    assert main(['execute', str(p)]) != 0                    # only with --counter
    assert 'computed address' in capsys.readouterr().err
    assert main(['execute', str(p), '--counter']) == 0
    seen = capsys.readouterr()
    assert seen.out == 'ab2\n' and 'exit status 0' in seen.err and 'not proved' in seen.err
    assert main(['execute', str(p), '--counter', '--as', 'x']) != 0
    (tmp_path / 'loop.s').write_text(LOOP)
    assert main(['execute', str(tmp_path / 'loop.s'), '--counter']) == 0
    assert main(['specialize', str(tmp_path / 'loop_counter.chyp'), 'pc.go', 'loop.code ; pc.ready', f'n.{TEXT}', '--as', 'left', '--no-proof']) == 0
    code = [l for l in (tmp_path / 'left.chyp').read_text().splitlines() if l[0:1] != '#']
    assert code and not any(f'n.{TEXT + SIZE * k}' in l for l in code for k in range(7))


@pytest.mark.parametrize('body, message', [
    ('\tmovl $39, %eax\n\tsyscall\n', 'system call is not supported'),
    ('\tmovl $1, %eax\n', 'where there is no code'),
    ('\tmovl $7, %eax\n\tjmp *%rax\n', 'goes on at 7, where there is no code'),
    ('.L1:\n\tjmp .L1\n', 'still running'),
    ('\tmovl $1, %eax\n\tmovl $1, %edi\n\tsyscall\n\tmovq %rcx, %rax\n', 'uses rcx, which has no value'),
    ('\tmovdqa %xmm0, %xmm1\n', 'line 3: vector instructions'),
    ('\tmovl $1, %eax\n\tshlq $2, %rax\n\tadcq $1, %rbx\n', 'carry flag'),
    ('\tcpuid\n', 'cpuid'),
])
def test_refusals(body, message, tmp_path):
    s = follow('\t.text\n_start:\n' + body, str(tmp_path))
    with pytest.raises(Exception, match=re.escape(message)):
        deeply(lambda: list(s.states(20)))


def test_labels_that_are_spelled_alike():
    p = Program('\t.text\n_start:\n.L1:\n\tje L1\nL1:\n\tje .L1\n\tret\n', '_start', 'p')
    assert sorted(p.places.values()) == [TEXT, TEXT + SIZE]
