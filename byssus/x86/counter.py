"""A whole program with the program counter in its state: one step reads the instruction at the counter.

execute.py draws one definition for each line, and a jump is the name of the next one. That can't say where a computed address
goes. Here the program is data instead, a list of (address . instruction), and the counter is the first wire of the state. The
loop that runs it is lib/processor.chyp, which knows nothing about x86-64, and Linux is lib/x86/system/counter.chyp.
What each instruction computes is read by decode.py, as everywhere.
"""
from __future__ import annotations

import os
import re
from typing import Any, Iterator, Optional

from ..diagram import Diagram, term
from ..files import Problem, loaded, ours
from ..kernel.graph import Graph
from ..runtime import Runtime, deeply
from .decode import Ins, Instruction, Source
from .draw import data_of
from .execute import BUS
from .registers import CARRY, LANES, MEM
from .syntax import TEXT, AsmError

SIZE = 4            # every instruction takes 4 addresses, as in decode.py. The real ones take 1 to 15
MADE = '# Made by byssus execute --counter.'


class Counted(Instruction):
    """Also jumps and calls to an address from a register or from memory."""

    def control(self, name: str, a: list[str]) -> bool:
        name = name.removeprefix('notrack').strip()
        if name == '' and a:                                   # `notrack jmp *%rax` is read as one instruction `notrack`
            name, *rest = a[0].split(None, 1)
            a = [*rest, *a[1:]]
        if name in ('jmp', 'jmpq', 'call', 'callq') and a and a[0][:1] == '*':
            to = self.get(a[0][1:], 64)
            if name.startswith('call'):                        # the place to go is read before the stack changes
                self.do('push', 'rsp', TEXT + SIZE * (self.k + 1), MEM, outs=('rsp', MEM))
            self.steps.append(Ins(self.line, 'computed', args=[to]))
            return True
        return bool(super().control(name, a))


class Code(Source):
    def attempt(self, k: int, line: int, name: str, args: list[str]) -> list[Ins]:
        try:
            return Counted(self, k, line).read(name, args)
        except AsmError as e:
            return [Ins(line, 'bad', str(e))]


class Program:
    """The chyp file for a program: a box for each instruction, and the list of all of them."""

    def __init__(self, text: str, start: str, name: str) -> None:
        self.src = src = Code(text)
        self.name = name
        if src.labels.get(start, 0) < TEXT:
            raise AsmError(f'there is no {start} in this file')
        self.start = src.labels[start]
        self.boxes: dict[str, Graph] = {}           # what an instruction does to the counter and the 22 wires
        self.places: dict[str, int] = {}            # a box that goes to a place -> the address
        self.missing: dict[int, str] = {}           # instructions that can't be drawn, which only matters when the program gets there
        self.at = [self.instruction(k) for k in range(len(src.code))]
        self.memory = data_of(src, [a for a in src.labels.values() if a < TEXT])

    def spell(self, k: int) -> str:
        _, name, args = self.src.code[k]
        words = [re.sub(r'\W+', '_', a.replace('*', 'to_').replace('%', '').replace('$', '').replace('-', 'm')).strip('_') for a in args]
        return '.'.join(['do', name, *words])

    def goes(self, k: int) -> str:
        """The box that puts the address of this instruction in the counter."""
        at = TEXT + SIZE * k
        label = next((n for n, a in self.src.labels.items() if a == at), str(at))
        name = 'to.' + re.sub(r'\W+', '_', label).strip('_')
        if self.places.get(name, at) != at:         # .L1 and L1 are spelled the same
            name = f'to.{at}'
        self.places[name] = at
        return name

    def instruction(self, k: int) -> str:
        """The box for this instruction. Two instructions with the same text have the same box, wherever they are."""
        steps = self.src.ins[k]
        bad = next((i.box for i in steps if i.kind == 'bad'), '')
        used = [r for i in steps for r in (*i.args, *i.outs)]
        if any(r in LANES for r in used):
            bad = f'line {self.src.code[k][0]}: vector instructions only work in functions, not in whole programs'
        if any(r == CARRY for r in used):
            bad = f'line {self.src.code[k][0]}: reading the carry flag only works in functions, not in whole programs'
        if bad:
            self.missing[k] = bad
            return 'pc.other'
        d = Diagram(1 + len(BUS))
        old = dict(zip(BUS, d.inputs[1:]))
        env = dict(old)
        after = d.box('add', [d.inputs[0], d.value(SIZE)])[0]
        following, whole = after, None

        def pack(counter: int) -> list[int]:
            return d.box('pc.pack', [counter, *(env[r] for r in BUS)])
        for i in steps:
            # a call pushes the counter, which is the address after it
            push = i.kind == 'op' and i.box == 'x86.push' and i.args[1] == TEXT + SIZE * (k + 1) and steps[-1].kind != 'op'
            args = [after if push and n == 1 else d.value(a) if isinstance(a, int) else env[a] for n, a in enumerate(i.args)]
            if i.kind == 'op':
                env.update(zip(i.outs, d.box(i.box, args, len(i.outs))))
            elif i.kind == 'forget':
                env.update({o: d.box('x86_undefined', [])[0] for o in i.outs})
            elif i.kind in ('jump', 'call'):
                following = d.value(TEXT + SIZE * i.target)
            elif i.kind == 'computed':
                following = args[0]
            elif i.kind == 'branch':
                # two programs, so that what comes later can be worked out for each of them (see lib/processor_known.chyp)
                there = d.box('quote.' + self.goes(i.target), [])[0]
                which = d.box('ite', [args[0], there, d.box('quote.pc.on', [])[0]])[0]
                whole = d.box('run', [which, pack(after)[0]])
            elif i.kind == 'ret':
                following = d.box('x86_load64', [old['rsp'], old[MEM]])[0]
            elif i.kind == 'syscall':
                whole = d.box('pc.syscall', [after, *(env[r] for r in BUS)])
        g = d.graph(whole or pack(following))
        base, n = self.spell(k), 2
        name = base
        while name in self.boxes and term(self.boxes[name]) != term(g):
            name, n = f'{base}.v{n}', n + 1
        self.boxes[name] = g
        return name

    def text(self) -> str:
        n = self.name
        s = Diagram(0)
        table = s.value(0)
        for k in reversed(range(len(self.at))):
            line = s.box('cons', [s.value(TEXT + SIZE * k), s.box('quote.' + self.at[k], [])[0]])[0]
            table = s.box('cons', [line, table])[0]
        code = s.graph([table])
        m = Diagram(0)
        begin = m.graph(m.box('pc.start', [m.value(self.start), m.value(self.memory)]))
        places = {}
        for b, a in self.places.items():
            e = Diagram(1)
            places[b] = e.graph(e.box('cons', [e.value(a), e.box('snd', [e.inputs[0]])[0]]))
        every = [*places.values(), *self.boxes.values(), code, begin]
        labels = {str(g.edge_data(e).value) for g in every for e in g.edges()}
        lines = ['import lib.x86.system.counter', 'import lib.processor_known', '']
        lines += [f'gen {l} : 0 -> 1' for l in sorted(labels) if l.split('.')[0] in ('n', 'quote')]
        if places:
            lines += ['', '# --- where conditional jumps go: state -> state', *(f'def {b} = {term(g)}' for b, g in places.items())]
        lines += ['', '# --- the instructions: counter, 22 wires -> next state']
        lines += [f'def {b} = {term(g)}' for b, g in self.boxes.items()]
        lines += ['', '# --- the code: (address . instruction)', f'def {n}.code = {term(code)}',
                  '', '# --- the state at the start', f'def {n}.start = {term(begin)}',
                  '', '# --- all of it', f'def {n} = {n}.start * {n}.code ; pc.run']
        return '\n'.join(lines) + '\n'


def careful(src: Source, k: int, unset: set[str]) -> set[str]:
    """The wires without a value after this instruction. Stops where one of them is used: the diagram has a 0 there."""
    for i in src.ins[k]:
        bad = unset & {a for a in i.args if isinstance(a, str)}
        if bad:
            raise Problem(f'line {src.code[k][0]} uses {min(bad)}, which has no value')
        unset = unset - set(i.outs) | set(i.unset if i.kind == 'op' else i.outs)
        if i.kind == 'syscall':
            unset |= {'rcx', 'r11'}
    return unset


class Steps:
    """A run, one step of the Chyp box at a time."""

    def __init__(self, program: Program, rt: Runtime) -> None:
        self.program, self.rt = program, rt
        self.count = 0
        self.status: Any = None
        self.printed: Any = 0

    def states(self, limit: Optional[int] = None) -> Iterator[Any]:
        """The state before each instruction, and the last one, whose counter is 0. Needs a deep stack, see `deeply`."""
        name, src = self.program.name, self.program.src
        code = self.rt.call(name + '.code', [])
        state = self.rt.call(name + '.start', [])
        self.count = 0
        unset: set[str] = set()
        while state[0] != 0:
            yield state
            if self.count == limit:
                raise Problem(f'still running after {limit} lines; allow more with --limit')
            k, off = divmod(state[0] - TEXT, SIZE)
            if off or not 0 <= k < len(src.code):
                raise Problem(f'the program goes on at {state[0]}, where there is no code')
            if k in self.program.missing:
                raise Problem(self.program.missing[k])
            unset = careful(src, k, unset)
            state = self.rt.call('pc.step', [state, code])
            self.count += 1
        if not isinstance(state[1], tuple):
            raise Problem(f'line {src.code[k][0]}: this system call is not supported, only 1 (write) and 60 (exit)')
        self.status, self.printed = state[1]
        yield state


def with_counter(folder: str, stem: str, text: str, start: str) -> Steps:
    """Write stem_counter.chyp, and load it."""
    if not stem.isidentifier():
        raise Problem(f'{stem}.s: the name of the file has to be a plain name')
    path = os.path.join(folder, stem + '_counter.chyp')
    ours(path, MADE)
    program = Program(text, start, stem)
    with open(path, 'w') as f:
        f.write(f'{MADE}\n# The program {stem}.s as data: a box for each instruction, and the list of them with their addresses.\n{program.text()}')
    return Steps(program, Runtime(deeply(lambda: loaded(path))))
