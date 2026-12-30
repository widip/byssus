"""Run a whole program by rewriting its diagram, one step for each executed line.

Every line of the assembly file becomes a definition that does its instruction
and goes on with the next line. The state of the processor is a row of constants
in front of it. One step rewrites `state ; line_k` to `new state ; line_m`; it is
a lemma, whose own steps open the instruction and work out its operations. The
new state is read off the diagram, so nothing here computes besides the rules.
"""
from __future__ import annotations

import os
import re
from typing import Any, Iterator, Optional

from ..check import check_file, quick
from ..diagram import Diagram, Unsupported, box_graph, term
from ..files import Problem, Rejected, load_with_rules, ours, rejected
from ..kernel.graph import Graph
from ..kernel.rule import Rule
from ..loader import Loaded, prim_name
from ..prove import Step, by_lines
from ..rewriter import LAWS, Try
from ..runtime import deeply
from .decode import Ins, Source
from .draw import data_of
from .optimize import Optimizer
from .registers import CARRY, LANES, MEM, ORDER
from .syntax import TEXT, AsmError

BUS = [*ORDER, 'out']
MADE = '# Made by byssus execute.'
SYSCALLS = {1: 'write', 60: 'exit'}


class Lines:
    """The chyp file for a program: one definition per line of assembly."""

    def __init__(self, text: str, start: str, name: str) -> None:
        self.src = src = Source(text)
        self.name = name
        if src.labels.get(start, 0) < TEXT:
            raise AsmError(f'there is no {start} in this file')
        self.entry = (src.labels[start] - TEXT) // 4
        self.defs: dict[str, Graph] = {}
        self.boxes: dict[str, Graph] = {}
        self.returns: list[int] = []               # the instructions after calls
        self.gens: dict[str, tuple[int, int]] = {}
        self.reach()
        for k in sorted(self.used):
            self.line(k)

    def reach(self) -> None:
        self.used: set[int] = set()
        todo = [self.entry]
        while todo:
            k = todo.pop()
            if k in self.used or k >= len(self.src.ins):
                continue
            self.used.add(k)
            steps = self.src.ins[k]
            last = steps[-1] if steps else Ins(0, 'op')
            kinds = {i.kind: i.target for i in steps}
            if 'call' in kinds:
                todo += [kinds['call'], k + 1]
                self.returns.append(k + 1)
            elif last.kind == 'jump':
                todo.append(last.target)
            elif last.kind == 'branch':
                todo += [last.target, k + 1]
            elif last.kind not in ('ret', 'bad'):
                todo.append(k + 1)

    def at(self, k: int) -> str:
        """The definition for instruction k."""
        return f'line_{self.src.code[k][0]}' if k in self.used else 'linux.unknown'

    def spell(self, k: int) -> str:
        _, name, args = self.src.code[k]
        words = [re.sub(r'\W+', '_', a.replace('%', '').replace('$', '').replace('-', 'm')).strip('_') for a in args]
        return '.'.join([name, *words])

    def go(self, d: Diagram, program: int, env: dict[str, int]) -> Graph:
        return d.graph(d.box('run', [program, d.pack([env[r] for r in BUS])]))

    def line(self, k: int) -> None:
        """This instruction, and then the next line."""
        steps = self.src.ins[k]
        if steps and steps[0].kind == 'bad':
            here = Diagram(len(BUS))          # only a mistake when the program gets here
            self.defs[self.at(k)] = here.graph(here.box('linux.unknown', here.inputs))
            return
        if any(r in LANES for i in steps for r in (*i.args, *i.outs)):
            raise AsmError(f'line {self.src.code[k][0]}: vector instructions only work in functions, not in whole programs')
        if any(r == CARRY for i in steps for r in (*i.args, *i.outs)):
            raise AsmError(f'line {self.src.code[k][0]}: reading the carry flag only works in functions, not in whole programs')
        d = Diagram(len(BUS))
        env = dict(zip(BUS, d.inputs))
        after, whole, name = self.at(k + 1), None, self.spell(k)

        def quote(n: str) -> int:
            return d.box('quote.' + n, [])[0]
        for i in steps:
            args = [d.value(a) if isinstance(a, int) else env[a] for a in i.args]
            if i.kind == 'op':
                env.update(zip(i.outs, d.box(i.box, args, len(i.outs))))
            elif i.kind == 'forget':
                env.update({o: d.box('x86_undefined', [])[0] for o in i.outs})
            elif i.kind in ('jump', 'call'):
                after = self.at(i.target)
            elif i.kind == 'branch':
                there = self.at(i.target)
                name = f'{self.src.code[k][1]}.{there}.or.{after}'
                whole = self.go(d, d.box('ite', [args[0], quote(there), quote(after)])[0], env)
            elif i.kind == 'ret':
                # back to the address on the stack, whatever it is
                whole = self.go(d, d.box('assoc', [d.box('x86_load64', [d.inputs[BUS.index('rsp')], env[MEM]])[0],
                                                   d.box('returns', [])[0]])[0], env)
            elif i.kind == 'syscall':
                name = 'syscall.to.' + after
                go_on = f'{self.at(k)}.write'
                w = Diagram(len(BUS))
                self.defs[go_on] = w.graph(w.box(after, w.box('linux.write', w.inputs, len(BUS))))
                other = d.box('ite', [d.box('eq', [env['rax'], d.value(1)])[0], quote(go_on), quote('linux.unknown')])[0]
                whole = self.go(d, d.box('ite', [d.box('eq', [env['rax'], d.value(60)])[0],
                                                 quote('linux.exit'), other])[0], env)
        here = Diagram(len(BUS))
        if whole is not None:
            self.boxes[name] = whole
            self.defs[self.at(k)] = here.graph(here.box(name, here.inputs))
            return
        g = d.graph([env[r] for r in BUS])
        base, n = name, 2
        while name in self.boxes and term(self.boxes[name]) != term(g):
            name, n = f'{base}.v{n}', n + 1
        if any(i.kind in ('op', 'forget') for i in steps):
            self.boxes[name] = g
            self.defs[self.at(k)] = here.graph(here.box(after, here.box(name, here.inputs, len(BUS))))
        else:
            self.defs[self.at(k)] = here.graph(here.box(after, here.inputs))

    def text(self) -> str:
        d = Diagram(0)
        table = d.value(0)
        for k in reversed(self.returns):
            entry = d.box('cons', [d.value(TEXT + 4 * k), d.box('quote.' + self.at(k), [])[0]])[0]
            table = d.box('cons', [entry, table])[0]
        returns = d.graph([table])
        s = Diagram(0)
        used = [a for k in self.used for i in self.src.ins[k] for a in i.args if isinstance(a, int)]
        start = s.graph(s.box(self.at(self.entry), s.box('linux.start', [s.value(data_of(self.src, used))], len(BUS))))
        every = {**self.boxes, 'returns': returns, **self.defs, self.name: start}
        labels = {str(g.edge_data(e).value) for g in every.values() for e in g.edges()}
        lines = ['import lib.x86.system.linux', '']
        lines += [f'gen {l} : 0 -> 1' for l in sorted(labels) if l.split('.')[0] in ('n', 'quote')]
        lines += [f'gen {n} : {len(g.inputs())} -> {len(g.outputs())}' for n, g in every.items()]
        for title, group in (('the instructions', self.boxes),
                             ('where a call comes back to: address -> line', {'returns': returns}),
                             ('the program, line by line', self.defs), ('starting it', {self.name: start})):
            lines += ['', f'# --- {title}', *(f'def {n} = {term(g)}' for n, g in group.items())]
        return '\n'.join(lines) + '\n'


class Execution(Optimizer):
    imports = ('lib.laws', 'lib.x86.system.linux')

    def __init__(self, prog: Loaded, lines: Lines, out: str) -> None:
        super().__init__(prog, lines.name, [], out)
        self.lines = lines
        self.order = LAWS
        self.places = {lines.at(k): k for k in lines.used}
        self.opened = {**lines.boxes, **{n: g for n, g in lines.defs.items() if n not in self.places},
                       'linux.start': None, 'linux.write': None, 'linux.exit': None, 'linux.unknown': None}
        self.meaning['returns'] = self.rt.call('returns', [])
        self.trace: list[tuple[int, list[Any]]] = []       # the line, and the state before it
        self.steps: list[Step] = []
        self.count_all = 0

    def run_program(self, limit: int) -> None:
        name = self.lines.name
        g = self.whole = box_graph(name, 0, 1)
        self.steps = [(self.defs[name].copy(), name + '_def')]
        g = self.steps[0][0]
        inner: list[Step] = [(self.apply(g, 'linux.start_def', None), 'linux.start_def')]
        self.finish(inner)
        self.steps += inner
        unset: set[str] = set()
        while (k := self.place(self.steps[-1][0])) is not None:
            if len(self.trace) >= limit:
                raise Unsupported(f'still running after {limit} lines; allow more with --limit')
            g = self.steps[-1][0]
            state = self.state(g)
            unset = self.careful(k, state, unset)
            self.trace.append((k, state))
            rule = self.one_line(g, k, len(self.trace))
            self.steps.append((self.rules[rule].rhs.copy(), rule))
        self.count_all += len(self.steps)
        self.result = self.steps[-1][0]
        got = self.value_of(self.result)
        if not isinstance(got, tuple):
            at = self.lines.src.code[self.trace[-1][0]][0] if self.trace else 0
            raise Unsupported(f'line {at}: the program goes on where there is no code')
        self.status, self.printed = got

    def one_line(self, g: Graph, k: int, n: int) -> str:
        line = self.lines.at(k)
        steps: list[Step] = [(self.apply(g, line + '_def', None), line + '_def')]
        self.finish(steps)
        name = f'step_{n}.{line}'
        self.rules[name] = Rule(g.copy(), steps[-1][0].copy(), name)
        self.support.append(f'rewrite {name} :\n  {term(g)}' + by_lines(steps, together=self.erase_together))
        self.count_all += len(steps)
        return name

    def finish(self, steps: list[Step]) -> None:
        self.settle(steps)
        for h, _ in steps:
            self.need_gens(h)

    def place(self, g: Graph) -> Optional[int]:
        e = self.last_box(g)
        return None if e is None else self.places.get(str(g.edge_data(e).value))

    def state(self, g: Graph) -> list[Any]:
        e = self.last_box(g)
        assert e is not None
        found = [self.const_value(self.label(g, v)) for v in g.source(e)]
        if not all(k for k, _ in found):
            raise Unsupported(f'{g.edge_data(e).value}: this line could not be worked out')
        return [v for _, v in found]

    def value_of(self, g: Graph) -> Any:
        known, v = self.const_value(self.label(g, g.outputs()[0]))
        if known:
            return v
        e = self.last_box(g)
        return tuple(self.const_value(self.label(g, v))[1] for v in g.source(e)) if e is not None else None

    def careful(self, k: int, state: list[Any], unset: set[str]) -> set[str]:
        """Stop where the program uses something without a value; the diagram has a 0 there."""
        unset = set(unset)
        where = f'line {self.lines.src.code[k][0]}'
        for i in self.lines.src.ins[k]:
            if i.kind == 'bad':
                raise AsmError(i.box)
            bad = unset & {a for a in i.args if isinstance(a, str)}
            if bad:
                raise AsmError(f'{where} uses {sorted(bad)[0]}, which has no value')
            unset = unset - set(i.outs) | set(i.unset if i.kind == 'op' else i.outs)
            if i.kind == 'syscall':
                call = state[BUS.index('rax')]
                if call not in SYSCALLS:
                    raise Unsupported(f'{where}: system call {call} is not supported, only 1 (write) and 60 (exit)')
                unset |= {'rcx', 'r11'}
        return unset

    # --- which rules to try
    def candidates(self, g: Graph, have: Any, tidy_only: bool) -> Iterator[Try]:
        yield from self.order
        yield from self.instances(g, tidy_only)
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            args = [self.const_value(self.label(g, v)) for v in g.source(e)]
            if (box.startswith(('x86_', 'x86.', 'linux.bytes')) or prim_name(box) in ('eq', 'assoc', 'mod')) and all(k for k, _ in args):
                yield self.worked_out(box, [v for _, v in args], len(g.target(e)))
            elif box == 'run' and self.const_value(self.label(g, g.source(e)[0]))[0]:
                yield self.run_quote(self.label(g, g.source(e)[0])[len('quote.'):])
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box in self.opened:
                yield box + '_def'
        # what was printed becomes one constant, once the next line waits for it
        last = self.last_box(g)
        for e in sorted(g.edges()) if self.place(g) is not None else ():
            args = [self.const_value(self.label(g, v)) for v in g.source(e)]
            if str(g.edge_data(e).value) == 'cons' and e != last and all(k for k, _ in args):
                yield '-' + self.const_label((args[0][1], args[1][1])) + '_def', (e,)

    def result_of(self, box: str, args: list[Any]) -> str:
        return self.worked_out(box, args, 1)

    def worked_out(self, box: str, args: list[Any], outs: int) -> str:
        """What a box gives for these constants."""
        labels = ['returns' if isinstance(a, tuple) and a is self.meaning['returns'] else self.const_label(a) for a in args]
        name = '_'.join([box, *labels])
        if name not in self.rules:
            left, right = Diagram(0), Diagram(0)
            wires = left.box(box, [left.box(l, [])[0] for l in labels], outs)
            values: list[Any] = []
            op = prim_name(box)
            v = self.rt.op(op, tuple(args)) if op else self.rt.call(box, args)
            for _ in range(outs - 1):
                values.append(v[0])
                v = v[1]
            self.add_rule(name, left.graph(wires),
                          right.graph([right.box(self.const_label(v), [])[0] for v in [*values, v]]))
        return name

    def run_quote(self, target: str) -> str:
        """Running a quoted line on all wires bundled together is the line itself."""
        n = len(self.defs[target].inputs()) if target in self.defs else 1
        if n == 1:
            return super().run_quote(target)
        d = Diagram(n)
        w = d.box('run', [d.box('quote.' + target, [])[0], d.pack(d.inputs)])
        return self.add_rule('run_quote_' + target, d.graph(w), box_graph(target, n, 1))

    # --- the proof file
    def file(self, header: str, source_module: str) -> str:
        name = self.lines.name
        self.need_gens(self.result)
        lines = [*('# ' + h for h in header.splitlines()), f'import {source_module}', 'import lib.laws', '']
        lines += [f'gen {n} : {a} -> {b}' for n, (a, b) in self.gens.items()]
        lines += ['', *self.support, '', '# --- the whole run: from here on, one step is one executed line',
                  f'theorem {self.out} : {name} = {term(self.result)}', 'proof', '  rewrite LHS',
                  *(f'    = {term(g)} by {r}' for g, r in self.steps), 'qed']
        return '\n'.join(lines) + '\n'

    def output(self) -> list[tuple[int, bytes]]:
        return written(self.printed)


def written(rest: Any) -> list[tuple[int, bytes]]:
    """What was written, first to last: (file, bytes)."""
    found = []
    while isinstance(rest, tuple):
        rest, (to, text) = rest
        data = []
        while isinstance(text, tuple):
            data.append(text[0])
            text = text[1]
        found.append((to, bytes(data)))
    return found[::-1]


def only_calls(status: int, output: list[tuple[int, bytes]]) -> str:
    """A program that only does the system calls that another one did."""
    code, data = ['\t.text', '\t.globl\t_start', '_start:'], ['\t.section\t.rodata']
    for i, (to, text) in enumerate(output):
        code += ['\tmovl\t$1, %eax', f'\tmovl\t${to}, %edi', f'\tleaq\t.LC{i}(%rip), %rsi',
                 f'\tmovl\t${len(text)}, %edx', '\tsyscall']
        data += [f'.LC{i}:', '\t.byte\t' + ', '.join(map(str, text))]
    code += ['\tmovl\t$60, %eax', f'\tmovl\t${status}, %edi', '\tsyscall']
    return '\n'.join([*code, *(data if output else []), '\t.section\t.note.GNU-stack,"",@progbits']) + '\n'


def execute(folder: str, stem: str, text: str, start: str, limit: int) -> Execution:
    """Draw the program, run it by rewriting, and have the kernel check the run."""
    if not stem.isidentifier():
        raise Problem(f'{stem}.s: the name of the file has to be a plain name')
    drawn, proved = [os.path.join(folder, stem + k) for k in ('.chyp', '_run.chyp')]
    for path in (drawn, proved):
        ours(path, MADE)

    def follow() -> Execution:
        lines = Lines(text, start, stem)
        with open(drawn, 'w') as f:
            f.write(f'{MADE}\n# The program {stem}.s: one definition for each line.\n{lines.text()}')
        o = Execution(load_with_rules(drawn, 'lib.laws'), lines, stem + '_run')
        o.run_program(limit)
        return o
    o: Execution = deeply(follow)
    with open(proved, 'w') as f:
        f.write(o.file(f'{MADE[2:]}\nWhat {stem}.s does, line by line.', stem))
    r = quick(lambda: check_file(proved))
    if not r.ok:
        raise Rejected(rejected(r, proved))
    return o
