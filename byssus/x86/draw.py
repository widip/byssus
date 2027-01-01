"""Load x86-64 assembly as a chyp diagram.

Reads what `gcc -S` writes (AT&T syntax, whole numbers only, vectors of them included). Registers become
wires, instructions become the boxes of lib/x86, and each piece
of straight code becomes a definition that takes the registers it needs. What an
instruction computes, reads and leaves without a value is all in that file; here
its operands are only connected to it.

What the diagram assumes: a function returns to its caller (`ret` does not check
the return address it finds), code is not data, and arguments come in registers.
The stack starts just below address 0 and grows down.
"""
from __future__ import annotations

import re
from typing import Any, Iterable, Optional

from ..diagram import Diagram, term
from ..kernel.graph import Graph
from .decode import Ins, Source
from ..numbers import signed
from .convention import ARGUMENTS
from .registers import LANES, MEM, ORDER, PARTS
from .syntax import DATA, TEXT, AsmError

ENDS = ('jump', 'branch', 'ret')


# ------------------------------------------------------------ registers in and out of each block

class Program:
    """The blocks reachable from one function, and the registers they need."""

    def __init__(self, src: Source, function: str, memory: bool, short: int = 0) -> None:
        self.src = src
        ins = src.ins
        if function not in src.labels or not 0 <= (src.labels[function] - TEXT) // 4 < len(ins):
            have = ', '.join(src.functions or [l for l in src.labels if src.labels[l] >= TEXT and l[0] != '.'])
            raise AsmError(f'there is no function {function}; this file has {have or "none"}')
        self.entry = (src.labels[function] - TEXT) // 4
        self.owner: dict[int, set[int]] = {}       # function -> its blocks
        self.blocks: dict[int, list[Ins]] = {}
        self.next: dict[int, list[int]] = {}
        self.code: dict[int, list[int]] = {}       # block -> its instructions, by number
        last = [steps[-1] if steps else Ins(0, 'op') for steps in ins]
        leaders = {i.target for steps in ins for i in steps if i.target >= 0}
        leaders |= {k + 1 for k, i in enumerate(last) if i.kind == 'branch'}
        leaders.add(self.entry)
        if short:
            # cut long pieces of straight code, so that each one is opened when what came before is simple
            run = 0
            for k in range(len(ins)):
                run = 0 if k in leaders or k - 1 >= 0 and last[k - 1].kind in ENDS else run + 1
                if run == short:
                    leaders.add(k)
                    run = 0
        todo = [self.entry]
        while todo:
            f = todo.pop()
            if f in self.owner:
                continue
            self.owner[f] = set()
            inside = [f]
            while inside:
                b = inside.pop()
                if b in self.owner[f]:
                    continue
                self.owner[f].add(b)
                self.cut(b, leaders)
                inside += self.next[b]
                todo += [i.target for i in self.blocks[b] if i.kind == 'call']
        for f in self.owner:
            for g in self.owner:
                if f < g and self.owner[f] & self.owner[g]:
                    raise AsmError(f'line {self.src.code[g][0]}: code shared by two functions is not supported')
        self.home = {b: f for f, bs in self.owner.items() for b in bs}
        self.flow(memory)
        self.loops()

    def cut(self, b: int, leaders: set[int]) -> None:
        body: list[Ins] = []
        k = b
        self.code[b] = []
        while True:
            if k >= len(self.src.ins):
                raise AsmError(f'line {self.src.code[-1][0]}: the code runs past its end')
            steps = self.src.ins[k]
            self.code[b].append(k)
            k += 1
            if steps and steps[0].kind == 'bad':
                raise AsmError(steps[0].box)
            if steps and steps[0].kind == 'syscall':
                raise AsmError(f'line {steps[0].line}: system calls only work in whole programs, with `byssus execute`')
            body += steps
            i = steps[-1] if steps else Ins(0, 'op')
            if i.kind == 'branch':
                self.next[b] = [i.target, k]
            elif i.kind == 'jump':
                self.next[b] = [i.target]
            elif i.kind == 'ret':
                self.next[b] = []
            elif k in leaders:
                self.next[b] = [k]
                body.append(Ins(self.src.code[k - 1][0], 'jump', target=k))
            else:
                continue
            self.blocks[b] = body
            return

    def flow(self, memory: bool) -> None:
        self.writes: dict[int, set[str]] = {f: set() for f in self.owner}
        self.live: dict[int, set[str]] = {b: set() for b in self.blocks}
        self.results: dict[int, set[str]] = {f: set() for f in self.owner}
        self.results[self.entry] = {'rax', MEM} if memory else {'rax'}
        changed = True
        while changed:
            changed = False
            for b, body in self.blocks.items():
                f = self.home[b]
                w = self.writes[f] | self.written(body)
                now = set(self.results[f]) if body[-1].kind == 'ret' else set()
                for n in self.next[b]:
                    now |= self.live[n]
                for i in reversed(body):
                    if i.kind == 'call':
                        got = now & self.writes[i.target]
                        if not got <= self.results[i.target]:
                            self.results[i.target] |= got
                            changed = True
                        now = now - self.writes[i.target] | self.live[i.target]
                        continue
                    if i.outs and not now & set(i.outs):
                        continue           # nobody reads the results
                    kept = now & set(i.keeps)
                    now -= set(i.writes())
                    now |= {a for a in i.args if isinstance(a, str)} | {*i.needs} | kept
                if w != self.writes[f] or now != self.live[b]:
                    self.writes[f], self.live[b] = w, now
                    changed = True

    def written(self, body: Iterable[Ins]) -> set[str]:
        out: set[str] = set()
        for i in body:
            if i.kind == 'call':
                out |= self.writes[i.target]
            out |= {o for o in i.writes() if not o.startswith('temp')}
        return out

    def loops(self) -> None:
        """For each block on a cycle, the registers that change on the way round."""
        edges = {b: set(self.next[b]) | {i.target for i in self.blocks[b] if i.kind == 'call'} for b in self.blocks}
        reach: dict[int, set[int]] = {}
        for b in edges:
            seen: set[int] = set()
            todo = list(edges[b])
            while todo:
                c = todo.pop()
                if c not in seen:
                    seen.add(c)
                    todo += edges[c]
            reach[b] = seen
        self.varies: dict[int, set[str]] = {}
        for b in edges:
            if b in reach[b]:
                ring = [c for c in reach[b] if b in reach[c]]
                self.varies[b] = set().union(*(self.written(self.blocks[c]) for c in ring))

    least = 0

    def inputs(self) -> int:
        """How many arguments the function has: the ones that it reads, and `least` if that is more."""
        return max([self.least, *(ARGUMENTS.index(r) + 1 for r in self.live[self.entry] if r in ARGUMENTS)])


# ------------------------------------------------------------ drawing it

class Drawer:
    def __init__(self, prog: Program, name: str, tag: str = '') -> None:
        self.p = prog
        self.name = name
        self.tag = tag
        self.defs: list[tuple[str, int, Graph]] = []
        self.drawn: dict[str, str] = {}      # the instructions' boxes, and what they mean
        self.boxes: set[str] = set()
        used = {r for body in prog.blocks.values() for i in body for r in (*i.outs, *i.args) if r in LANES}
        self.lanes = [r for r in LANES if r in used]
        self.regs = [*ORDER, *self.lanes]       # the wires between two boxes
        labels: dict[int, str] = {}
        for l, at in prog.src.labels.items():
            if at >= TEXT:
                labels.setdefault((at - TEXT) // 4, re.sub(r'\W', '', l))
        used = {name}
        self.names = {}
        for b in sorted(prog.blocks):
            base = f'{name}_{labels[b]}' if b in labels else f'{name}_line{prog.src.code[b][0]}'
            n, k = base, 2
            while n in used:
                n, k = f'{base}_{k}', k + 1
            used.add(n)
            self.names[b] = n

    def run(self, memory: bool, reads: bool = False, void: bool = False, kept: bool = False) -> str:
        for b in sorted(self.p.blocks, reverse=True):
            self.check(b)
            self.block(b)
        self.main(memory or reads, reads, void, kept)
        labels = {str(g.edge_data(e).value) for _, _, g in self.defs for e in g.edges()}
        lines = ['import lib.x86.control.sysv', *['import lib.x86.vector.instructions'] * bool(self.lanes), '']
        lines += [f'gen {l} : 0 -> 1' for l in sorted(labels) if l.split('.')[0] in ('n', 'quote')]
        lines += [f'gen {n} : {len(g.inputs())} -> {len(g.outputs())}' for n, _, g in self.defs]
        parts = [('the instructions', self.boxes), ('the code', set(self.names.values())),
                 ('the function', {self.name}), ('which registers each side of a test needs', None)]
        named = set().union(*(n for _, n in parts if n))
        for title, group in parts:
            some = [(n, g) for n, _, g in self.defs if (n in group if group is not None else n not in named)]
            if some:
                lines += ['', f'# --- {title}', *(f'def {n} = {term(g)}' for n, g in some)]
        return '\n'.join(lines) + '\n'

    def order(self, regs: set[str]) -> list[str]:
        return sorted(regs - {*PARTS}, key=lambda r: self.regs.index(r))

    def pack(self, d: Diagram, env: dict[str, int], b: int) -> int:
        """The input of block b: the registers it needs, on one wire."""
        varies = self.p.varies.get(b, set())
        return d.pack([d.box('dyn', [env[r]])[0] if r in varies else env[r] for r in self.order(self.p.live[b])])

    def check(self, b: int) -> None:
        """Refuse code that reads something without a value. On the wires it is a 0."""
        have = set(self.p.live[b])
        why: dict[str, str] = {}                 # something without a value -> what was read to work it out and had none

        def need(regs: Iterable[str]) -> None:
            for r in regs:
                if r not in have:
                    r = why.get(r, r)
                    what = ('flags that no comparison has set' if r.startswith(('flags', 'temp'))
                            else f'{r}, which has no value')
                    if r == PARTS[1]:
                        what = 'the carry flag, which no instruction gives a value there'
                    raise AsmError(f'line {self.p.src.code[b][0]}: the code from here on uses {what}')
        body = self.p.blocks[b]
        for i in body[:-1]:
            if i.kind == 'call':
                need(self.p.live[i.target])
                have = have - self.p.writes[i.target] | self.p.results[i.target]
            elif i.kind == 'op' and have.issuperset(i.reads()):
                have = (have | set(i.writes())) - i.lost({*PARTS} - have)
            else:
                missing = next((r for r in i.reads() if r not in have), '')
                have -= set(i.writes())
                why.update({r: why.get(missing, missing) for r in i.writes()})
        if body[-1].kind == 'ret':
            need(self.p.results[self.p.home[b]])
        need(body[-1].reads())
        for n in self.p.next[b]:
            need(self.p.live[n])

    # --- every instruction is a box from all registers to all registers
    def add(self, name: str, b: int, g: Graph) -> str:
        """Define a box, once for each meaning."""
        name = self.tag + name
        same, k = name, 2
        while same in self.drawn and self.drawn[same] != term(g):
            same, k = f'{name}.v{k}', k + 1
        if same not in self.drawn:
            self.drawn[same] = term(g)
            self.boxes.add(same)
            self.defs.append((same, b, g))
        return same

    def spell(self, k: int) -> str:
        """movq -24(%rbp), %rax is the box movq.m24_rbp.rax"""
        _, name, args = self.p.src.code[k]
        words = [re.sub(r'\W+', '_', a.replace('%', '').replace('$', '').replace('-', 'm')).strip('_') for a in args]
        return '.'.join([name, *words])

    def block(self, b: int) -> None:
        d = Diagram(1)
        wires = d.box(self.arrive(b), d.inputs, len(self.regs))
        ks = self.p.code[b]
        for k in ks:
            steps = self.p.src.ins[k]
            if steps:
                wires = d.box(self.instruction(b, k, steps), wires, 1 if steps[-1].kind in ENDS else len(self.regs))
        if len(wires) > 1:                 # the code just goes on into the next block
            t = self.p.next[b][0]
            e = Diagram(len(self.regs))
            g = e.graph(e.box(self.names[t], [self.pack(e, dict(zip(self.regs, e.inputs)), t)]))
            wires = d.box(self.add('go.' + self.short(t), b, g), wires)
        self.defs.append((self.names[b], b, d.graph(wires)))

    def short(self, b: int) -> str:
        return self.names[b][len(self.name) + 1:]

    def arrive(self, b: int) -> str:
        """The registers that block b needs, back on their own wires; the others are 0."""
        d = Diagram(1)
        need = self.order(self.p.live[b])
        env = dict(zip(need, d.unpack(d.inputs[0], len(need))))
        return self.add('at.' + self.short(b), b, d.graph([env[r] if r in env else d.value(0) for r in self.regs]))

    def instruction(self, b: int, k: int, steps: list[Ins]) -> str:
        d = Diagram(len(self.regs))
        env = dict(zip(self.regs, d.inputs))
        name = self.spell(k)
        for i in steps:
            args = [d.value(a) if isinstance(a, int) else env.get(a, -1) for a in i.args]
            if i.kind == 'forget' or -1 in args:
                env.update({o: d.value(0) for o in i.outs})
            elif i.kind == 'call':
                got = self.order(self.p.results[i.target])
                res = d.box(self.names[i.target], [self.pack(d, env, i.target)])[0]
                env.update({r: d.value(0) for r in self.p.writes[i.target]})
                env.update(zip(got, d.unpack(res, len(got))))
            elif i.kind == 'ret':
                return self.add(name, b, d.graph([d.pack([env[r] for r in self.order(self.p.results[self.p.home[b]])])]))
            elif i.kind == 'jump':
                t = i.target
                return self.add('jmp.' + self.short(t), b, d.graph(d.box(self.names[t], [self.pack(d, env, t)])))
            elif i.kind == 'branch':
                there, on = self.p.next[b]
                yes, no = there, on
                need = self.order(self.p.live[yes] | self.p.live[no])
                quotes = [d.box('quote.' + self.side(b, t, need, way), [])[0] for t, way in ((yes, 'then'), (no, 'else'))]
                res = d.box('run', [d.box('ite', [args[0], *quotes])[0], d.pack([env[r] for r in need])])[0]
                return self.add(f'{self.p.src.code[k][1]}.{self.short(there)}.or.{self.short(on)}', b, d.graph([res]))
            else:
                env.update(zip(i.outs, d.box(i.box, args, len(i.outs))))
        return self.add(name, b, d.graph([env[r] for r in self.regs]))

    def side(self, b: int, t: int, need: list[str], way: str) -> str:
        """The program for one side of a branch, which is given the registers both sides need."""
        varies = self.p.varies.get(t, set())
        if self.order(self.p.live[t]) == need and not varies & set(need):
            return self.names[t]
        name = f'{self.names[b]}_{way}'
        d = Diagram(1)
        env = dict(zip(need, d.unpack(d.inputs[0], len(need))))
        self.defs.append((name, b, d.graph([d.box(self.names[t], [self.pack(d, env, t)])[0]])))
        return name

    def used(self) -> list[int]:
        """The numbers in the code, which may be addresses."""
        return [a for body in self.p.blocks.values() for i in body for a in i.args if isinstance(a, int)]

    def main(self, memory: bool, reads: bool, void: bool, kept: bool) -> None:
        """The function, called as a C compiler would: see x86/control/sysv.chyp."""
        k = self.p.inputs()
        d = Diagram(memory + max(k, not memory))     # with no arguments, one that is ignored
        mem = d.inputs[0] if memory else d.value(data_of(self.p.src, self.used()))
        wires = d.box(f'sysv_args{k}', [mem, *d.inputs[memory:][:k]], len(ORDER))
        wires = [*wires, *(d.value(0) for _ in self.lanes)]
        c = Diagram(len(self.regs))
        env = dict(zip(self.regs, c.inputs))
        e = self.p.entry
        got = self.order(self.p.results[e])
        res = c.box(self.names[e], [self.pack(c, env, e)])[0]
        env.update(zip(got, c.unpack(res, len(got))))
        back = memory and not reads
        wires = d.box(self.add('enter.' + self.short(e), e, c.graph([env[r] for r in self.regs])), wires, len(self.regs))[:len(ORDER)]
        ends = d.box('sysv_result' + ('_kept' if kept else '_mem') * back, wires, 1 + back)
        self.defs.append((self.name, e, d.graph([d.pack(ends[1:] if void else ends)])))


def reached(src: Source, used: Iterable[int]) -> set[tuple[int, int]]:
    """The labelled pieces of data that the numbers in the code, or data they reach, point into."""
    starts = sorted({a for a in src.labels.values() if a < TEXT} | {DATA}) + [TEXT]
    todo = list(used)
    found: set[tuple[int, int]] = set()
    while todo:
        a = todo.pop()
        piece = next(((x, y) for x, y in zip(starts, starts[1:]) if x <= a < y), None)
        if piece and piece not in found:
            found.add(piece)
            todo += [src.number(s, line, at) for at, _, s, line in src.words if piece[0] <= at < piece[1]]
    return found


def data_of(src: Source, used: Iterable[int]) -> Any:
    """The file's data that the code uses, as entries of the sizes it was written in."""
    entries: dict[int, int] = {}
    wanted = reached(src, used)
    for at, size, _, _ in src.words:
        entries[at] = size
    for at in src.bytes:
        if not any(at - k in entries and k < entries[at - k] for k in range(8)):
            entries[at] = 1
    mem: Any = 0
    for at in sorted((at for at in entries if any(a <= at < b for a, b in wanted)), reverse=True):
        v = sum(src.bytes[at + k] << 8 * k for k in range(entries[at]))
        if v:                    # what is not listed reads as 0
            mem = (((at, entries[at]), signed(v, 8 * entries[at])), mem)
    return mem


def entries_of(src: Source, used: Iterable[int]) -> list[tuple[int, int, int]]:
    """The file's data that the code uses, zeros too: address, how many bytes, value."""
    wanted = reached(src, used)
    size = {at: n for at, n, _, _ in src.words}
    covered = {at + k for at, n in size.items() for k in range(n)}
    size.update({at: 1 for at in src.bytes if at not in covered})
    return [(at, size[at], signed(sum(src.bytes[at + k] << 8 * k for k in range(size[at])), 8 * size[at]))
            for at in sorted(size) if any(a <= at < b for a, b in wanted)]


def assemble(text: str, function: str, name: str, memory: bool = False, reads: bool = False,
             tag: str = '', data: Optional[list[tuple[int, int, int]]] = None,
             short: int = 0, void: bool = False, kept: bool = False, least: int = 0) -> tuple[str, int]:
    """The chyp file for one function, and how many arguments it takes.
    With `memory`, memory is the first input and is returned too, or alone if the
    function is `void`; with `reads`, it is the first input and only the answer is returned. The names of the instructions'
    boxes start with `tag`, so that two functions can be in one proof. With `reads`,
    the tables that the function uses are added to `data`: the caller has to put them
    in the memory that it gives. With `short`, straight code is cut into
    definitions of at most that many instructions. With `kept`, what the function leaves on its
    own stack is not in the memory that it returns. The function takes `least` arguments, or more if it reads more."""
    prog = Program(Source(text), function, memory, short)
    prog.least = least
    drawer = Drawer(prog, name, tag)
    if reads and reached(prog.src, drawer.used()):
        if data is None:
            raise AsmError('a function that reads through a pointer and has tables of its own only works with '
                           '`byssus equal`')
        data += entries_of(prog.src, drawer.used())
    return drawer.run(memory, reads, void, kept), prog.inputs()
