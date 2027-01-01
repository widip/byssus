"""Which memory a function uses: its own stack, its caller's stack, or what is at other addresses.

A diagram whose only output is rax says nothing about memory, so this has to be known before a function is
drawn: one that stores anywhere but in its own stack frame gets memory in and gives it back. Every register is
followed from where the function starts, as a distance to what some register held there. The addresses are only
sorted here; what the loads and stores do is still up to the diagram.

What it takes for granted, as a C compiler does: an address that is worked out from the stack pointer and an
unknown number, as for an array, stays inside the function's own frame.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Optional

from .decode import Ins
from .convention import ARGUMENTS
from .registers import MEM, WIDE
from .syntax import DATA, TEXT, AsmError

if TYPE_CHECKING:
    from .draw import Program

STACK = 'rsp'
TABLES = 'data'      # what the assembly file keeps next to the code
MANY = 64            # different distances to one register, before they all count as unknown
Value = tuple[str, Optional[int]]          # what a register held at the start, and how far from it if that is known
ANY: Value = ('', None)
Use = tuple[str, str, Optional[int], int]  # load or store, relative to which register, how far, how many bytes


@dataclass
class State:
    regs: dict[str, Value]
    slots: dict[int, Value] = field(default_factory=dict)      # what was put in the frame, by its distance to rsp at the start

    def copy(self) -> State:
        return State(dict(self.regs), dict(self.slots))

    def join(self, other: State) -> bool:
        """Keep what holds for both, and say whether anything changed."""
        before = dict(self.regs), dict(self.slots)
        self.regs = {r: either(v, other.regs.get(r, ANY)) for r, v in self.regs.items()}
        self.slots = {k: either(v, other.slots[k]) for k, v in self.slots.items() if k in other.slots}
        return before != (self.regs, self.slots)


def either(a: Value, b: Value) -> Value:
    return a if a == b else (a[0], None) if a[0] == b[0] else ANY


def plus(a: Value, n: Optional[int]) -> Value:
    return (a[0], a[1] + n) if a[0] and a[1] is not None and n is not None else (a[0], None)


class Frames:
    """What each function of a program loads and stores, and what it leaves in the registers."""

    def __init__(self, prog: Program) -> None:
        self.p = prog
        self.uses: dict[int, set[Use]] = {f: set() for f in prog.owner}
        self.ends: dict[int, Optional[State]] = {f: None for f in prog.owner}
        while any([self.function(f) for f in prog.owner]):
            pass

    def function(self, f: int) -> bool:
        """Follow one function, with what is known about the others. Whether anything new was found."""
        before = set(self.uses[f]), self.ends[f] and self.ends[f].copy()
        start = {f: State({r: (r, 0) for r in WIDE})}
        todo = [f]
        while todo:
            b = todo.pop()
            s: Optional[State] = start[b].copy()
            for i in self.p.blocks[b]:
                s = self.step(f, i, s)
                if s is None:
                    break                    # a call that has not come back yet
            if s is None:
                continue
            if self.p.blocks[b][-1].kind == 'ret':
                if self.ends[f] is None:
                    self.ends[f] = s.copy()
                else:
                    self.ends[f].join(s)
            for n in self.p.next[b]:
                if n not in start:
                    start[n] = s.copy()
                    todo.append(n)
                elif start[n].join(s):
                    todo.append(n)
        after = self.ends[f]
        return before[0] != self.uses[f] or (before[1] is None) != (after is None) or (
            before[1] is not None and after is not None and (before[1].regs, before[1].slots) != (after.regs, after.slots))

    def use(self, f: int, kind: str, at: Value, size: int) -> None:
        base, off = at
        same = [u for u in self.uses[f] if u[:2] == (kind, base)]
        self.uses[f].add((kind, base, None if len(same) > MANY else off, size))

    def step(self, f: int, i: Ins, s: State) -> Optional[State]:
        def value(a: str | int) -> Value:
            return s.regs.get(a, ANY) if isinstance(a, str) else (TABLES, None) if DATA <= a < TEXT else ANY
        if i.kind == 'call':
            return self.call(f, i, s)
        if i.kind != 'op':
            for o in i.outs:
                s.regs[o] = ANY
            return s
        box, args = i.box, i.args
        first = value(args[0]) if args else ANY
        number = args[1] if len(args) > 1 and isinstance(args[1], int) else None
        out: Value = ANY
        if box == 'x86.push':
            s.regs[STACK] = to = plus(first, -8)
            self.store(f, s, to, 8, value(args[1]))
            return s
        if box == 'x86.pop':
            s.regs[STACK] = plus(first, 8)
            s.regs[i.outs[1]] = self.load(f, s, first, 8)
            return s
        if box == 'x86.ret':
            s.regs[STACK] = plus(first, 8)
            return s
        if box.startswith('x86_store'):
            self.store(f, s, value(args[1]), int(box[len('x86_store'):]) // 8, first)
            return s
        if box == 'x86.store.x':
            self.store(f, s, value(args[2]), 16, ANY)
            return s
        if box == 'x86.load.x':
            self.load(f, s, first, 16)
        elif box.startswith('x86_load'):
            out = self.load(f, s, first, int(box[len('x86_load'):]) // 8)
        elif MEM in i.outs or MEM in args:
            raise AsmError(f'line {i.line}: {box} uses memory in a way that is not supported here')
        elif box in ('x86.movq', 'x86.leaq'):
            out = first
        elif box in ('x86.near', 'x86.scaled', 'x86.far') and isinstance(args[-1], int) and DATA <= args[-1] < TEXT:
            out = (TABLES, None)
        elif box == 'x86.near':
            out = plus(first, number)
        elif box in ('x86.addq', 'x86.addq.c', 'x86.subq', 'x86.subq.c') and isinstance(args[0], int) and (value(args[1])[0] or value(args[0]) == ANY):
            out = plus(value(args[1]), args[0] if box.startswith('x86.addq') else -args[0])       # the second one is changed
        elif box in ('x86.far', 'x86.addq', 'x86.addq.c', 'x86.subq', 'x86.subq.c', 'x86.andq'):
            # an address and an unknown number. Without knowing which is the address, only the stack pointer is sure to be one
            sides = [value(args[1])] if box.startswith('x86.subq') else [first, value(args[1])]
            stack = [v for v in sides if v[0] == STACK]
            bases = {v[0] for v in sides} - {''}
            out = (STACK, None) if stack else (first[0], None) if box == 'x86.far' else (bases.pop(), None) if len(bases) == 1 else ANY
        for k, o in enumerate(i.outs):
            s.regs[o] = out if k == 0 else ANY
        return s

    def store(self, f: int, s: State, at: Value, size: int, v: Value) -> None:
        self.use(f, 'store', at, size)
        base, off = at
        if base == STACK and off is None:
            s.slots.clear()
        elif base == STACK and off is not None:
            for k in [k for k in s.slots if k < off + size and off < k + 8]:
                del s.slots[k]
            if size == 8:
                s.slots[off] = v

    def load(self, f: int, s: State, at: Value, size: int) -> Value:
        self.use(f, 'load', at, size)
        base, off = at
        return s.slots.get(off, ANY) if base == STACK and off is not None and size == 8 else ANY

    def call(self, f: int, i: Ins, s: State) -> Optional[State]:
        """What the other function does, said in terms of this one's registers."""
        old, end = s.copy(), self.ends[i.target]
        for kind, base, off, size in sorted(self.uses[i.target], key=repr):
            at = plus(old.regs.get(base, ANY), off)
            if kind == 'store' and base == STACK and off is None and at[0] == STACK:
                self.use(f, kind, at, size)              # in the stack of that function, below what this one has put there
                _, top = old.regs[STACK]
                s.slots = {k: v for k, v in s.slots.items() if top is not None and k >= top}
            elif kind == 'store':
                self.store(f, s, at, size, ANY)
            else:
                self.use(f, kind, at, size)
        if end is None:
            return None
        s.regs = {r: plus(old.regs.get(v[0], ANY), v[1]) for r, v in end.regs.items() if r in WIDE}
        return s

    # --- what it means for the function that the program starts with
    def outside(self, kind: str) -> list[Use]:
        """The loads or stores that do not go to its own stack, nor load from the tables next to the code."""
        return [u for u in self.uses[self.p.entry] if u[0] == kind and u[1] != STACK and u[:2] != ('load', TABLES)]

    def above(self) -> list[Use]:
        """The ones that go to the stack of the caller, or to the return address."""
        return sorted((u for u in self.uses[self.p.entry] if u[1] == STACK and u[2] is not None and u[2] + u[3] > 0), key=repr)

    def pointers(self) -> list[int]:
        """The arguments, from 1, that addresses are worked out from."""
        bases = {u[1] for u in self.uses[self.p.entry]}
        return [k for k, r in enumerate(ARGUMENTS, 1) if r in bases]
