"""The text of the lines that placing.py makes, for `compile` (write.py) and `optimize` (emit.py): the registers by number, operands, and moves.

What an instruction is called is up to those two, because one starts from the instructions that the rules picked for a piece of a Chyp program, and
the other from boxes with a rule for each of them.
"""
from __future__ import annotations

from typing import Any, Iterable

from ..backed import as_list, items
from . import placing
from .moves import WORD
from .registers import REG

REGISTERS = ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rbx', 'rbp', 'r12', 'r13', 'r14', 'r15']         # from 1 on
KEEPS = ['rbx', 'rbp', 'r12', 'r13', 'r14', 'r15']      # a C function gives these back as they were
FREE = REGISTERS[:-len(KEEPS)]                   # and may use these
WIDE = [f'xmm{k}' for k in range(16)]            # for the boxes of x86/vector/whole.chyp
NAMES = ['', *REGISTERS, '', *WIDE, '']          # as placing.py numbers them
REGISTER = {n: k for k, n in enumerate(NAMES) if n}
SLOT = WORD // 8                                 # the bytes of a place on the stack
NONE_WIDE, STACK = 33, 101                       # no wide register is left, and the first place on the stack
LOW = {bits: {w: n for n, (w, b) in REG.items() if b == bits and n not in ('ah', 'bh', 'ch', 'dh')} for bits in {b for _, b in REG.values()}}         # the lower part of a register

Operand = Any                                    # ('r', register), ('n', constant) or ('m', (register, distance))
Line = tuple[int, tuple[int, tuple[str, Any]]]


def name(r: int, bits: int = WORD) -> str:
    return '%' + (NAMES[r] if bits == WORD else LOW[bits][NAMES[r]])


def shown(o: Operand, bits: int = WORD, frame: int = 0, times: int = 1) -> str:
    """An operand. Places on the stack start `frame` bytes above rsp, or if that is 0, end there: a C function that calls no other may use those."""
    kind, x = o
    if kind == 'n':
        return f'${x}'
    if kind == 'r':
        return name(x, bits) if x < STACK else f'{SLOT * (x - STACK) if frame else SLOT * (STACK - 1 - x)}(%rsp)'
    base, by = x
    if by == 0 or by[0] == 'n':
        return f'{by and by[1] or ""}({name(base)})'
    return f'({name(base)},{name(by[1])}{f",{times}" if times > 1 else ""})'


def move(to: int, x: Operand, frame: int = 0) -> str:
    long = x[0] == 'n' and not -2**31 <= x[1] < 2**31
    return f'{"movabsq" if long else "movq"} {shown(x, frame=frame)}, {shown(("r", to), frame=frame)}'


def text(l: Line, frame: int = 0) -> str:
    """A line that is no instruction of the program, but takes a number to where it is needed."""
    _, (r, (word, x)) = l
    if word == 'mov':
        return move(r, x, frame)
    if word == 'swap':
        return f'xchgq {name(r)}, {name(x)}'
    if word in ('push', 'pop'):
        return f'{word}q {name(x if word == "push" else r)}'
    raise ValueError(f'no text for {word}')


def moved(moves: Iterable[tuple[int, Operand]]) -> list[str]:
    """The instructions that set several registers at once."""
    moves = list(moves)
    return [text(l) for l in items(placing.moves(as_list(to for to, _ in moves), as_list(x for _, x in moves), (0, 0))[0])[::-1]]
