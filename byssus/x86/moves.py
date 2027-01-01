"""Setting several registers at once: the order, which is worked out here and in prelude/compiler/moves.chyp. lines.py writes the instructions."""
from __future__ import annotations

from typing import Any, Callable

from ..backed import as_list, backed, items
from ..numbers import magic
from . import holding

Move = tuple[str, Any]            # the register to set, and what goes there


@backed('../prelude/compiler/moves.chyp', 'moves.order', (lambda moves: moves, items))
def order(moves: list[Move]) -> list[tuple[str, Move]]:
    """Steps ('set', move) or ('swap', move), so that every register is read before it changes."""
    steps = []
    moves = [(to, given) for to, given in moves if to != given]
    while moves:
        free = next((m for m in moves if all(given != m[0] for _, given in moves)), None)
        if free:
            steps.append(('set', free))
            moves.remove(free)
            continue
        # every register that is set is also read, so they go round in circles: swap the first two
        to, given = moves.pop(0)
        steps.append(('swap', (to, given)))
        moves = [(a, given if b == to else b) for a, b in moves]
        moves = [(a, b) for a, b in moves if a != b]
    return steps


WORD = 64                                        # the bits of a register: x86.word in lib/x86/word.chyp. holding.py gets it as an input
PARTS = {'x86.movsbq': 8, 'x86.movswq': 16, 'x86.movslq': 32}      # the lower bits of a number, with their sign -> how many bits
SPANS = {'x86.andq': 1, 'x86.orq': 2, 'x86.xorq': 3, 'x86.addq': 4, 'x86.subq': 5, **PARTS}      # as holding.span takes them


def span(box: str, *given: tuple[int, int] | None) -> tuple[int, int] | None:
    """The least and the greatest number that an instruction may give, from those of its operands, source first. None: any that fits."""
    return holding.span(SPANS[box], as_list(r or 0 for r in given), WORD) or None


REST = 'mod.rest'                                # in native.chyp: the rest of a division, for holding.span a 6
HIGH = 'x86.mulq.1'                              # a product, for its upper half
NEVER = {'x86.addq': 4, 'x86.subq': 5, 'x86.imulq': 7}                     # those that `never` is about


def rest(*given: tuple[int, int] | None) -> tuple[int, int] | None:
    """What `mod.rest` may give, from the ranges of the two numbers that it gets: from 0 on, and less than the second if that is above 0."""
    return holding.span(6, as_list(r or 0 for r in given), WORD) or None


def gives_rest(first: Any) -> bool:
    """Whether this is `mod.rest` of two numbers. `first` is the first piece of a function: its program, and the form of its input."""
    return bool(first == (('quote', REST), ('pair', 'number', 'number')))


def left_over(look: Callable[[Any], Any], v: Any) -> int:
    """d if this number is what is left of x after dividing it by a known d, x - d * (x / d), as the rules of x86/arithmetic/floor.chyp
    write it: then it is from 0 on, and less than d. Otherwise 0. `look` gives a number, or the instruction and what it works on."""
    def pair(v: Any, box: str) -> tuple[Any, Any]:
        found = look(v)
        return tuple(found[1][:2]) if isinstance(found, tuple) and found[0] == box else (None, None)

    def split(v: Any, box: str) -> tuple[Any, Any]:
        """The constant of an instruction, whichever comes first, and the other one."""
        for a, b in (pair(v, box), pair(v, box)[::-1]):
            if a is not None and isinstance(n := look(a), int):
                return n % 2**WORD, b
        return None, None
    product, x = pair(v, 'x86.subq')
    if product is None:
        return 0
    d, quotient = split(product, 'x86.imulq')
    if d is None or not 1 < d < 2**(WORD - 1):
        return 0
    for sign, high in (pair(quotient, 'x86.xorq'), pair(quotient, 'x86.xorq')[::-1]):
        if sign is None or split(sign, 'x86.sarq') != (WORD - 1, x):
            continue
        s, before = split(high, 'x86.shrq')
        m, turned = split(high if s is None else before, HIGH)
        if m is not None and [m, s or 0] == magic(d, True) and pair(turned, 'x86.xorq') in ((sign, x), (x, sign)):
            return d
    return 0


def never(box: str, source: tuple[int, int] | None, to: tuple[int, int] | None) -> bool:
    """Whether a sum, a difference or a product of numbers in these ranges never fits in a register."""
    return bool(holding.never(NEVER[box], source or 0, to or 0, WORD))
