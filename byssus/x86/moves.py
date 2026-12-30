"""Setting several registers at once, as instructions. The order is worked out here and in prelude/compiler/moves.chyp."""
from __future__ import annotations

from typing import Any, Iterator

from ..backed import backed, items

Move = tuple[str, Any]            # the register to set, and a register or a number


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


PARTS = {'x86.movsbq': 8, 'x86.movswq': 16, 'x86.movslq': 32}      # the lower bits of a number, with their sign -> how many bits
SPANS = ('x86.andq', 'x86.orq', 'x86.xorq', 'x86.addq', 'x86.subq', *PARTS)


def span(box: str, *given: tuple[int, int] | None) -> tuple[int, int] | None:
    """The least and the greatest number that an instruction may give, from those of its operands, source first. None: any that fits."""
    if box in PARTS:
        return -(1 << PARTS[box] - 1), (1 << PARTS[box] - 1) - 1
    if box == 'x86.andq':                        # one number that is not below 0 is enough
        high = [r[1] for r in given if r and r[0] >= 0]
        return (0, min(high)) if high else None
    if len(given) != 2 or None in given:
        return None
    (a, b), (c, d) = given                       # type: ignore[misc]
    if box in ('x86.orq', 'x86.xorq'):
        return (0, (1 << max(b, d).bit_length()) - 1) if min(a, c) >= 0 else None
    exact = (a + c, b + d) if box == 'x86.addq' else (c - b, d - a) if box == 'x86.subq' else None
    return exact if exact and -2**63 <= exact[0] and exact[1] < 2**63 else None


def set_number(n: int, register: str) -> str:
    return f'movq ${n}, %{register}' if -2**31 <= n < 2**31 else f'movabsq ${n}, %{register}'


def in_order(moves: list[Move]) -> Iterator[str]:
    for what, (to, given) in order(moves):
        if what == 'swap':
            yield f'xchgq %{to}, %{given}'
        else:
            yield set_number(given, to) if isinstance(given, int) else f'movq %{given}, %{to}'
