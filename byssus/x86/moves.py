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


def set_number(n: int, register: str) -> str:
    return f'movq ${n}, %{register}' if -2**31 <= n < 2**31 else f'movabsq ${n}, %{register}'


def in_order(moves: list[Move]) -> Iterator[str]:
    for what, (to, given) in order(moves):
        if what == 'swap':
            yield f'xchgq %{to}, %{given}'
        else:
            yield set_number(given, to) if isinstance(given, int) else f'movq %{given}, %{to}'
