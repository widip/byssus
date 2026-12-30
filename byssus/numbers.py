"""Small sums that the compiler does about numbers, in Python and in prelude/compiler/numbers.chyp."""
from __future__ import annotations

from .backed import backed, items

FILE = 'prelude/compiler/numbers.chyp'
LIST = (lambda v: v), items


@backed(FILE, 'numbers.signed')
def signed(v: int, bits: int) -> int:
    """The signed number with the same last bits."""
    half: int = 1 << bits - 1
    return (v + half) % (2 * half) - half


@backed(FILE, 'numbers.divide')
def int_div(a: int, k: int) -> int:
    """Rounded towards 0, for k > 0."""
    return a // k if a >= 0 else -(-a // k)


@backed(FILE, 'numbers.magic', LIST)
def magic(d: int, signs: bool) -> list[int]:
    """m and s so that multiplying by m and shifting by 64+s divides by d (see x86/arithmetic/division.chyp)."""
    for s in range(63):
        m = 2**(64 + s) // d + 1
        if m < 2**64 and 0 < m * d - 2**(64 + s) <= 2**(s + signs):
            return [m, s]
    return []


@backed(FILE, 'numbers.power')
def power_of_two(v: int) -> int:
    """k if v is 2^k, and -1 if it is no power of 2."""
    return v.bit_length() - 1 if v > 0 and v & v - 1 == 0 else -1
