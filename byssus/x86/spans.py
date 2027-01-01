"""The numbers that a value can be, in Python and in prelude/compiler/spans.chyp. Used by ranges.py."""
from __future__ import annotations

from typing import Any, Optional, Union

from ..backed import backed
from ..numbers import int_div

TOP = 2**63
FULL = (-TOP, TOP - 1)
OPEN = '?'                       # a value that nothing is known about

Span = tuple[int, int]
Value = Union[int, str, tuple[Any, ...]]       # a number, OPEN, or a box and the values it is made of

SIGNED = {b: (-2**(b - 1), 2**(b - 1) - 1) for b in (8, 16, 32)}
ALWAYS: dict[str, Span] = {
    **{f'x86_zero{b}': (0, 2**b - 1) for b in SIGNED}, **{f'x86_low{b}': s for b, s in SIGNED.items()},
    **{f'x86_load{b}': s for b, s in SIGNED.items()}, **{f'x86_{n}32': SIGNED[32] for n in ('add', 'sub', 'mul')},
    **{f'x86_{n}': (0, 1) for n in ('equal', 'less', 'below', 'equal32', 'less32', 'below32', 'not')}}
BOTH = ('x86_add64', 'x86_sub64', 'x86_mul64', 'x86_uhigh64', 'x86_min64', 'x86_max64')          # what they give depends on both inputs
AFTER = ('x86_when_less', 'x86_when_not_less', 'x86_when_below')             # a value after a test with a number
BY = (*AFTER, 'x86_shr64', 'x86_sar64', 'x86_shl64', 'x86_div', 'x86_rem', 'x86_udiv64', 'x86_urem64', 'x86_and')    # the second is a number
WHOLE = ('x86_low64', 'x86_load64', 'x86_add64', 'x86_sub64', 'x86_mul64', 'x86_shl64')           # any number of 64 bits


def asked(x: Value) -> Any:
    return [x[0], *map(asked, x[1:])] if isinstance(x, tuple) else 'open' if x == OPEN else x


@backed('../prelude/compiler/spans.chyp', 'spans.of', (asked, lambda v: v or None))
def span(x: Value) -> Optional[Span]:
    """The smallest and the largest number it can be, if that is known."""
    if isinstance(x, int):
        return x, x
    if isinstance(x, str):
        return None
    found = work_out(x)
    if found and -TOP <= found[0] <= found[1] < TOP:
        return found
    return FULL if x[0] in WHOLE else None


def work_out(x: tuple[Any, ...]) -> Optional[Span]:
    box = x[0]
    if box in ALWAYS:
        return ALWAYS[box]
    if box in WHOLE[:2]:
        return span(x[1]) or FULL
    if box == 'x86_choose':
        one, two = span(x[2]), span(x[3])
        return (min(one[0], two[0]), max(one[1], two[1])) if one and two else None
    one, two = span(x[1]), span(x[2])
    if box in ('x86_min64', 'x86_max64'):
        if not one or not two:
            return None
        (a, b), (c, d) = one, two
        return (min(a, c), min(b, d)) if box == 'x86_min64' else (max(a, c), max(b, d))
    if box in BOTH:
        if not one or not two:
            return None
        (a, b), (c, d) = one, two
        if box == 'x86_add64':
            return a + c, b + d
        if box == 'x86_sub64':
            return a - d, b - c
        if a < 0 or c < 0:
            return None
        return (a * c, b * d) if box == 'x86_mul64' else ((a * c) >> 64, (b * d) >> 64)
    k = two[0] if two and two[0] == two[1] else None
    if k is None:
        return None
    a, b = one or FULL
    if box in AFTER:
        if box == 'x86_when_below':
            return (0, k - 1) if one and k > 0 else None
        if not one or box == 'x86_when_less' and k == -TOP:
            return None
        return (min(a, k - 1), min(b, k - 1)) if box == 'x86_when_less' else (max(a, k), max(b, k))
    if box == 'x86_and':
        return (0, k) if k >= 0 else None
    if box == 'x86_sar64':
        return (a >> k, b >> k) if 0 <= k < 64 else None
    if box == 'x86_shr64':
        return None if not 0 < k < 64 else (a >> k, b >> k) if a >= 0 else (0, (2**64 - 1) >> k)
    if box == 'x86_shl64':
        return (0, b << k) if a >= 0 and 0 <= k < 63 else None
    if k <= 0:
        return None
    if box in ('x86_urem64', 'x86_rem'):
        return (0, k - 1) if box == 'x86_urem64' or a >= 0 else (1 - k, k - 1)
    if box == 'x86_udiv64':
        return (a // k, b // k) if a >= 0 else None
    return int_div(a, k), int_div(b, k)
