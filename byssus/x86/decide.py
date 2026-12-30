"""Which rule applies when the spans of the inputs of a box are known, and which rule proves the span of a box.
In Python and in prelude/compiler/decide.chyp. Used by ranges.py.
"""
from __future__ import annotations

from typing import Any, Optional

from ..backed import backed
from ..shapes import there
from .spans import ALWAYS, BOTH, FULL, SIGNED, WHOLE, Span

FILE = '../prelude/compiler/decide.chyp'
CUTS = {f'x86_{n}{b}': s for b in SIGNED for n, s in (('zero', (0, 2**b - 1)), ('low', SIGNED[b]))}
ONLY = ('x86_and', 'x86_shr64', 'x86_sar64', 'x86_choose')
WIDE = {f'x86_{n}32': f'x86_{n}64' for n in ('add', 'sub', 'mul')}
TESTS = {'x86_equal32': 'x86_equal', 'x86_less32': 'x86_less', 'x86_below32': 'x86_below'}
DECIDED = ('x86_less', 'x86_below', 'x86_equal', 'x86_min64', 'x86_max64')
USES = {*DECIDED, *CUTS, *ONLY, *WIDE, *TESTS, 'x86_rem', 'x86_urem64'}

Tree = Any
Input = tuple[str, Optional[Span]]             # 'number', 'open' or the box it comes from, and its span
UNKNOWN = lambda v: 0 if v is None else [(s, x or 0) for s, x in v] if isinstance(v, list) else v
SPANS = lambda v: 0 if v is None else [x or 0 for x in v] if isinstance(v, list) else v


def within(x: Optional[Span], limits: Span) -> bool:
    return x is not None and limits[0] <= x[0] and x[1] <= limits[1]


@backed(FILE, 'decide.rule', (UNKNOWN, lambda v: v or None))
def decide(box: str, inputs: list[Input], whole: Optional[Span]) -> Optional[tuple[str, Span]]:
    """What can be said about a box in USES: see decide.chyp. `whole` is the span of what it gives, and for a box
    of 32 bits, of what the same box of 64 bits gives."""
    if all(sort == 'number' for sort, _ in inputs):
        return None                            # worked out by running it
    if box in ONLY and whole and whole[0] == whole[1]:
        return 'only', whole
    first, one = inputs[0]
    if box in CUTS:
        return ('fits', CUTS[box]) if within(one, CUTS[box]) else None
    if box in WIDE:
        return ('fits', SIGNED[32]) if within(whole, SIGNED[32]) else None
    two = inputs[1][1]
    if box in TESTS:
        return ('fits', SIGNED[32]) if within(one, SIGNED[32]) and within(two, SIGNED[32]) else None
    if box in ('x86_and', 'x86_rem', 'x86_urem64'):
        if not two or two[0] != two[1]:
            return None
        if box == 'x86_and' and first in CUTS and within(two, (0, CUTS[first][1] - CUTS[first][0])):
            return 'mask', (0, 0)              # the bits that were cut off are masked anyway
        k = two[0] if box == 'x86_and' else two[0] - 1
        return ('fits', (0, k)) if within(one, (0, k)) and (box != 'x86_and' or k & k + 1 == 0) else None
    if box not in DECIDED or not one or not two:
        return None
    (a, b), (c, d) = one, two
    if box in ('x86_min64', 'x86_max64') and a == b and first == 'number':
        return 'turn', (0, 0)                  # the number goes last
    if box == 'x86_below' and (a < 0 or c < 0):
        return None
    if box == 'x86_equal':
        end = 'no' if b < c or d < a else None
    elif box in ('x86_min64', 'x86_max64'):
        left, right = (b <= c, d <= a) if box == 'x86_min64' else (d <= a, b <= c)
        end = 'first' if left else 'second' if right else None
    else:
        end = 'yes' if b < c else 'no' if d <= a else None
    return (end, (0, 0)) if end else None


@backed(FILE, 'decide.proof', (SPANS, lambda v: v))
def proof(box: str, whole: Optional[Span], inputs: list[Optional[Span]]) -> tuple[str, int]:
    """Which rule says what a box gives, and the spans of how many inputs it is about."""
    if whole == FULL and box in WHOLE:
        return 'full', 0
    if box == 'x86_choose':
        return 'choose', 0
    if box in ALWAYS or box in ('x86_and', 'x86_urem64'):
        return 'plain', 0
    if box in ('x86_shr64', 'x86_rem'):
        return ('positive', 1) if inputs[0] and inputs[0][0] >= 0 else ('plain', 0)
    return 'plain', 2 if box in BOTH else 1


# ------------------------------------------------------------ x86_choose, for choices.py
LARGEST = 2**63 - 1
PICKS = {'x86_less': ('x86_min64', 'x86_max64'), 'x86_below': ('x86_umin64', 'x86_umax64'), 'x86_equal': ('choose_equal_same', 'choose_equal_other')}


@backed(FILE, 'decide.picks', ((lambda v: v), lambda v: v or None))
def picks(box: str, asked: list[int | str], given: list[int | str]) -> Optional[tuple[str, int]]:
    """What `test ? x : y` is, where the test compares x and y: the rule, and 1 if they are given the other way round."""
    if box not in PICKS or asked not in (given, given[::-1]):
        return None
    turned = int(asked != given)
    return PICKS[box][turned], turned


@backed(FILE, 'decide.turns', (there, bool))
def turns(box: str, one: Tree, two: Tree, alike: bool) -> bool:
    """Whether to turn a comparison of a known number `one` with something else round, as 5 < x is not x < 6. The
    numbers are trees as in sums.py. `alike` says that it chooses between the two that it compares: x86_min64 or x86_max64."""
    if box not in ('x86_less', 'x86_below') or not isinstance(one, int) or isinstance(two, int):
        return False
    return (0 if box == 'x86_below' else -LARGEST - 1) <= one < LARGEST and not (alike and box == 'x86_less')
