"""The edges of machine numbers, which the library names in lib/machine/edges.chyp for words of any size, as Python lists.

EDGES fit in a register of x86-64, and have the edges of 8, 16 and 32 bits too. BEYOND are the first numbers that don't fit. A test that needs a
number for a reason of its own adds it: [*EDGES, 58]."""
import os
from functools import lru_cache

from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE


@lru_cache
def library() -> Runtime:
    return Runtime(load(os.path.join(PRELUDE, 'x86', 'edges.chyp')))


def ask(name: str, *inputs: int) -> list[int]:
    """The numbers in the list that a box of the library gives, each once."""
    v, out = library().call(name, list(inputs)), {}
    while v != 0:
        out[v[0]], v = None, v[1]
    return list(out)


def number(name: str, *inputs: int) -> int:
    return library().call(name, list(inputs))


BITS = number('x86.word')
LOW, HIGH = number('word.lowest', BITS), number('word.highest', BITS)
TOP = HIGH + 1                                    # the first number that is too large
EDGES, BEYOND = ask('x86.edges'), ask('x86.beyond')
FEW = ask('word.edges', BITS)                     # without those of shorter words, for tests that try all pairs
PLAIN = list(dict.fromkeys(n % 2**BITS for n in EDGES))      # the same bits, read without a sign
