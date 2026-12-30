"""numbers.py and spans.py: with the backend `both`, a call raises an error where chyp and Python differ."""
from random import Random

from byssus import backend
from byssus.numbers import int_div, magic, signed
from byssus.x86.spans import ALWAYS, BOTH, BY, FULL, OPEN, TOP, span


def test_signed_and_divided():
    random = Random(0)
    with backend('both'):
        for bits in (8, 16, 32, 64):
            for v in (0, 1, -1, 2**bits - 1, 2**bits // 2, 2**bits // 2 - 1, *(random.randint(-2**70, 2**70) for _ in range(50))):
                assert (signed(v, bits) - v) % 2**bits == 0 and -2**bits <= 2 * signed(v, bits) < 2**bits
        assert [int_div(a, 3) for a in (-4, -3, -2, 0, 2, 3, 4)] == [-1, -1, 0, 0, 0, 1, 1]


def test_magic_divides():
    random = Random(0)
    with backend('both'):
        assert magic(2**64 - 1, True) == [] != magic(3, False)
        for d in [*range(2, 200), *(random.randrange(2, 2**random.randint(2, 62)) for _ in range(200))]:
            for signs in (False, True):
                if found := magic(d, signs):
                    m, s = found
                    for x in (0, 1, d - 1, d, 2**64 // d * d - 1, 2**63 - 1, *([] if signs else [2**64 - 1])):
                        assert x >= 2**(64 - signs) or m * x >> 64 + s == x // d


def random_value(random, depth):
    if depth == 0 or random.random() < .25:
        return random.choice([OPEN, 0, 1, -1, 63, 64, 5, -TOP, TOP - 1, random.randint(-300, 300), random.randrange(-TOP, TOP)])
    box = random.choice(['x86_choose', *BOTH, *BY, *BY, 'x86_low64', 'x86_load64', *random.sample(sorted(ALWAYS), 4)])
    size = 3 if box == 'x86_choose' else 2 if box in BOTH or box in BY else 1
    args = [random_value(random, depth - 1) for _ in range(size)]
    if box in BY and random.random() < .7:
        args[1] = random.choice([0, 1, 2, 7, 62, 63, 64, -1, random.randint(1, 1000)])
    return (box, *args)


def test_spans():
    random = Random(0)
    known = 0
    with backend('both'):
        for _ in range(6000):
            s = span(random_value(random, random.randint(1, 4)))
            known += s is not None and s != FULL
        for box in ALWAYS:
            assert span((box, OPEN, OPEN)) == ALWAYS[box]
        assert span(('x86_add64', ('x86_low8', OPEN), 5)) == (-123, 132)
        assert span(('x86_when_less', ('x86_load64', OPEN), 17)) == (-TOP, 16)
    assert known > 1500
