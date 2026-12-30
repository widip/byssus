"""compiler/decide.chyp: which rule applies when the spans of the inputs are known, and which one proves a span."""
from random import Random

from byssus import backend
from byssus.x86.decide import CUTS, ONLY, USES, WIDE, decide, proof
from byssus.x86.spans import ALWAYS, BOTH, BY, FULL, WHOLE

EDGES = [-2**63, -2**31 - 1, -2**31, -32768, -129, -128, -1, 0, 1, 2, 3, 7, 8, 127, 128, 255, 256, 65535, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**63 - 1]


def some(random):
    k = random.random()
    if k < .1:
        return None
    a, b = sorted(random.choice(EDGES) for _ in range(2))
    return (a, a) if k < .4 else FULL if k < .45 else (a, b)


def test_both_decide_the_same():
    random, said = Random(0), {}
    with backend('both'):
        for box in sorted(USES):
            for _ in range(400):
                count = 1 if box in CUTS else 3 if box == 'x86_choose' else 2
                inputs = []
                for _ in range(count):
                    s = some(random)
                    sort = 'number' if s and s[0] == s[1] and random.random() < .7 else random.choice(['open', 'x86_zero8', 'x86_low32', 'x86_low16', 'x86_shr64'])
                    inputs.append((sort, s))
                found = decide(box, inputs, some(random) if box in ONLY or box in WIDE else None)
                said.setdefault(found and found[0], set()).add(box)
    assert set(said) == {None, 'only', 'fits', 'mask', 'turn', 'yes', 'no', 'first', 'second'}
    assert len(said['fits']) == 6 + 3 + 3 + 3 and said['only'] == set(ONLY)


def test_both_prove_the_same_way():
    random = Random(1)
    with backend('both'):
        for box in sorted({*ALWAYS, *BOTH, *BY, *WHOLE, 'x86_choose'}):
            for _ in range(60):
                proof(box, some(random), [some(random) for _ in range(2)])
