"""compiler/places.chyp, and what was added to plan.chyp and users.chyp."""
from random import Random

from byssus import backend
from byssus.x86.places import apart, before
from byssus.x86.plan import heights, in_turn


def test_places():
    random = Random(0)
    with backend('both'):
        for _ in range(1500):
            (p, x), (q, y) = [(random.choice([0, 0, 1, 2]), random.choice([-16, -8, -4, 0, 1, 4, 8, 2**62])) for _ in range(2)]
            n, m = random.choice([1, 2, 4, 8]), random.choice([1, 2, 4, 8])
            common = p == q and abs(x - y) < 20 and bool({*range(x, x + n)} & {*range(y, y + m)})
            assert apart(((p, x), n), ((q, y), m)) == (not common) == apart(((q, y), m), ((p, x), n))
            assert before(((p, x), n), (q, y)) == ((p, x + n) <= (q, y))


def test_heights():
    random = Random(1)
    with backend('both'):
        # a full tree of 8 leaves takes 4 registers, a list one after the other takes 2
        tree = [(k, [2 * k, 2 * k + 1] if k < 8 else []) for k in range(15, 0, -1)]
        assert heights(tree)[-1] == 4
        assert heights([(0, []), *((k, [k - 1, 100]) for k in range(1, 9))])[1:] == [2] * 8
        for _ in range(150):
            size = random.randint(1, 25)
            needs = [(n, random.sample(range(n), min(n, random.randint(0, 4)))) for n in range(size)]
            order = in_turn([size - 1], needs)
            heights([(n, dict(needs)[n]) for n in order])
