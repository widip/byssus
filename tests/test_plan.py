"""compiler/plan.chyp: the order of the boxes, and what is needed."""
from random import Random

from byssus import backend
from byssus.x86.plan import in_turn, needed


def test_everything_comes_after_what_it_needs():
    random, cycles = Random(0), 0
    with backend('both'):
        for size in (1, 2, 4, 8, 20, 60):
            for _ in range(30):
                names = random.sample(range(200), size)
                back = random.random() < .3
                needs = [(n, random.sample(names if back else names[:i], random.randint(0, min(3, size if back else i)))) for i, n in enumerate(names)]
                start = random.sample(names, random.randint(1, size))
                order = in_turn(start, needs)
                if not order:
                    cycles += 1
                    assert back
                    continue
                assert len(set(order)) == len(order) and set(start) <= set(order)
                for n in order:
                    assert all(order.index(m) < order.index(n) for m in dict(needs)[n])
    assert cycles > 10


def test_a_deep_chain():
    with backend('both'):
        assert in_turn([999], [(n, [n - 1] if n else []) for n in range(1000)]) == list(range(1000))


def test_what_is_needed():
    random = Random(1)
    with backend('both'):
        assert needed([([3], [1, 2]), ([4], [3, 3]), ([5], [1])], [4, 5]) == [[1, 2], [1, 3], [1, 4], [4, 5]]
        for _ in range(150):
            pick = lambda k: [random.randrange(12) for _ in range(random.randint(0, k))]
            steps, end = [(pick(2), pick(3)) for _ in range(random.randint(0, 12))], pick(5)
            found = needed(steps, end)
            for i, names in enumerate(found):
                for n in range(12):                  # by its meaning: used before it is made again
                    use = next((k for k in range(i, len(steps)) if n in steps[k][1]), len(steps) if n in end else None)
                    made = next((k for k in range(i, len(steps)) if n in steps[k][0]), len(steps))
                    assert (n in names) == (use is not None and use <= made)
