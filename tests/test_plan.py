"""compiler/plan.chyp: the order of the boxes, what is needed, and which registers are used."""
from random import Random

from byssus import backend
from byssus.x86.plan import free, homes, in_turn, needed, soonest

REGISTERS = ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8']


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


def test_what_is_used_first():
    random = Random(2)
    with backend('both'):
        for _ in range(200):
            names = random.sample(range(15), random.randint(0, 9))
            soonest(names, [random.sample(range(15), random.randint(0, 4)) for _ in range(random.randint(0, 6))])
        assert soonest([1, 2, 3, 4], [[4], [], [2, 1]]) == [4, 1, 2, 3]


def test_registers():
    random = Random(3)
    with backend('both'):
        assert free(['rax', 'rdx'], REGISTERS) == 'rcx' and free(REGISTERS, REGISTERS) is None
        for _ in range(400):
            have = [random.choice([0, *REGISTERS]) for _ in range(random.randint(0, 7))]
            found = homes(have, REGISTERS)
            free(have, REGISTERS)
            assert len(set(found)) == len(found) and (len(found) == len(have) or len(have) == 7 or not found)
            assert all(h == f for i, (h, f) in enumerate(zip(have, found)) if h and h not in have[:i])
