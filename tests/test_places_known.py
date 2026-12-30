"""What was added to compiler/places.chyp: bytes that are known to be apart, and what follows for loads and stores."""
from itertools import product
from random import Random

from byssus import backend
from byssus.x86.places import FAR, firsts, goes_up, hidden, said_size, surely_apart

GROUPS = [([1, 2], 32), ([2, 3, 4], 8)]


def some(random):
    """Some bytes in the own stack, or at a pointer."""
    p = random.choice([0, 0, 1, 1, 2, 3, -1])
    return (p, random.choice([-32, -24, -16, -12, -8, -4] if p == 0 else [-8, 0, 4, 8, 16, 24, 28, 32])), random.choice([1, 2, 4, 8])


def test_what_is_known():
    random = Random(0)
    with backend('both'):
        assert [said_size(GROUPS, *pq) for pq in ((1, 2), (2, 1), (1, 3), (4, 2), (1, 5))] == [32, 32, 0, 8, 0]
        assert surely_apart(((1, 24), 8), ((2, 0), 8), GROUPS) and not surely_apart(((1, 28), 8), ((2, 0), 8), GROUPS)
        assert not surely_apart(((1, 0), 8), ((1, FAR), 8), GROUPS) and surely_apart(((0, 0), 8), ((0, FAR), 8), GROUPS)
        assert surely_apart(((0, -8), 8), ((1, 0), 8), []) and not surely_apart(((0, -4), 8), ((1, 0), 8), []) and not surely_apart(((0, -8), 8), ((1, -8), 8), [])
        # pointers anywhere that agree with what is said: bytes that are surely apart have no address in common
        stack = 10**6
        for _ in range(400):
            a, b = some(random), some(random)
            known = surely_apart(a, b, GROUPS)
            assert known == surely_apart(b, a, GROUPS)
            for _ in range(6 if known else 0):
                at = {0: stack}
                while True:
                    at.update({p: random.randrange(stack, stack + 200) for p in (1, 2, 3, 4, -1)})
                    if all(abs(at[p] - at[q]) >= size for ps, size in GROUPS for p, q in product(ps, ps) if p != q):
                        break
                one, two = [{*range(at[p] + x, at[p] + x + n)} for (p, x), n in (a, b)]
                assert not one & two


def test_the_order_of_stores():
    random = Random(1)
    with backend('both'):
        assert goes_up(((1, 0), 8), ((0, -8), 8)) and not goes_up(((0, -8), 8), ((1, 0), 8)) and goes_up(((0, -16), 8), ((0, -8), 8))
        for _ in range(300):
            a, b = some(random), some(random)
            assert not (goes_up(a, b) and goes_up(b, a))


def test_stores_that_are_useless():
    random = Random(2)
    found = 0
    with backend('both'):
        assert hidden(((0, -8), 8), [((0, -16), 8), ((0, -8), 8)], []) == 1 and hidden(((0, -8), 8), [((0, -12), 8), ((0, -8), 8)], []) == -1
        for _ in range(400):
            top, below = some(random), [some(random) for _ in range(random.randrange(5))]
            k = hidden(top, below, GROUPS)
            found += k > 0
            assert k == -1 or below[k] == top and all(surely_apart(top, b, GROUPS) for b in below[:k])
    assert found > 2


def test_loads_and_stores_in_order():
    random = Random(3)
    with backend('both'):
        assert firsts([(((1, 0), 8), (0, 0)), (((2, 0), 8), (1, 1)), (((1, 0), 8), (2, 0))], []) == [[], [0], [1]]
        assert firsts([(((1, 0), 8), (0, 0)), (((2, 0), 8), (1, 1)), (((1, 0), 8), (2, 0))], GROUPS) == [[], [], []]
        for _ in range(150):
            stores = random.randrange(4)
            steps = [*((some(random), (2 * k + 1, 1)) for k in range(stores)), *((some(random), (2 * random.randint(0, stores), 0)) for _ in range(random.randrange(4)))]
            for (a, (when, puts)), before in zip(steps, firsts(steps, GROUPS)):
                assert before == [j for j, (b, (sooner, put)) in enumerate(steps) if sooner < when and (puts or put) and not surely_apart(a, b, GROUPS)]
