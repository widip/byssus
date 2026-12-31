"""compiler/users.chyp: what can be reached."""
from random import Random

from byssus import backend
from byssus.x86.users import reached


def graph(random, size, most):
    return [(n, [random.randrange(size) for _ in range(random.randint(0, most))]) for n in range(size)]


def test_what_can_be_reached():
    random = Random(0)
    with backend('both'):
        for size in (1, 3, 10, 40):
            for _ in range(40):
                leads, start = graph(random, size, 2), [random.randrange(size) for _ in range(random.randint(0, 3))]
                found = reached(start, leads)
                far = set(start)
                for _ in range(size):
                    far |= {m for n in far for m in dict(leads)[n]}
                assert set(found) == far and len(found) == len(far)
