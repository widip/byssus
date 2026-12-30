"""compiler/users.chyp: who frees a value in memory, and when."""
from random import Random

from byssus import backend
from byssus.x86.users import hand, outlast, reached, several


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


def test_a_whole_is_needed_as_long_as_its_parts():
    random = Random(1)
    with backend('both'):
        assert outlast([1, 2, 3, 4], [(1, 2), (3, 7)], [(2, [1]), (3, [2])]) == [7, 7, 7, -1]
        for size in (1, 4, 12):
            for _ in range(80):
                inside = graph(random, size, 2)
                last = [(n, random.randint(0, 9)) for n in range(size) if random.random() < .7]
                found = outlast(list(range(size)), last, inside)
                for n in range(size):
                    # the latest step of all that were found in it, however deep
                    parts = [m for m in range(size) if n in reached([m], inside)]
                    assert found[n] == max(dict(last).get(m, -1) for m in parts)


def test_every_count_comes_out_right():
    random = Random(2)
    with backend('both'):
        for _ in range(1500):
            held = [(n, (random.randint(0, 1), random.randint(-1, 2))) for n in random.sample(range(9), random.randint(0, 5))]
            step, way = random.randint(-1, 2), [random.randrange(9) for _ in range(random.randint(0, 5))]
            stay = random.sample(range(9), random.randint(0, 2))
            kept, (gone, drops) = hand(step, held, way, stay)
            assert len(kept) == len(way)
            for n, (owned, until) in held:
                # one count for this piece if it owns it: every one it hands on has a count of its own, and at the
                # last step nothing is left here
                counts = owned + sum(k for k, m in zip(kept, way) if m == n) - way.count(n) - drops.count(n)
                assert counts == (1 if owned and until != step else 0)
            assert all(not k for k, m in zip(kept, way) if m not in dict(held))


def test_registers_that_are_free():
    all_ = ['rax', 'rcx', 'rdx', 'rsi']
    with backend('both'):
        assert several(2, ['rcx'], all_) == ['rax', 'rdx']
        assert several(9, ['rcx'], all_) == ['rax', 'rdx', 'rsi'] and several(0, [], all_) == [] == several(1, all_, all_)
