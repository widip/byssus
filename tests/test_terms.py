"""compiler/terms.chyp, and the powers of 2 in numbers.chyp."""
from random import Random

from byssus import backend
from byssus.numbers import power_of_two
from byssus.x86.terms import join, meet, pair


def tree(random, size):
    """Copies of one value: the ways to all of them, through copy boxes 0, 1, 2, ..."""
    ways = [[]]
    for box in range(size):
        way = ways.pop(random.randrange(len(ways)))
        ways += [way + [(box, 0)], way + [(box, 1)]]
    return ways


def moved(ways, step):
    """What the rule does to the ways: copy_comm turns a box round, copy_assoc regroups two."""
    rule, back, boxes = step
    if rule == 'copy_comm':
        return [[(b, 1 - s) if b == boxes[0] else (b, s) for b, s in w] for w in ways]
    top, inner = boxes
    out = []
    for w in ways:
        k = next((k for k, (b, _) in enumerate(w) if b == top), None)
        if k is None:
            out.append(w)
            continue
        first, rest = w[k][1], w[k + 1:]
        if not back:                           # ((x y) z) -> (x (y z))
            new, rest = (([(top, 1), (inner, 1)], rest) if first else
                         ([(top, 0)], rest[1:]) if rest[0][1] == 0 else ([(top, 1), (inner, 0)], rest[1:]))
        else:                                  # (x (y z)) -> ((x y) z)
            new, rest = (([(top, 0), (inner, 0)], rest) if first == 0 else
                         ([(top, 0), (inner, 1)], rest[1:]) if rest[0][1] == 0 else ([(top, 1)], rest[1:]))
        out.append(w[:k] + new + rest)
    return out


def test_two_copies_meet():
    random = Random(0)
    with backend('both'):
        assert meet([], [(1, 0)]) is None is meet([(1, 0)], [(2, 1)])
        for _ in range(150):
            ways = tree(random, random.randint(1, 7))
            a, b = random.sample(range(len(ways)), 2)
            for _ in range(60):
                step = meet(ways[a], ways[b])
                if step is None:
                    break
                ways = moved(ways, step)
            # one copy box makes both, the first one first
            assert step is None and ways[a][:-1] == ways[b][:-1] and ways[a][-1] == (ways[b][-1][0], 0) and ways[b][-1][1] == 1


def test_equal_terms_are_joined():
    random = Random(1)
    with backend('both'):
        assert pair([5, -1, 7, -1, 5]) == [0, 4] and pair([1, 2, 3]) == [] == pair([])
        for _ in range(150):
            of = [random.randrange(6) for _ in range(random.randint(0, 6))]
            found = pair(of)
            assert bool(found) == (len(set(of)) < len(of)) and (not found or of[found[0]] == of[found[1]])
        assert [join(4, 1, 4, False), join(4, 1, 3, True), join(4, 1, 2, True), join(2, 1, 2, True), join(4, 1, 2, False), join(2, 1, 2, False)] == [
            ('sum64_comm', [3]), ('sum64_swap', [2, 3]), ('sum64_assoc', [1, 2]), None, ('like', [1, 2]), ('like', [1])]
        for last in range(1, 6):
            for j in range(1, last + 1):
                for i in range(j):
                    for numbers in (False, True):
                        join(last, i, j, numbers)


def test_powers_of_two():
    with backend('both'):
        for k in (0, 1, 2, 5, 31, 62, 63, 64):
            assert power_of_two(2**k) == k and power_of_two(-2**k) == -1
            assert k < 2 or power_of_two(2**k - 1) == -1 == power_of_two(2**k + 1)
        assert power_of_two(0) == -1
