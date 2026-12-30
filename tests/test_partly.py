"""compiler/values.chyp: the shape of a value and its numbers."""
from random import Random

from byssus import backend
from byssus.partly import fill, filled, pack, pairs_at, shape, unpack
from byssus.shapes import kinds, places
from byssus.x86.native import PAIR


def value(random, depth):
    k = random.randrange(12)
    if depth == 0 or k < 5:
        return random.choice([('w', random.randrange(99)), ('k', random.randint(-2**63, 2**63)), ('mem', 3), ('out', 4), ('k', 0),
                              ('quote', 'f.g'), ('sym', 'red'), ('entry', 'x'), ('size', 3)])
    if k == 5:
        return ('cell', ('w', 1))
    if k == 6:
        return ('any', ('w', 1), ('k', 5))
    sort = random.choice(['pair', 'pev', 'comp', 'ite', 'array', 'table', 'row'])
    return (sort, *(value(random, depth - 1) for _ in range(random.randint(1, 4) if sort == 'table' else 2)))


def test_a_value_is_its_shape_and_its_numbers():
    random = Random(0)
    with backend('both'):
        for _ in range(1500):
            v, leaves = value(random, 4), []
            s = shape(v, leaves)
            assert len(leaves) == len(kinds(s))
            assert filled(s, [*leaves, ('w', 7)]) == (v, [('w', 7)])
            more = [*leaves, ('w', 7)]
            assert fill(s, more) == v and more == [('w', 7)]


def test_pack_and_unpack():
    random = Random(1)
    with backend('both'):
        assert pack([]) == ('k', 0)
        for n in range(1, 9):
            for _ in range(20):
                vs = [value(random, 2) for _ in range(n)]
                assert unpack(pack(vs), n) == vs


def test_pairs_among_the_numbers_of_several_shapes():
    random = Random(2)
    with backend('both'):
        for _ in range(300):
            shapes = [shape(value(random, 3), []) for _ in range(random.randrange(5))]
            outs, want, at = [f'r{i}' for i in range(sum(len(kinds(s)) for s in shapes))], [], 0
            for s in shapes:
                want += [(PAIR if k is None else outs[at + k], outs[at + w], at + w) for k, w in places(s)]
                at += len(kinds(s))
            assert pairs_at(outs, shapes) == want
