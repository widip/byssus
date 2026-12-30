"""prelude/shapes.chyp: what the compiler knows about a value. shapes_expected.json is what the functions
answered when they were written in Python, for shapes that were made at random."""
import json
import os
from random import Random

from byssus import backend, shapes

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'shapes_expected.json')) as f:
    EXPECTED = json.load(f)
NUMBER, CELL, ANY = 'number', ('cell', 'number'), ('any', 'number', 'number')


def tuples(v):
    return tuple(map(tuples, v)) if isinstance(v, list) else v


def test_the_same_answers_as_in_python():
    assert len(EXPECTED) == 400
    for name, args, want in EXPECTED:
        got = getattr(shapes, name)(*map(tuples, args))
        assert tuples(got) == tuples(want) and type(got) is type(want if name not in ('smaller', 'small', 'join') else tuples(want)), (name, args)


def test_chyp_and_python_agree():
    """Every call runs both, and raises an error where they differ."""
    random = Random(0)

    def shape(depth):
        if depth == 0 or random.random() < .2:
            return random.choice([NUMBER, NUMBER, 'mem', 'out', CELL, ANY, ('quote', random.choice('fg')), ('sym', 'add'), ('entry', 'f'), ('size', 3)])
        kind = random.choice(['pair', 'pair', 'pev', 'comp', 'ite', 'array'])
        if kind == 'array':
            return random.choice([shapes.ROW_SHAPE, ('array', NUMBER, shape(depth - 1)), shapes.table_shape(('size', random.randint(0, 4)))])
        return (kind, *(shape(depth - 1) for _ in range(3 if kind == 'ite' else 2)))

    def near(s):
        if isinstance(s, str) or s[0] in shapes.ATOMS or random.random() < .2:
            return shape(1)
        return (s[0], *(near(x) if random.random() < .5 else x for x in s[1:]))
    with backend('both'):
        for _ in range(1500):
            s = shape(random.randint(0, 4))
            for ask in (shapes.kinds, shapes.rows, shapes.programs, shapes.places, shapes.size, shapes.arrays, shapes.plain_data, shapes.smaller):
                ask(s)
            shapes.small(s, random.randint(0, 6))
            shapes.join(s, near(s))


def test_join():
    pair = ('pair', NUMBER, ('sym', 'add'))
    assert shapes.join(pair, ('pair', NUMBER, ('sym', 'sub'))) == ('pair', NUMBER, ANY)
    assert shapes.join(pair, CELL) == CELL and shapes.join(pair, NUMBER) == ANY
    assert shapes.join(NUMBER, 'mem') is None is shapes.join(('pair', 'mem', NUMBER), CELL)


def test_answers_can_be_changed_without_harm():
    shapes.kinds(CELL).append('more')
    assert shapes.kinds(CELL) == [NUMBER]
    assert shapes.places(('pair', CELL, ANY)) == [(None, 0), (1, 2)]


def test_small_arrays():
    two = ('array', ('size', 2), ('table', NUMBER, NUMBER))
    assert shapes.table_shape(('size', 2)) == two and shapes.kinds(two) == [NUMBER, NUMBER]
    assert shapes.join(two, ('array', ('size', 2), ('quote', 'f'))) == two
    assert shapes.join(two, shapes.table_shape(('size', 3))) == shapes.ROW_SHAPE == shapes.join(two, shapes.ROW_SHAPE)
