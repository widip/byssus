"""compiler/table.chyp and drawing.chyp: tables, and the order in which the boxes of a diagram are drawn."""
import os
from random import Random

import byssus
from byssus import backend, chyp
from byssus.loader import drawing_order

TABLE = os.path.join(os.path.dirname(byssus.__file__), 'prelude', 'compiler', 'table.chyp')


@chyp(TABLE, 'table.put')
def put(entry, table):
    """No Python: a table looks different there."""
    raise NotImplementedError


@chyp(TABLE, 'table.get')
def get(key, table):
    raise NotImplementedError


def test_tables_are_like_dictionaries():
    random = Random(0)
    with backend('chyp'):
        for size in (3, 40, 100000):
            table, same = 0, {}
            for _ in range(300):
                key, value = random.randrange(size), random.randint(1, 9)
                table, same[key] = put((key, value), table), value
                other = random.randrange(size)
                assert get(key, table) == value and get(other, table) == same.get(other, 0)
            assert all(get(k, table) == v for k, v in same.items())


def test_boxes_come_after_their_inputs():
    random = Random(0)
    with backend('both'):
        for size in (0, 1, 5, 20, 150):
            for _ in range(8):
                wires, boxes = [7, 8], []
                for name in range(size):
                    inputs = random.sample(wires[-9:], random.randint(0, 2))
                    outputs = [len(wires) + 9 + k for k in range(random.randint(0, 2))]
                    wires += outputs
                    boxes.append((name, (inputs, outputs)))
                    if name and random.random() < .5:
                        boxes[-1], boxes[0] = boxes[0], boxes[-1]
                wires = sorted(set(wires))
                there = {7, 8}
                order = drawing_order(boxes, [7, 8])
                assert sorted(order) == list(range(size))
                for name in order:
                    inputs, outputs = dict(boxes)[name]
                    assert there.issuperset(inputs)
                    there.update(outputs)


def test_a_cycle_has_no_order():
    with backend('both'):
        assert drawing_order([(0, ([1, 2], [3])), (1, ([3], [2]))], [1]) == []
        assert drawing_order([(5, ([1], [4])), (0, ([1, 2], [3])), (1, ([3], [2]))], [1]) == []
