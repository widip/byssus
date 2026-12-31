"""What comes before each box of a piece of code: x86/lineup.py and prelude/compiler/lineup.chyp."""
from random import Random

from byssus.backed import as_list, backend, items
from byssus.x86.lineup import TWICE, lineup
from byssus.x86.plan import in_turn


def order(boxes, given, ends, more=()):
    """The order of the boxes, and the wires that are a world."""
    with backend('both'):
        found = lineup(as_list((kind, (as_list(takes), (as_list(gives), as_list(rest)))) for kind, takes, gives, rest in boxes), as_list(given), as_list(ends), as_list(more))
        if found == TWICE:
            return TWICE, []
        start, (needs, worlds) = found
        return in_turn(items(start), [(n, items(before)) for n, before in items(needs)]), items(worlds)


def piece(r):
    """Boxes that take the memory (wire 1) and the output (wire 2) on their way."""
    boxes, now, numbers, n = [], {'mem': 1, 'out': 2}, [3, 4], 5
    for _ in range(r.randint(1, 14)):
        a, b = r.choice(numbers), r.choice(numbers)
        mem, out = now['mem'], now['out']
        kind, takes, gives, rest = r.choice([
            ('n', [], ['number'], []), ('sum', [a, b], ['number'], []), ('x', [a, mem], ['number'], []), ('x', [a], ['number'], []),
            ('store', [a, b, mem], ['mem'], []), ('own', [a, mem], ['number', 'mem'], []), ('dev', [a, out], ['number', 'out'], []),
            ('read', [a, b, a, mem, out], ['number', 'mem', 'out'], []), ('write', [a, b, a, mem, out], ['number', 'out'], []),
            ('call', [a, mem], ['number'], [0]), ('call', [a, mem, out], ['mem', 'number', 'out'], [1, 0, 1]), ('checked', [a, out], ['number', 'out'], [0, 1])])
        wires = list(range(n, n + len(gives)))
        n += len(gives)
        for k, w in zip(gives, wires):
            if k == 'number':
                numbers.append(w)
            else:
                now[k] = w
        boxes.append((kind, takes, wires, rest))
    return boxes, now, numbers


def test_nobody_looks_at_a_memory_that_is_gone():
    r = Random(1)
    for _ in range(400):
        boxes, now, numbers = piece(r)
        ends = [*now.values(), *r.sample(numbers, r.randint(0, 2))]
        r.shuffle(ends)
        more = r.sample(numbers, 1)
        found, worlds = order(boxes, [(1, 1), (2, 1), (3, 0), (4, 0)], ends, more)
        world = {'mem': 1, 'out': 2}
        has, seen = {1, 2, 3, 4}, 0
        for kind, takes, gives, rest in (boxes[n - 1] for n in found):
            assert has.issuperset(takes)
            for w in takes:
                assert w not in worlds or w in world.values()      # it is the memory as it is now, not an older one
            new = [w for w in gives if w in worlds]
            old = [k for k, w in world.items() if w in takes and not (kind in ('x', 'write') and k == 'mem' or kind == 'call' and rest == [0])]
            assert len(new) == len(old)
            world.update(zip(old, new))
            has.update(gives)
            seen += 1
        assert seen == len(set(found)) and has.issuperset([*ends, *more])
        assert world == now
        used = {w for _, takes, _, _ in boxes for w in takes} | {*ends, *more}
        assert all(n in found for n, (kind, _, gives, _) in enumerate(boxes, 1) if kind == 'call' and used.isdisjoint(gives))


def test_there_is_only_one_memory():
    store = ('store', [2, 2, 1], [3], []), ('store', [2, 2, 1], [4], [])
    assert order(store, [(1, 1), (2, 0)], [3, 4])[0] == TWICE
    assert order(store[:1], [(1, 1), (2, 0)], [1, 3])[0] == TWICE
    # what is written there comes from memory after the write
    late = ('store', [5, 2, 1], [3], []), ('x', [2, 3], [5], [])
    assert order(late, [(1, 1), (2, 0)], [3])[0] == []


def test_worlds_first_and_a_step_of_a_loop_last():
    boxes = ('n', [], [3], []), ('sum', [3, 2], [4], []), ('x', [2], [5], []), ('store', [2, 2, 1], [6], [])
    assert order(boxes, [(1, 1), (2, 0)], [4, 5, 6])[0] == [4, 3, 1, 2]
    # a load comes before the write
    assert order([('store', [2, 2, 1], [3], []), ('x', [2, 1], [4], [])], [(1, 1), (2, 0)], [3, 4])[0] == [2, 1]
