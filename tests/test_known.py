"""compiler/known.chyp, parted.chyp and alike.chyp: what native.py, optimize.py and emit.py ask."""
from functools import reduce
from random import Random

from byssus import backend
from byssus.x86.alike import left_over, weigh
from byssus.x86.known import NO_SIZE, READ_INSIDE, as_number, as_pairs, extent, is_pair, known_as, lighter, rows_read
from byssus.x86.memory import STORES
from byssus.x86.parted import parted, stored_at

AT = (*READ_INSIDE, 'array.put.at', 'mine')


def value(random, depth):
    leaf = [lambda: ('w', random.randrange(4)), lambda: ('k', random.randrange(-3, 9)), lambda: ('sym', 'a'), lambda: ('quote', random.choice(AT)),
            lambda: ('cell', ('w', random.randrange(4))), lambda: ('any', ('w', random.randrange(2)), ('w', random.randrange(4))),
            lambda: ('mem', 7)]
    if depth == 0 or random.random() < .15:
        return random.choice(leaf)()
    a, b = value(random, depth - 1), value(random, depth - 1)
    return random.choice([('pair', a, b), ('pair', a, b), ('comp', a, b), ('ite', a, b, a), array(random, depth - 1),
                          ('pev', ('quote', random.choice(AT)), ('pair', a, b)), ('pev', a, b)])


def array(random, depth):
    size = random.choice([('size', random.randrange(9)), ('w', 1), NO_SIZE])
    return ('array', size, ('row', ('w', random.randrange(4))) if random.random() < .5 or not depth else program(random, depth - 1))


def program(random, depth):
    """A program for the numbers of an array, from arrays."""
    def one():
        return array(random, depth) if random.random() < .8 else value(random, depth)
    name = random.choice(AT)
    return ('pev', ('quote', name), ('pair', one() if name == 'array.put.at' else value(random, 1),
                                     ('pair', one(), one()) if name == 'array.zip.at' else one()))


def rows(v):
    """All addresses of rows in a value."""
    return [v[1]] if v[0] == 'row' else [r for x in v[1:] if isinstance(x, tuple) for r in rows(x)]


def test_values_known_in_part():
    random = Random(0)
    with backend('both'):
        assert extent(('array', ('size', 5), ('row', ('w', 1)))) == ('k', 5) and extent(('array', ('w', 2), ('row', ('w', 1)))) == ('w', 2)
        assert as_number(('k', 7)) == ('k', 7) and as_number(('sym', 'a')) == ('k', 0) and as_number(('w', 0)) == ('w', 0)
        # a size is not a value, so there is nothing to know about it
        assert known_as(('array', ('size', 3), ('any', ('w', 0), ('w', 1))), ('w', 0)) == ('array', ('size', 3), ('cell', ('w', 1)))
        for _ in range(300):
            v = value(random, 4)
            if v[0] != 'any':
                assert not is_pair(v) or as_number(v) == ('k', 0)
            told = known_as(v, ('w', 0))
            assert told == known_as(told, ('w', 0)) and "('any', ('w', 0)" not in repr(told)


def test_programs_of_arrays():
    random = Random(1)
    row = ('array', ('w', 1), ('row', ('w', 2)))
    light = ('array', NO_SIZE, ('row', ('w', 2)))
    many = 0
    with backend('both'):
        for name in AT:
            p = ('pev', ('quote', name), ('pair', row, ('pair', row, row)))
            assert lighter(p) == ('pev', p[1], ('pair', light, p[2][2]) if name == 'array.put.at' else
                                  ('pair', row, ('pair', light, light)) if name in READ_INSIDE else p[2])
        assert rows_read(('pev', ('quote', 'array.zip.at'), ('pair', ('w', 0), ('pair', row, row)))) == [('w', 2)]
        assert rows_read(('pev', ('quote', 'array.reverse.at'), ('pair', ('w', 0), row))) == []
        for _ in range(300):
            p = program(random, 4)
            found = rows_read(p)
            many += len(found) > 1
            assert len(set(found)) == len(found) and set(found) <= set(rows(p)) and rows(lighter(p)) == rows(p)
            as_pairs(p), as_pairs(value(random, 3))
    assert many > 5


def test_programs_are_pairs_as_in_the_runtime():
    with backend('both'):
        assert as_pairs(('comp', ('quote', 'f'), ('quote', 'g'))) == ('pair', ('sym', 'seq'), ('pair', ('quote', 'f'), ('quote', 'g')))
        assert as_pairs(('quote', 'f')) is None is as_pairs(('ite', ('k', 1), ('quote', 'f'), ('quote', 'g')))
        const, same = ('pair', ('sym', 'const'), ('k', 5)), ('pair', ('sym', 'id'), ('k', 0))
        assert as_pairs(('pev', ('quote', 'f'), ('k', 5))) == (
            'pair', ('sym', 'seq'), ('pair', ('pair', ('sym', 'fork'), ('pair', const, same)), ('quote', 'f')))


def tree(random, depth):
    if depth == 0 or random.random() < .3:
        return random.choice(['?', ('n.8',), ('n.16',)])
    if random.random() < .4:
        return (random.choice(STORES), tree(random, depth - 1), random.choice([('n.8',), ('n.16',), '?']), tree(random, depth - 1))
    return ('cons', tree(random, depth - 1), tree(random, depth - 1))


def test_where_trees_differ():
    random = Random(2)
    seen = set()
    with backend('both'):
        assert stored_at(('x86_store64', '?', ('n.8',), ('x86_store8', '?', '?', '?'))) == [('x86_store64', 'n.8'), None]
        for _ in range(400):
            a = tree(random, 4)
            b = a if random.random() < .1 else tree(random, 4)
            found = parted(a, b)
            assert (found is None) == (a == b) and parted(b, a) == found
            if found:
                what, path = found
                x, y = [reduce(lambda t, i: t[1 + i], path, t) for t in (a, b)]
                seen.add(what)
                assert x != y and (what == 'open' or '?' not in (x, y)) and (what == 'stores') == ('?' not in (x, y) and stored_at(x) != stored_at(y))
    assert seen == {'open', 'stores', 'grows'}


def test_exclusive_or():
    random = Random(3)
    with backend('both'):
        assert left_over([(1, 'a'), (0, 5), (1, 'b'), (1, 'a'), (0, -3)]) == [(1, 'b'), (0, 5 ^ -3)] and left_over([(0, 4), (0, 4)]) == []
        for _ in range(150):
            of = {n: random.randrange(2**64) for n in 'abcd'}
            terms = [(1, random.choice('abcd')) if random.random() < .7 else (0, random.randrange(4)) for _ in range(random.randrange(9))]
            left = left_over(terms)
            both = [reduce(lambda x, t: x ^ (of[t[1]] if t[0] else t[1]), ts, 0) for ts in (terms, left)]
            assert both[0] == both[1] and len(set(left)) == len(left)


def test_lines_in_loops_count_ten_times():
    random = Random(4)
    with backend('both'):
        assert weigh([]) == 0 and weigh([(1, -1), (0, -1), (1, -1), (1, 1), (1, -1)]) == 22 and weigh([(1, 1), (1, -1)]) == 2
        for _ in range(150):
            n = random.randrange(12)
            lines = [(random.randrange(2), random.choice([-1, -1, random.randrange(n)])) for _ in range(n)]
            loops = [range(to, i + 1) for i, (_, to) in enumerate(lines) if 0 <= to < i]
            assert weigh(lines) == sum(c * (10 if any(i in r for r in loops) else 1) for i, (c, _) in enumerate(lines))
