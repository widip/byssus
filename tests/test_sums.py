"""compiler/sums.chyp, and what was added to decide.chyp and terms.chyp for choices.py and memory.py."""
from itertools import product
from random import Random

from byssus import backend
from byssus.loader import load
from byssus.numbers import signed
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.x86.decide import picks, turns
from byssus.x86.sums import SUMS, disjoint, last_rule, parts, two_shifts, with_known
from byssus.x86.terms import first_copy

BOXES = (*SUMS, 'x86_mul64', 'x86_shl64')
WORD = 2**64


def tree(random, depth):
    if random.random() < .35:
        return random.choice([-1, 0, 1, 3, 4, 8, 13, 64])
    if depth == 0 or random.random() < .2:
        return ('',)
    return (random.choice(BOXES), tree(random, depth - 1), tree(random, depth - 1))


def value(t, open_):
    """What a tree gives, where the open values are the next ones of this list."""
    if isinstance(t, int):
        return t
    if t == ('',):
        return next(open_)
    a, b = [value(x, open_) for x in t[1:]]
    return {'x86_add64': a + b, 'x86_sub64': a - b, 'x86_mul64': a * b, 'x86_shl64': a << b % 64}[t[0]] % WORD


def at(t, way):
    for i in way:
        t = t[1 + i]
    return t


def test_disjoint_is_the_test_of_the_rule():
    rt = Runtime(load(f'{PRELUDE}/x86/logical/equal.chyp'))
    random = Random(0)
    numbers = [0, 1, -1, 8, 7, 12, 2**62, -2**63, 2**63 - 1, *(random.randrange(-2**63, 2**63) >> random.randrange(64) for _ in range(12))]
    with backend('both'):
        for c, k in product(numbers, numbers):
            assert disjoint(c, k) == (rt.call('x86_disjoint', [c, k]) == 1)
            if disjoint(c, k):
                x = random.randrange(WORD)
                assert signed((x * c) % WORD | k, 64) == signed(x * c + k, 64)


def test_rules_for_known_numbers():
    random = Random(1)
    seen = set()
    users = [('', ('',)), ('x86_or', 3), ('x86_or', 8), ('x86_or', ('',)), ('x86_add64', 1), ('x86_mul64', ('',)), ('x86_sub64', 2), ('x86_xor', 1)]
    with backend('both'):
        assert with_known(('x86_or', ('x86_mul64', ('',), 8), 7), ('', ('',)), True) == ('or_as_sum', [[], [0]])
        assert with_known(('x86_or', ('x86_mul64', ('',), 8), 9), ('', ('',)), True) is None
        assert with_known(('x86_or', ('x86_mul64', ('',), 8), 7), ('', ('',)), False) is None
        assert with_known(('x86_mul64', ('',), 8), ('', ('',)), True) == ('shift', [[]])
        assert with_known(('x86_mul64', ('',), 8), ('x86_or', 7), True) is None          # a part of a sum, soon
        for c, k, ors in product((1, 6, 8, -8), (0, 1, 7, 8, ('',)), (False, True)):
            seen.add((with_known(('x86_or', ('x86_mul64', ('',), c), k), ('', ('',)), ors) or [''])[0])
        for _ in range(1500):
            t = (random.choice((*BOXES, 'x86_or')), tree(random, 2), tree(random, 2))
            if isinstance(t[1], int) and isinstance(t[2], int):
                continue
            found = with_known(t, random.choice(users), random.random() < .5)
            if found:
                seen.add(found[0])
                assert all(isinstance(at(t, w), tuple) for w in found[1])
    assert seen - {''} == {'mul_comm', 'sum64_comm', 'or_as_sum', 'known_times_times', 'known_plus_times', 'known_minus', 'known_shift', 'shift'}


def test_the_parts_of_a_sum():
    random = Random(2)
    many = 0
    with backend('both'):
        for _ in range(400):
            t = (random.choice(SUMS), tree(random, 4), tree(random, 4))
            boxes, terms = parts(t)
            many += len(terms) > 4
            assert len(terms) == len(boxes) + 1 and terms == sorted(terms) and boxes[0] == []
            assert all(at(t, w)[0] in SUMS for w in boxes)
            # only additions and subtractions lie above a term, so the terms with their signs give the whole
            total = 0
            draws = [random.randrange(WORD) for _ in range(40)]
            opens = iter(draws)
            for w in terms:
                sign = -1 if any(at(t, w[:i])[0] == 'x86_sub64' and w[i] == 1 for i in range(len(w))) else 1
                total += sign * value(at(t, w), opens)
            assert total % WORD == value(t, iter(draws))
    assert many > 20


def test_what_to_do_with_a_sum_that_stays():
    a, b = ('x86_mul64', ('',), 5), ('x86_mul64', ('',), -1)
    random = Random(3)
    with backend('both'):
        assert last_rule(('x86_add64', a, b)) == ('minus', [[], [1]])
        assert last_rule(('x86_add64', a, a)) == ('factor', [[], [0], [1]])
        assert last_rule(('x86_sub64', a, a)) is None is last_rule(('x86_add64', a, ('',)))
        assert last_rule(('x86_add64', ('x86_add64', ('',), b), a)) == ('minus', [[0], [0, 1]])
        for _ in range(300):
            last_rule((random.choice(SUMS), tree(random, 3), tree(random, 3)))


def test_two_shifts_that_fill_a_word():
    with backend('both'):
        assert two_shifts(('x86_or', ('x86_shl64', ('',), 13), ('x86_shr64', ('',), 51))) == (64, [13, 51], 0)
        for box, one, two, j, k in product(('x86_or', 'x86_xor', 'x86_add64'), ('x86_shl64', 'x86_shr32', 'x86_shr64'), ('x86_shl32', 'x86_shr64'),
                                           (0, 13, 32, ('',)), (51, 64, 19)):
            found = two_shifts((box, (one, ('',), j), (two, ('',), k)))
            assert (found is not None) == (one[7:] == two[7:] and one != two and j in (13, 32) and j + k == int(one[7:]) and (box != 'x86_add64' or one[7:] == '64'))
        assert two_shifts(('x86_or', 5, ('x86_shr64', ('',), 51))) is None


def test_choices():
    def run(box, a, b):
        return a == b if box == 'x86_equal' else a < b if box == 'x86_less' else a % WORD < b % WORD
    of = {'x86_min64': min, 'x86_max64': max, 'x86_umin64': lambda a, b: min(a, b, key=lambda v: v % WORD), 'x86_umax64': lambda a, b: max(a, b, key=lambda v: v % WORD),
          'choose_equal_same': lambda a, b: b, 'choose_equal_other': lambda a, b: a}
    with backend('both'):
        assert picks('x86_and', [1, 2], [1, 2]) is None is picks('x86_less', [1, 2], [1, 3])
        assert picks('x86_less', [1, 'n.5'], ['n.5', 1]) == ('x86_max64', 1)
        for box, given in product(('x86_equal', 'x86_less', 'x86_below'), ([1, 2], [2, 1])):
            rule, turned = picks(box, [1, 2], given)
            for a, b in ((3, 4), (4, 3), (-1, 4), (4, -1), (5, 5)):
                x, y = (b, a) if turned else (a, b)
                assert (x if run(box, a, b) else y) == of[rule](a, b), (box, given, rule)
        for box, c, alike in product(('x86_less', 'x86_below', 'x86_equal'), (0, 5, -5, 2**63 - 1, -2**63, 2**63, ('',)), (False, True)):
            fine = isinstance(c, int) and (0 if box == 'x86_below' else -2**63) <= c < 2**63 - 1
            assert turns(box, c, ('',), alike) == (box != 'x86_equal' and fine and not (alike and box == 'x86_less'))
            assert not turns(box, c, 7, alike)


def test_the_first_copy():
    with backend('both'):
        assert first_copy([(4, 1), (5, 0)]) == ('copy_comm', 1, [4]) and first_copy([(4, 0), (5, 1), (6, 0)]) == ('copy_comm', 1, [5])
        assert first_copy([(4, 0), (5, 0)]) == ('copy_assoc', 0, [4, 5])
