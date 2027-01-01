"""What a compiled function still needs, and who frees what: x86/holding.py and prelude/compiler/holding.chyp."""
from collections import Counter
from random import Random

import pytest

from byssus.backed import as_list, backend, items
from byssus.x86 import holding
from byssus.x86.moves import SPANS, span
from edges import TOP



def both(fn, *args):
    with backend('both'):
        return fn(*args)


def value(n):
    return 'v', n


class Counts:
    """Runs a plan, and counts the users of each value that is in memory."""

    def __init__(self, whole):
        self.count = Counter()
        self.whole = whole                       # value -> the ones that it was found in

    def there(self, v):
        """It is there as long as somebody holds it, or what it was found in."""
        return self.count[v] > 0 or any(self.there(w) for w in self.whole.get(v, ()))

    def change(self, what, v):
        assert self.there(v), f'{what} {v}, which is gone'
        self.count[v] += {'keep': 1, 'drop': -1}[what]
        assert self.count[v] >= 0


def pieces_with_rows(r):
    """Rows that come in or are made, places in them, and calls that hand rows on. A value that is a row is held by its number."""
    given = list(range(1, r.randint(1, 4) + 1))
    rows, inside = [v for v in given if r.random() < .8], {}
    have, steps, n = list(given), [], 10
    for _ in range(r.randint(0, 9)):
        uses = r.sample(have, r.randint(0, min(3, len(have))))
        known = [v for v in rows + [m for s in steps for m in s[1][1][1][1]] if v in uses]
        if r.random() < .4:                      # a call: it may take rows, and give new ones
            takes = [v for v in known for _ in range(r.choice([0, 1, 1, 2]))]
            made = [n] if r.random() < .6 else []
            steps.append((made, (uses, (1, (takes, [m for m in made if r.random() < .7])))))
        else:                                    # a place in what it uses
            made = [n]
            inside[n] = uses
            steps.append((made, (uses, (0, ([], [])))))
        have += made
        n += 1
    every = [*rows, *(m for s in steps for m in s[1][1][1][1])]
    ways = [[r.choice(every) for _ in range(r.randint(0, 3))] if every else [] for _ in range(r.randint(1, 2))]
    ends = list({*r.sample(have, r.randint(0, min(2, len(have)))), *(v for w in ways for v in w)})
    return given, rows, steps, ways, ends, inside


@pytest.mark.parametrize('part', range(3))
def test_every_row_is_freed_once(part):
    freed = 0
    for seed in range(part * 200, part * 200 + 200):
        given, rows, steps, ways, ends, inside = pieces_with_rows(Random(seed))
        plan = both(holding.rows_settled, as_list(given), as_list(rows),
                    as_list((as_list(made), (as_list(uses), (new, (as_list(takes), as_list(makes))))) for made, (uses, (new, (takes, makes))) in steps),
                    as_list(map(as_list, ways)), as_list(ends))
        mine = {*rows, *(m for s in steps for m in s[1][1][1][1])}
        c = Counts(inside)
        c.count.update(rows)
        done = []

        def rows_of(v):
            return {v} & mine | {m for u in inside.get(v, ()) for m in rows_of(u)}
        for what, x in items(plan):
            if what != 'step':
                c.change(what, x)
                continue
            made, (uses, (_, (takes, makes))) = steps[x]
            assert all(c.count[m] > 0 for v in uses for m in rows_of(v)), seed
            for v in takes:
                c.count[v] -= 1
                assert c.count[v] >= 0
            if takes:                            # the function that got them may free them, but not under another number that it gets
                assert all(c.count[m] > 0 for v in uses for m in rows_of(v) - {v}), seed
            c.count.update(makes)
            done.append(x)
        assert done == list(range(len(steps)))
        most = {v: max(w.count(v) for w in ways) for v in mine}
        # what the end hands on, and nothing else. A row that the end only looks into is never freed: nothing comes after it that could do it
        late = {m for v in ends for m in rows_of(v)}
        assert all(c.count[v] == most[v] or v in late and c.count[v] == most[v] + 1 for v in mine), (seed, c.count, most)
        freed += any(v not in late and not most[v] for v in mine)
    assert freed > 50


def pieces_with_pairs(r):
    """Pairs that come in or are made, the parts that are found in them, and calls that hand them on."""
    given = list(range(1, r.randint(1, 3) + 1))
    pairs = {v: (('n', 1), ((), (1, 0))) for v in given if r.random() < .8}
    steps, n = [], 10
    for _ in range(r.randint(0, 9)):
        known = list(pairs)
        if known and r.random() < .5:            # look into one: its first part, its second, or both
            whole = r.choice(known)
            parts = r.choice([(1,), (2,), (1, 2)])
            made = list(range(n, n + len(parts)))
            pairs |= {m: (('n', 1), ((whole,), (0, p))) for m, p in zip(made, parts)}
            steps.append((made, ([whole], [])))
        else:
            hands = [v for v in r.choices(known, k=r.randint(0, 3))] if known else []
            made = [n]
            if r.random() < .7:
                pairs[n] = ('n', 1), ((), (1, 0))
            steps.append((made, (list({*hands, *(r.choices(known, k=1) if known and r.random() < .3 else [])}), hands)))
        n += len(made)
    known = list(pairs)
    ways = [[r.choice(known) for _ in range(r.randint(0, 3))] if known else [] for _ in range(r.randint(1, 2))]
    return given, pairs, steps, ways, r.sample(known, min(len(known), r.randint(0, 1)))


@pytest.mark.parametrize('part', range(3))
def test_every_pair_is_freed_once(part):
    opened = Counter()
    for seed in range(part * 250, part * 250 + 250):
        given, pairs, steps, ways, tested = pieces_with_pairs(Random(seed))

        def handed(vs):
            return as_list((('n', 1), value(v)) for v in vs)
        before, ends = both(holding.settled, as_list(given), as_list((as_list(made), (as_list(uses), handed(hands))) for made, (uses, hands) in steps),
                            as_list(map(handed, ways)), as_list(tested),
                            as_list((v, (kind, (as_list(wholes), said))) for v, (kind, (wholes, said)) in pairs.items()))
        c = Counts({v: list(wholes) for v, (_, (wholes, _)) in pairs.items()})
        own = {v for v, (_, (_, (owned, _))) in pairs.items() if owned}
        c.count.update(own & set(given))

        def do(what, x):
            if what == 'open':                   # the parts move out of it, and the rest of it is dropped
                which, v = x
                opened[which] += 1
                c.count[v] -= 1
                assert c.count[v] == 0
                for part in {1: (1,), 2: (2,), 3: (1, 2)}[which]:
                    m = [m for m, (_, said) in pairs.items() if said == ((v,), (0, part)) and any(m in vs for vs in [*(s[1][1] for s in steps), *ways])][-1]
                    c.whole[m] = []              # if the same part was found twice, only one of them is used later
                    c.count[m] += 1
            else:
                assert x[0] == ('n', 1)
                c.change(what, x[1][1])

        def hand_on(vs):
            for v in vs:
                c.count[v] -= 1
                assert c.count[v] >= 0, (seed, v)
        born = set(given)
        for what, x in items(before):
            if what != 'step':
                do(what, x)
                continue
            made, (uses, hands) = steps[x]
            assert all(c.there(v) for v in uses if v in pairs), seed
            hand_on(hands)
            born.update(made)
            c.count.update(own & set(made))
        at_end = Counter(c.count)
        assert all(c.there(v) for v in tested)
        for way, plan in zip(ways, items(ends)):
            c.count = Counter(at_end)
            for what, x in items(plan):
                do(what, x)
            hand_on(way)
            assert not +c.count, (seed, c.count)      # nothing is left, on either way
    assert len(opened) == 3


def test_what_is_needed():
    # 1 is only handed round the loop, 2 is given back, and 3 makes what is given back
    loop = as_list([1, 2, 3]), (as_list([(as_list([4]), (as_list([value(2), value(3)]), 0)), (as_list([5]), (as_list([value(1), ('n', 1)]), 0))]),
                                (as_list([(1, as_list([value(5), value(4), value(3)])), (0, as_list([value(2)]))]), (0, 0)))
    assert sorted(items(both(holding.needed, as_list([loop]), 0))) == [2, 3, 4]
    # a call that has to run although nobody uses its result
    running = as_list([1, 2]), (as_list([(as_list([3]), (as_list([value(1)]), 1)), (0, (as_list([value(2)]), 1))]), (as_list([(0, as_list([('n', 0)]))]), (0, 0)))
    assert sorted(items(both(holding.needed, as_list([running]), 0))) == [1, 2, 3]


def test_only_a_test_shows_that_a_number_is_not_the_greatest():
    """The second piece gets i on the way where i < n, and adds 1 to it. The first piece may get any number."""
    first = as_list([1, 2]), (as_list([(2, as_list([value(1), value(2)])), (3, as_list([value(1)]))]), (1, 2))
    second = as_list([1, 2]), (as_list([(1, as_list([value(5), value(2)]))]), (0, 0))
    third = as_list([6]), (0, (0, 0))
    less, more = both(holding.limits, as_list([first, second, third]), 1, 64)
    assert [items(x) for x in items(less)] == [[], [1], []] and [items(x) for x in items(more)] == [[], [2], []]
    # a constant that comes in counts too, unless it is the last number itself
    for n, known in ((5, [1]), (TOP - 1, [])):
        start = 0, (as_list([(2, as_list([('n', n)]))]), (0, 0))
        assert items(both(holding.limits, as_list([start, (as_list([1]), (0, (0, 0)))]), 1, 64)[0]) == [0, as_list(known)]
    add, one = as_list([(as_list([5]), (4, as_list([('n', 1), value(1)])))]), ('n', 1)
    assert both(holding.fits, 4, one, value(1), add, as_list([1]), 0, 64) == 1 == both(holding.fits, 4, value(1), one, add, as_list([1]), 0, 64)
    for box, source, to, less in ((4, ('n', 2), value(1), [1]), (4, one, value(5), [1]), (5, one, value(1), [1]), (5, value(1), one, [1])):
        assert both(holding.fits, box, source, to, add, as_list(less), 0, 64) == 0


def test_spans():
    """No number of these operands gives something outside, and the ends of the range are not forgotten."""
    r = Random(3)
    does = {'x86.andq': lambda a, b: b & a, 'x86.orq': lambda a, b: b | a, 'x86.xorq': lambda a, b: b ^ a, 'x86.addq': lambda a, b: b + a, 'x86.subq': lambda a, b: b - a}
    near = [0, 1, 7, 8, 255, TOP - 1, -TOP, -1, -9, TOP // 2]
    for _ in range(1500):
        box = r.choice(sorted(does))
        spans = [tuple(sorted((r.choice(near), r.choice(near)))) for _ in range(2)]
        found = both(span, box, *spans)
        got = [does[box](*(r.choice([a, b, r.randint(a, b)]) for a, b in spans)) for _ in range(6)]
        if found:
            assert -TOP <= found[0] and found[1] < TOP and all(found[0] <= n <= found[1] for n in got)
    assert both(span, 'x86.addq', (0, TOP - 1), (0, 1)) is None and both(span, 'x86.addq', (0, TOP - 2), (0, 1)) == (0, TOP - 1)
    assert both(span, 'x86.andq', None, (0, 7)) == (0, 7) and both(span, 'x86.movsbq', None) == (-128, 127) and SPANS['x86.movslq'] == 32
