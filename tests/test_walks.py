"""compiler/walks.chyp: what comes next with choices and with memory, and what a value is made of.

The diagrams here are made at random, and each answer is checked against what the diagram does. Both languages run and must agree.
"""
from random import Random

from byssus import backend
from byssus.backed import as_list, items
from byssus.x86 import walks
from byssus.x86.places import goes_up, surely_apart
from edges import BEYOND, FEW, HIGH, LOW

WORD = 2**64


def signed(n):
    return (n - LOW) % WORD + LOW


class Drawing:
    """A diagram as walks.py wants it."""

    def __init__(self, random):
        self.random, self.boxes, self.makers, self.wires, self.true, self.last = random, {}, {}, 0, {}, 100

    def wire(self, true=None):
        self.wires += 1
        self.true[self.wires] = true          # what is on it: a number, or for a memory the wire before any copying
        return self.wires

    def box(self, name, *inputs, outs=1):
        self.last += 7
        e = self.last
        found = [self.wire() for _ in range(outs)]
        self.boxes[e] = (name if isinstance(name, tuple) else (name, 0)), (as_list(inputs), outs)
        self.makers |= {v: (e, k) for k, v in enumerate(found)}
        return found

    def give(self, name, true, *inputs):
        [v] = self.box(name, *inputs)
        self.true[v] = true
        return v

    def number(self, n):
        return self.give(('known', (f'n{n}'.replace('-', 'm'), (0, n))), n)

    def copies(self, v, n):
        """n copies of a wire, from copy boxes in some order. Their order is not that of the outputs."""
        ends = [v]
        while len(ends) < n:
            w = ends.pop(self.random.randrange(len(ends)))
            ends += self.box('copy', w, outs=2)
            for x in ends[-2:]:
                self.true[x] = self.true[w]
        self.random.shuffle(ends)
        return ends

    def tables(self):
        return as_list(sorted(self.boxes.items())), as_list(sorted((v, self.makers.get(v, 0)) for v in range(1, self.wires + 1)))

    def named(self, *names):
        return as_list(e for e in sorted(self.boxes) if self.boxes[e][0][0] in names)

    def inputs(self, e):
        return items(self.boxes[e][1][0])

    def made(self, v):
        """The box that makes a wire, before any copying."""
        while v in self.makers and self.boxes[self.makers[v][0]][0][0] == 'copy':
            v = self.inputs(self.makers[v][0])[0]
        return v, self.makers.get(v, (0, 0))[0]

    # --- the steps that only move copies
    def step(self, rule, back, boxes):
        top = boxes[0]
        outs = {self.makers[v]: v for v in self.makers}
        if rule == 'copy_comm':
            assert back and len(boxes) == 1
            self.makers[outs[top, 0]], self.makers[outs[top, 1]] = (top, 1), (top, 0)
            return
        inner = boxes[1]                      # copy ; (copy * id) is copy ; (id * copy)
        middle = self.inputs(inner)[0]
        assert rule == 'copy_assoc' and middle == outs[top, back]
        ends = [outs[top, 0], outs[inner, 0], outs[inner, 1]] if back else [outs[inner, 0], outs[inner, 1], outs[top, 1]]
        places = [(inner, 0), (inner, 1), (top, 1), (top, 0)] if back else [(top, 0), (inner, 0), (inner, 1), (top, 1)]
        self.makers |= dict(zip([*ends, middle], places))

    def twice(self, e, top):
        """This box once for each end of the copy box below it."""
        name, (inputs, _) = self.boxes.pop(e)
        ends = sorted((k, v) for v, (f, k) in self.makers.items() if f == top)
        [one] = items(self.boxes.pop(top)[1][0])
        assert self.makers.pop(one)[0] == e
        copied = [self.box('copy', v, outs=2) for v in items(inputs)]
        for v, two in zip(items(inputs), copied):
            self.true |= dict.fromkeys(two, self.true[v])
        for k, v in ends:
            [w] = self.box(name, *(two[k] for two in copied))
            self.makers[v] = self.makers.pop(w)


# ------------------------------------------------------------ what a value is made of
SHOWN = {'add64': 2, 'min64': 2, 'sar64': 2, 'choose': 3, 'low64': 1, 'load': 2, 'zero8': 1, 'below': 2, 'rem': 2}


def test_what_a_value_is_made_of():
    random, limits, shares = Random(1), 0, 0

    def grow(d, deep):
        """A wire, and the tree that should be found for it with room for every box."""
        kind = random.random()
        if deep == 0 or kind < .15:
            return (d.wire(), 0) if kind < .1 else (d.give('neg64', None, d.wire()), 0)
        if kind < .35:
            n = random.choice([5, *FEW, *BEYOND])
            v = d.number(n)
            return v, (d.makers[v][0], 0) if LOW <= n <= HIGH else 0
        name = random.choice(list(SHOWN))
        below = [grow(d, deep - 1) for _ in range(SHOWN[name])]
        [v] = d.box((name, 4) if name == 'load' else name, *(random.choice(d.copies(w, random.choice([1, 1, 1, 2, 3]))) for w, _ in below))
        trees = [t for _, t in below]
        if name in ('load', 'zero8', 'below') or name == 'low64' and not trees[0]:
            trees = [0] * len(trees)
        if name == 'choose':
            trees[0] = 0                      # the test says nothing about its size
        return v, (d.makers[v][0], as_list(trees))

    def looked_at(d, v):
        """How many boxes are looked at for this value, those that say nothing included."""
        _, e = d.made(v)
        name = d.boxes[e][0][0] if e else ''
        more = {'low64': 1, 'add64': 2, 'min64': 2, 'sar64': 2, 'rem': 2}.get(name, 0)
        return 1 + sum(looked_at(d, w) for w in (d.inputs(e)[1:] if name == 'choose' else d.inputs(e)[:more] if e else []))

    def first_shared(d, e, trees):
        for v, t in zip(d.inputs(e), trees):
            if t:
                if d.made(v)[0] != v:
                    return t[0]
                if x := first_shared(d, t[0], items(t[1])):
                    return x
        return None
    with backend('both'):
        for _ in range(400):
            d = Drawing(random)
            v, tree = grow(d, random.randint(1, 4))
            most = random.choice([3, 8, 40])
            fits = looked_at(d, v) <= most
            limits += not fits
            assert walks.expr(v, most, *d.tables()) == (tree if fits else 0)
            if tree and fits:
                found, want = walks.again(tree[0], tree[1], *d.tables()), first_shared(d, tree[0], items(tree[1]))
                assert bool(found) == bool(want)
                if found:
                    shares += 1
                    what, (e, (top, rest)) = found
                    assert (what, e, rest) == ('dup', want, (want, 0)) and d.boxes[top][0][0] == 'copy' and d.makers[d.inputs(top)[0]][0] == want
    assert limits > 20 and shares > 50


# ------------------------------------------------------------ choices
TESTS = {'less': lambda a, b: signed(a) < signed(b), 'below': lambda a, b: a % WORD < b % WORD, 'equal': lambda a, b: a % WORD == b % WORD}
PICKS = {('less', 0): lambda a, b: min(signed(a), signed(b)), ('less', 1): lambda a, b: max(signed(a), signed(b)),
         ('below', 0): lambda a, b: min(a % WORD, b % WORD), ('below', 1): lambda a, b: max(a % WORD, b % WORD),
         ('equal', 0): lambda a, b: b, ('equal', 1): lambda a, b: a}


def choosing(d, random):
    """A few choices and tests of a few values, each with what is on it."""
    pool = [d.copies(d.wire(random.choice([-3, 0, 5, 6, 2**63 - 1])), 12) for _ in range(2)]
    tests, made = [], []

    def value(like=None):
        """One more copy of any value, or of this one."""
        if like is None:
            like = random.choice([0, 5, -3, -1, 2**63 - 1]) if random.random() < .25 else random.choice(pool)
        if isinstance(like, list) and not like:
            like = d.copies(d.wire(6), 3)
            pool.append(like)
        return like, d.number(like) if isinstance(like, int) else like.pop()

    def test(name, one, two):
        (p, a), (q, b) = value(one), value(two)
        for _ in range(random.choice([0, 0, 0, 0, 1])):
            a = d.give('low64', d.true[a], a)
        made.append((name, p, q))
        t = d.give(name, int(TESTS[name](d.true[a], d.true[b])), a, b)
        tests.extend((made[-1], w) for w in d.copies(t, random.choice([1, 1, 2, 3])))
    for _ in range(random.randint(2, 5)):
        kind = random.random()
        if made and kind < .35:
            test(*random.choice(made))
        elif not tests or kind < .45:
            test(random.choice(list(TESTS)), None, None)
        elif len(tests) > 1 and kind < .55:
            (_, a), (_, b) = [tests.pop(random.randrange(len(tests))) for _ in range(2)]
            d.give('and', d.true[a] & d.true[b], a, b)
        else:
            (about, t) = tests.pop(random.randrange(len(tests)))
            one, two = random.choice([about[1:], about[:0:-1], (None, None), (None, None)])
            a, b = value(one)[1], value(two)[1]
            pool.append(d.copies(d.give('choose', d.true[a] if d.true[t] else d.true[b], t, a, b), random.choice([1, 1, 2])))


def test_what_comes_next_with_choices():
    random, seen = Random(2), {}
    with backend('both'):
        for _ in range(1600):
            d = Drawing(random)
            choosing(d, random)
            alike = lambda v, w: (lambda x, y: x[0] == y[0] or d.boxes.get(x[1], [0])[0] == d.boxes.get(y[1], [1])[0] != 0 and d.boxes[x[1]][0][0] == 'known')(d.made(v), d.made(w))
            widening = random.randint(0, 1)
            while True:
                found = walks.choice(d.named('choose', 'and'), widening, *d.tables())
                if not found or found[0] not in ('step', 'dup'):
                    break                     # only copies moved, which has an end
                what, x = found
                seen[what] = seen.get(what, 0) + 1
                if what == 'step':
                    assert all(d.boxes[e][0][0] == 'copy' for e in items(x[1][1]))
                    d.step(x[0], x[1][0], items(x[1][1]))
                else:
                    e, (top, (same, rest)) = x
                    assert same == e and rest == 0 and d.makers[d.inputs(top)[0]][0] == e
                    d.twice(e, top)
            chosen = d.named('choose')
            if not found:
                seen['nothing'] = seen.get('nothing', 0) + 1
                for e in items(chosen):
                    test, a, b = d.inputs(e)
                    assert not alike(a, b)
                    for v in (a, b):
                        f = d.made(v)[1]
                        assert not f or d.boxes[f][0][0] != 'choose' or not alike(d.inputs(f)[0], test)
                continue
            what, x = found
            seen[what] = seen.get(what, 0) + 1
            value = lambda e: next(d.true[v] for v, (f, _) in d.makers.items() if f == e)
            if what == 'turn':
                e, c = x
                name, (a, b) = d.boxes[e][0][0], d.inputs(e)
                assert d.true[a] == c and value(e) == int(not TESTS[name](d.true[b], c + 1)) and d.boxes[d.makers[a][0]][0][0] == 'known'
            elif what == 'number':
                assert any(alike(*d.inputs(e)[1:]) and d.boxes[d.made(d.inputs(e)[1])[1]][0][1][0] == x for e in items(chosen))
            elif what == 'same':
                e, (top, rest) = x
                a, b = d.inputs(e)[1:]
                assert rest == 0 and d.makers[a] == (top, 0) and d.makers[b] == (top, 1)
            elif what in ('then', 'else'):
                e, (f, rest) = x
                assert rest == 0 and d.makers[d.inputs(e)[1 if what == 'then' else 2]][0] == f
                top = d.makers[d.inputs(e)[0]]
                assert top[1] == 0 and d.makers[d.inputs(f)[0]] == (top[0], 1)
            elif what == 'once':
                e, (f, asked) = x
                assert e != f and d.boxes[e][0] == d.boxes[f][0] and value(e) == value(f)
                for v, w, ((kind, o), cut) in zip(d.inputs(e), d.inputs(f), items(asked)):
                    v, w = [d.inputs(d.made(x)[1])[0] if cut else x for x in (v, w)]
                    assert alike(v, w) and (d.boxes[d.made(v)[1]][0][1][0] == o if kind == 'known' else d.made(v)[0] == o)
            else:
                assert what == 'pick'
                f, (e, (turned, asked)) = x
                a, b = [d.true[v] for v in d.inputs(f)]
                assert d.makers[d.inputs(e)[0]][0] == f and len(items(asked)) == 2
                assert PICKS[d.boxes[f][0][0], turned](a, b) % WORD == value(e) % WORD
    assert min(seen.get(k, 0) for k in ('nothing', 'step', 'dup', 'turn', 'number', 'same', 'then', 'else', 'once', 'pick')) > 2, seen


def test_rare_choices():
    def answer(widening=0):
        return walks.choice(d.named('choose', 'and'), widening, *d.tables())
    with backend('both'):
        # two tests of a value that is cut: first the cuts are done in one box, then the tests
        d = Drawing(Random(0))
        x, y = d.copies(d.wire(), 2), d.copies(d.wire(), 2)
        cuts = [d.box('zero8', v)[0] for v in x]
        d.box('and', *(d.box('less', a, b)[0] for a, b in zip(cuts, y)))
        what, (e, (f, asked)) = answer()
        assert what == 'once' and [d.boxes[k][0][0] for k in (e, f)] == ['zero8'] * 2 and items(asked) == [(('wire', 1), 0)]
        # two tests of a value that is made signed for each: both are cut
        d = Drawing(Random(1))
        x = d.copies(d.wire(), 2)
        x.sort(key=lambda v: d.makers[v][1])
        d.box('and', *(d.box('less', d.box('low64', v)[0], d.number(5))[0] for v in x))
        what, (e, (f, asked)) = answer()
        assert what == 'once' and items(asked) == [(('wire', 1), 1), (('known', 'n5'), 0)]
        # one test taken twice is no reason to make it twice
        d = Drawing(Random(2))
        d.box('and', *d.copies(d.box('less', d.wire(), d.wire())[0], 2))
        assert answer() == 0
        # two results of one box are not two boxes that give the same
        d = Drawing(Random(2))
        d.box('and', *d.box('mul', d.wire(), d.wire(), outs=2))
        assert answer() == 0
        # 5 < x stays if it makes the larger one of two, below the same is turned
        for name, other in (('less', 5), ('less', 7), ('below', 5)):
            for ways in (0, 1):
                d = Drawing(Random(3))
                x = d.copies(d.wire(), 2)
                given = [x[1], d.number(other)]
                d.box('choose', d.box(name, d.number(5), x[0])[0], *(given[::-1] if ways else given))
                assert (answer()[0] == 'turn') == ((name, other) != ('less', 5))
        # what `and` gives is a test, but not one that says which is the smaller one
        d = Drawing(Random(4))
        x, y = d.copies(d.wire(), 2), d.copies(d.wire(), 2)
        d.box('choose', d.box('and', x[0], y[0])[0], x[1], y[1])
        assert answer() == 0


# ------------------------------------------------------------ memory
SAID = [([1, 2], 32)]


def address(d, random):
    """(a wire, (pointer, distance) if it is known, how far it is away from the stack if that is all that is known)"""
    kind = random.random()
    if kind < .7:
        p, x = random.choice([(0, -8), (0, -12), (0, -16), (0, -4), (1, 0), (1, 8), (2, 28)])
        return d.give(('known', (f'at{p}x{-x}', (p, x))), None), (p, x), None
    if kind < .8:
        return d.wire(), None, None
    [v] = d.box('apart', d.wire())
    if kind < .87:
        return v, None, 0
    far = random.choice([8, -8, 2**62])
    return d.box('add64', v, d.number(far))[0], None, far if 0 <= far < 2**62 else None


class Stack(Drawing):
    """Stores one after the other, and loads that look at the memory between them."""

    def __init__(self, random):
        super().__init__(random)
        self.stores, self.loads, m = {}, {}, self.wire()
        for _ in range(random.randint(1, 5)):
            v, at, _ = address(self, random)
            size = random.choice([4, 8])
            below = m
            [m] = self.box(('store', size), self.wire(), v, m)
            e = self.makers[m][0]
            self.stores[e] = (at, size) if at else None
            ends = self.copies(m, random.choice([1, 1, 2, 3, 4]))
            m = ends.pop()
            for w in ends:
                v, at, far = address(self, random)
                size = random.choice([4, 8])
                self.box(('load', size), v, w)
                self.loads[max(self.boxes)] = at, far, size
            assert below

    def look(self, load):
        """What a load can do about the store that it looks at, wherever its copies are."""
        at, far, size = self.loads[load]
        store = self.stores[self.made(self.inputs(load)[1])[1]]
        if store is None:
            return None
        if far is not None:
            return 'past' if store[0][0] == 0 and store[0][1] + store[1] <= 0 else None
        if at is None:
            return None
        return 'here' if (at, size) == store else 'there' if surely_apart((at, size), store, SAID) else None

    def way(self, load):
        """The outputs of the copies above a load, from the top."""
        v, up = self.inputs(load)[1], []
        while v in self.makers and self.boxes[self.makers[v][0]][0][0] == 'copy':
            up.insert(0, self.makers[v])
            v = self.inputs(self.makers[v][0])[0]
        return up


def test_loads_that_look_at_a_store():
    random, seen = Random(3), {}
    said = as_list((as_list(p), n) for p, n in SAID)
    with backend('both'):
        for _ in range(900):
            d = Stack(random)
            edges, turn, found = d.named('load'), 0, {}
            while True:
                x, (edges, turn) = walks.load(edges, turn, said, *d.tables())
                if not x:
                    break
                found[x[1][0]] = x
            want, turns = {}, []
            for e in d.loads:
                way, what = d.way(e), d.look(e)
                if what and len(way) < 2:
                    copied = 1 + way[0][1] if way else 0
                    if what != 'past' and copied == 2:
                        turns.append(way[0][0])
                    else:
                        store = d.made(d.inputs(e)[1])[1]
                        want[e] = what, (e, (store, (d.loads[e][1], copied) if what == 'past' else copied))
            assert found == want and turn == ((turns[-1], 0) if turns else 0)
            for x in want.values():
                seen[x[0]] = seen.get(x[0], 0) + 1
            # a load under several copies: only the first one that could look past its store
            x, far = walks.lift(d.named('load'), said, *d.tables()), [e for e in d.loads if len(d.way(e)) > 1 and d.look(e)]
            assert bool(x) == bool(far)
            if x:
                e, way = far[0], d.way(far[0])
                assert (x[1][0], x[1][1][0]) == ('past', e) if d.look(e) == 'past' else x[1] == 0
                if x[0]:
                    seen['lift'] = seen.get('lift', 0) + 1
                    rule, (back, boxes) = x[0]
                    turned = next((f for f, k in way[:2] if k), None)
                    assert (rule, back, items(boxes)) == (('copy_comm', 1, [turned]) if turned else ('copy_assoc', 0, [f for f, _ in way[:2]]))
    assert min(seen[k] for k in ('past', 'here', 'there', 'lift')) > 20, seen


def test_stores_that_change_order_or_do_not_count():
    random, seen = Random(4), [0, 0]
    said = as_list((as_list(p), n) for p, n in SAID)
    with backend('both'):
        for _ in range(900):
            d = Stack(random)
            directly = {e: d.makers.get(d.inputs(e)[2], (None, 0))[0] for e in d.stores}
            directly = {e: f for e, f in directly.items() if f in d.stores}
            pairs = [(e, f) for e, f in sorted(directly.items()) if d.stores[e] and d.stores[f]
                     and goes_up(d.stores[e], d.stores[f]) and surely_apart(d.stores[e], d.stores[f], SAID)]
            assert walks.order(d.named('store'), said, *d.tables()) == (pairs[0] if pairs else 0)
            seen[0] += bool(pairs)
            want = []
            for e in sorted(d.stores):
                f, k = directly.get(e), 0
                while d.stores[e] and f and d.stores[f]:
                    if d.stores[e] == d.stores[f]:
                        want.append((e, k))
                        break
                    if not surely_apart(d.stores[e], d.stores[f], SAID):
                        break
                    f, k = directly.get(f), k + 1
            found, edges = [], d.named('store')
            while x := walks.hides(edges, said, *d.tables()):
                e, (k, edges) = x
                found.append((e, k))
            assert found == want
            seen[1] += len(want)
    assert min(seen) > 20, seen


def test_a_store_of_what_is_there_already():
    random, seen = Random(5), {}
    said = as_list((as_list(p), n) for p, n in SAID)
    with backend('both'):
        for _ in range(500):
            d = Drawing(random)
            place = random.choice([(0, -8), (1, 8)])
            def at(p):
                return d.give(('known', (f'at{p[0]}x{-p[1]}', p)), None)
            m, spoiled = d.wire(), False
            ways = d.copies(m, random.choice([2, 2, 3]))
            read, m = ways[:2]
            size = random.choice([8, 8, 8, 4])
            elsewhere = random.random()
            if elsewhere < .1:
                read = d.copies(d.wire(), 2)[0]                     # another memory
            [v] = d.box(('load', size), at(place if elsewhere < .9 else (0, -24)), read)
            load = d.makers[v][0]
            others, clean = [], random.random() < .3
            if clean:
                [m] = d.box('memory', m)
                clean = d.makers[m][0]
            for _ in range(random.choice([0, 0, 1, 2])):
                p, n = random.choice([(0, -16), (0, -12), (1, 16), (1, 0), (2, 0)]), random.choice([4, 8])
                [m] = d.box(('store', n), d.wire(), at(p), m)
                others.insert(0, d.makers[m][0])
                spoiled |= not surely_apart((place, 8), (p, n), SAID)
            values = d.copies(v, random.choice([1, 2, 3]))
            [m] = d.box(('store', 8), values[0], at(place), m)
            store = d.makers[m][0]
            found = walks.back(as_list([store]), said, *d.tables())
            if size != 8 or spoiled or elsewhere < .1 or elsewhere >= .9:
                assert found == 0
                continue
            what, x = found
            seen[what] = seen.get(what, 0) + 1
            if what == 'step':
                assert all(d.boxes[e][0][0] == 'copy' for e in items(x[1][1]))
            elif what == 'turn':
                assert d.boxes[x][0][0] == 'copy' and d.makers[values[0]] == (x, 1)
            elif what == 'swap':
                assert x == (store, others[0])
            else:
                copied, (cleaned, edges) = x
                assert what == 'back' and not others and copied == (len(values) > 1) and cleaned == bool(clean)
                assert items(edges) == [load, store, *([clean] if clean else [])]
                assert d.makers[read][0] == d.makers[d.inputs(clean or store)[0 if clean else 2]][0]
    assert min(seen.get(k, 0) for k in ('step', 'turn', 'swap', 'back')) > 10, seen
