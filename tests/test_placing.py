"""The registers of an optimized function: x86/placing.py and prelude/compiler/placing.chyp. Random programs are followed twice, as they
are given and line by line in registers. What an operation answers is only a name for "this operation, on these values", so the two agree only
if every value, every flag and every place in memory is where the next line looks for it."""
from collections import Counter
from itertools import product
from random import Random

from byssus.backed import as_list, backend, items
from byssus.x86.placing import moves, written

SMALL = 2**31
MOST = 25                                        # rounds of loops


# ------------------------------------------------------------ programs
class Maker:
    def __init__(self, r):
        self.r, self.count, self.number, self.tests = r, 0, 0, 0
        self.ops = {}                            # what the lines name -> (kind, rest)
        self.compares = {}
        self.branches = {}
        self.fused = {}
        self.loops = {}

    def new(self):
        self.count += 1
        return self.count

    def value(self, have, constants=.25):
        r = self.r
        return ('n', r.choice([0, 1, 7, -5, SMALL - 1, SMALL, -SMALL, 2**40])) if not have or r.random() < constants else ('v', r.choice(have))

    def compare(self, have):
        a, b, mode = self.value(have, .1), self.value(have), self.r.choice([0, 0, 1, 2])
        c = len(self.compares), (mode, (a, ('n', 0) if mode == 1 else b))
        self.compares[c[0]] = c
        return c

    def op(self, have):
        r = self.r
        kind = r.choice(['big', 'two', 'two', 'two', 'two', 'shift', 'load', 'store', 'part', 'pick', 'pickby', 'flag', 'carry', 'mul', 'div', 'times', 'neg',
                         'count', 'andn', 'over', 'swap'])
        a, b, c = self.value(have, .1), self.value(have), self.value(have)
        some = ('v', r.choice(have)) if have else a
        place = ('m', (('v', r.choice(have)), ('n', 8 * r.randint(-1, 3)))) if have else a
        widen = as_list(r.choice([[], [], [2], [0, 2]]))
        if kind == 'big':
            args, rest = [('n', 2**40 + r.randint(0, 9))], 0
        elif kind == 'two':
            total = r.random() < .4
            turns = total or r.random() < .3
            address = int(not items(widen) and (total or r.random() < .2))
            rest = int(turns), (address, (int(not turns), (int(total), (r.choice([0, 1]), widen))))
            args = [some, r.choice([b, b, place])]
        elif kind == 'shift':
            args, rest = [some], (int(widen == 0 and r.random() < .6), (r.randint(0, 1), widen))
        elif kind == 'load':
            args, rest = [place], (2, r.randint(0, 1))
        elif kind == 'store':
            args, rest = [c, place], r.choice([0, 2])
        elif kind == 'part':
            args, rest = [some], r.choice([0, 2])
        elif kind == 'pick':
            args, rest = [a, b], self.compare(have)
        elif kind == 'pickby':
            args, rest = [some, a, b], 0
        elif kind == 'flag':
            args, rest = [], self.compare(have)
        elif kind == 'carry':
            how = r.choice([1, 2, 3])
            args, rest = [a, b], (how, ('from', self.compare(have)) if r.random() < .5 else ('bit', some))
            if r.random() < .1:
                args, rest = [('n', 0), ('n', 0)], (0, rest[1])
        elif kind in ('mul', 'div'):
            args, rest = r.choice([[some, b], [b, some]]) if kind == 'mul' else [some, b], r.choice([1, 3])
        else:
            args, rest = {'times': [some], 'neg': [a], 'count': [a], 'andn': [a, b], 'over': [a, some], 'swap': [a]}[kind], widen if kind in ('count', 'over', 'swap') else 0
        needs_value = kind in ('two', 'shift', 'load', 'store', 'part', 'pickby', 'mul', 'div', 'times', 'neg', 'count', 'andn', 'over', 'swap', 'carry')
        if needs_value and not have:
            return self.op(have)
        i = len(self.ops) + 1
        self.ops[i] = kind, rest
        return [i, kind, args, rest, 0 if kind == 'store' else self.new()]

    def block(self, have, depth, size):
        """(operations, end), with what is needed before it."""
        r = self.r
        ops = []
        for _ in range(r.randint(0, size)):
            o = self.op(have)
            ops.append(o)
            if o[4]:
                have = [*have, o[4]]
            if o[1] == 'mul' and o[3] == 3 and r.random() < .6:       # both halves of a product
                ops.append([len(self.ops) + 1, 'low', [('v', o[4])], 0, self.new()])
                self.ops[ops[-1][0]] = 'low', 0
                have = [*have, ops[-1][4]]
        what = r.random()
        fuse = 0
        if depth and what < .6:
            c = self.compare(have)
            if ops and ops[-1][1] == 'two' and ops[-1][3][0] and not ops[-1][3][1][1][1][1][1] and r.random() < .8:
                c = c[0], (1, (('v', ops[-1][4]), ('n', 0)))         # whether the number that was just made is 0
                self.compares[c[0]] = c
            yes, no = [self.block(have, depth - 1, size // 2) for _ in range(2)]
            i = len(self.branches) + 1
            both = needs(yes) | needs(no)
            self.branches[i] = c
            if c[1][0] == 1 and ops and ops[-1][1] == 'two' and c[1][1][0] == ('v', ops[-1][4]) and ops[-1][4] not in both and ops[-1][3][0] and not ops[-1][3][1][1][1][1][1]:
                fuse = ops[-1][4], ops[-1][0]
                self.fused[i] = ops[-1][0]
            return ops, ('asks', i, c, yes, no, fuse)
        if self.loops and what < .9:
            loop = r.choice(list(self.loops))
            return ops, ('goes', loop, [self.value(have, .15) for _ in self.loops[loop][0]])
        return ops, ('gives', self.value(have) if r.random() < .9 else 0)


def values(l):
    return {v if k == 'v' else v[0][1] for k, v in l if k != 'n'}


def of(c):
    return values(c[1][1])


def used(op):
    _, kind, args, rest, _ = op
    more = of(rest) if kind in ('pick', 'flag') else (of(rest[1][1]) if rest[1][0] == 'from' else values([rest[1][1]])) if kind == 'carry' else set()
    return values(args) | more


def ending(end):
    if end[0] == 'gives':
        return values([end[1]]) if end[1] else set()
    return values(end[2]) if end[0] == 'goes' else of(end[2]) | needs(end[3]) | needs(end[4])


def steps(b):
    """The operations whose answer is used, with what is needed before and after each."""
    after, out = ending(b[1]), []
    for o in reversed(b[0]):
        if o[4] in after or o[1] == 'store':
            before = (after - {o[4]}) | used(o)
            out.append((o, before, after))
            after = before
    return out[::-1], after


def needs(b):
    return steps(b)[1]


def data(b):
    """The block as `written` takes it."""
    ops = as_list((i, (kind, ((as_list(args), rest), ((out, 0) if out else 0, (as_list(sorted(used((i, kind, args, rest, out)))), (as_list(sorted(now)), as_list(sorted(later)))))))) for (i, kind, args, rest, out), now, later in steps(b)[0])
    end = b[1]
    if end[0] == 'gives':
        return ops, end
    if end[0] == 'goes':
        return ops, ('goes', (end[1], as_list(end[2])))
    _, i, c, yes, no, fuse = end
    if not steps(b)[0] or steps(b)[0][-1][0][4] != (fuse and fuse[0]):
        fuse = 0
    ways, early = [], []
    for arm, other in ((yes, no), (no, yes)):
        ways.append(0)
        if arm[1][0] == 'goes' and not steps(arm)[0]:
            ways[-1] = arm[1][1], (as_list(arm[1][2]), 0)
            early.append((arm[1][1], (as_list(arm[1][2]), as_list(sorted((of(c) | needs(other)) - values(arm[1][2]))))))
    return ops, ('asks', (i, (c, (data(yes), (data(no), (as_list(sorted(ending(end))), (as_list(early), (
        fuse, (ways[0], (ways[1], as_list(sorted(needs(yes) | needs(no)))))))))))))


def program(r):
    m = Maker(r)
    for k in range(1, r.randint(0, 2) + 1):
        m.loops[k] = [m.new() for _ in range(r.randint(1, 4))], None
    size = r.choice([3, 6, 10])
    loops = {k: (inputs, m.block(inputs, 2, size)) for k, (inputs, _) in m.loops.items()}
    inputs = [m.new() for _ in range(r.randint(1, 6))]
    return m, inputs, m.block(inputs, 2, size), loops


# ------------------------------------------------------------ what it does
def name(*x):
    return hash(x)


def pair(turns, a, b):
    return tuple(sorted((a, b))) if turns else (a, b)


def answer(m, i, xs, bit=None):
    """The number that operation i makes of these."""
    kind, rest = m.ops[i]
    turns = kind == 'mul' or kind == 'two' and rest[0] or kind == 'carry' and rest[0] == 1
    return name(i, *(pair(turns, *xs) if len(xs) == 2 else xs), bit)


def widened(i, l, x):
    for n, _ in enumerate(items(l), 1):
        x = name('widen', i, n, x)
    return x


def as_given(m, inputs, main, loops, r):
    """What it stores, the tests that it takes and what it gives."""
    at, seen, stores, tests = {v: name('in', k) for k, v in enumerate(inputs)}, [], 0, 0

    def val(o):
        return name('n', o[1]) if o[0] == 'n' else at[o[1]] if o[0] == 'v' else name('memory', at[o[1][0][1]], o[1][1][1], stores)

    def asked(c):
        return name('test', c[0], *pair(c[1][0] == 2, *map(val, c[1][1])))
    b, low = main, 0
    while True:
        for (i, kind, args, rest, out), _, _ in steps(b)[0]:
            xs = [val(o) for o in args]
            if kind == 'store':
                seen.append(('store', i, xs[0], at[args[1][1][0][1]], args[1][1][1][1]))
                stores += 1
            elif kind == 'big' or kind == 'load' and rest[1]:
                at[out] = xs[0]
            elif kind == 'low':
                at[out] = low
            elif kind in ('mul', 'div'):
                x = answer(m, i, xs)
                at[out], low = name(rest, x), name(1, x)
            elif kind == 'pick':
                at[out] = name('choose', asked(rest), *xs) if xs[0] != xs[1] else xs[0]
            elif kind == 'pickby':
                at[out] = name('choose', name('not 0', xs[0]), *xs[1:]) if xs[1] != xs[2] else xs[1]
            elif kind == 'flag':
                at[out] = name('says', i, asked(rest))
            elif kind == 'carry':
                bit = asked(rest[1][1]) if rest[1][0] == 'from' else name('bit', val(rest[1][1]))
                at[out] = name('says', i, name('flags of', answer(m, i, xs, bit))) if rest[0] == 2 else answer(m, i, xs, bit)
                if rest[0] == 0:
                    at[out] = name('zeros', i, bit)
            else:
                widen = rest[1][1][1][1][1] if kind == 'two' else rest[1][1] if kind == 'shift' else rest if kind in ('count', 'over', 'swap') else 0
                at[out] = widened(i, widen, answer(m, i, xs))
        end = b[1]
        if end[0] == 'gives':
            return [*seen, ('gives', val(end[1]) if end[1] else None)]
        if end[0] == 'goes':
            values, at = [val(o) for o in end[2]], {}
            b = loops[end[1]][1]
            at.update(zip(loops[end[1]][0], values))
            tests += 1
            if tests > MOST:
                return [*seen, 'on and on']
            continue
        yes = r.random() < .5
        seen.append(('test', end[1], asked(end[2]), yes))
        b = end[3] if yes else end[4]


def in_registers(m, lines, r):
    """The same from the lines. A register that nothing was put in, or flags that say something else, give an answer that is found nowhere else."""
    at = {n: name('in', k) for k, n in enumerate((5, 4, 3, 2, 6, 7))}
    labels = {x: k for k, (_, (_, (word, x))) in enumerate(lines) if word == 'label'}
    assert len(labels) == sum(l[1][1][0] == 'label' for l in lines)
    seen, stores, flags, k = [], 0, None, 0

    def val(o):
        return name('n', o[1]) if o[0] == 'n' else at.get(o[1], 'nothing') if o[0] == 'r' else name('memory', at.get(o[1][0], 'nothing'), o[1][1][1], stores)

    def says(c):
        """What the flags have to say about a comparison. The result of an operation tells whether it is 0, and a sum has a carry."""
        if flags is None:
            return None
        if flags[0] == 'test':
            return flags[1] if flags[2] == c[0] else None
        if flags[0] == 'result' and c[1][0] == 1:
            return name('test', c[0], flags[1], name('n', 0))
        if flags[0] == 'result' and c[1][0] == 2 and len(flags) > 2:
            return name('test', c[0], *flags[2])
        return None
    rounds = 0
    while True:
        rounds += 1
        if rounds > 3000:
            return [*seen, 'on and on']
        c, (to, (word, x)) = lines[k]
        k += 1
        if word == 'label':
            continue
        kept = flags if c == 2 else None
        if word == 'mov':
            at[to] = val(x)
        elif word == 'swap':
            at[to], at[x] = at.get(x), at.get(to)
        elif word == 'zero':
            kept = 'test', name('test', x[0], at.get(x[1]), name('n', 0)), x[0]
        elif word == 'cmp':
            kept = 'test', name('test', x[0], at.get(x[1][0]), val(x[1][1])), x[0]
        elif word == 'carry':                    # a sum that is only made for its carry
            kept = 'test', name('test', x[0], *pair(1, at.get(to), val(x[1]))), x[0]
            at[to] = 'nothing'
        elif word == 'bit':
            kept = 'bit', name('bit', at.get(x))
        elif word == 'test':
            kept = ('both', *sorted((val(x[0]), val(x[1]))))
        elif word == 'sign':
            at[3] = name('sign', at[1])
        elif word == 'box':
            by = at.get(x[1])
            if m.ops[x[0]][0] == 'div':
                assert at[3] == name('sign', at[1]) and x[1] not in (1, 3) or x[1] == 1 and by == at[1]
            both = answer(m, x[0], [at[1], by])
            at[1], at[3] = name(1, both), name(3, both)
        elif word == 'store':
            seen.append(('store', x[0], val(x[1][0]), at.get(x[1][1][1][0]), x[1][1][1][1][1]))
            stores += 1
        elif word == 'set':
            kind, rest = m.ops[x]
            said = says(rest) if kind == 'flag' else name('flags of', at[to]) if flags and flags == ('of', at[to]) else None
            at[to] = 'a byte', name('says', x, said)
        elif word == 'wide':
            at[to] = at[to][1] if isinstance(at[to], tuple) else 'nothing'
        elif word == 'cmov':
            i, (straight, other) = x
            kind, rest = m.ops[i]
            said = says(rest) if kind == 'pick' else flags and flags[0] == 'both' and flags[1] == flags[2] and name('not 0', flags[1])
            a, b = (at.get(other), at.get(to)) if straight and kind == 'pick' else (at.get(to), at.get(other))
            at[to] = name('choose', said, a, b) if a != b else a
        elif word in ('if', 'unless'):
            i, (fused, label) = x
            c = m.branches[i]
            said = says(c)
            if fused and flags[0] == 'both':
                said = name('test', c[0], name(m.fused.get(i), *flags[1:], None), name('n', 0))
            yes = r.random() < .5
            seen.append(('test', i, said, yes))
            kept = None                          # it does keep them, but no line may count on it
            if yes == (word == 'if'):
                k = labels[label]
        elif word == 'jump':
            k = labels[x]
        elif word == 'ret':
            return [*seen, ('gives', at.get(1))]
        else:
            i, o = x
            kind, rest = m.ops[i]
            own = at.get(to)
            if word == 'widen':
                at[to] = name('widen', i, o, own)
            elif word == 'lea':
                at[to] = answer(m, i, [at.get(o[0]), *([val(o[1])] if o[1] else [])])
            elif word == 'andn':
                at[to] = answer(m, i, [at.get(o[1]), at.get(o[0])])
            elif word == 'sum':
                added = val(o[0])
                at[to] = answer(m, i, [own, added])
            else:
                assert word == 'ins'
                if kind == 'carry':
                    bit = says(rest[1][1]) if rest[1][0] == 'from' else flags and flags[0] == 'bit' and flags[1]
                    at[to] = name('zeros', i, bit) if rest[0] == 0 else answer(m, i, [own, val(o)], bit)
                    kept = 'of', at[to]
                elif kind in ('count', 'part', 'load'):
                    at[to] = answer(m, i, [val(o)])
                elif kind == 'over':
                    at[to] = answer(m, i, [val(o), own])
                else:
                    at[to] = answer(m, i, [own, val(o)] if kind == 'two' else [own])
            if word == 'sum':                    # its flags have the carry too
                kept = 'result', at[to], pair(1, own, added)
            elif c == 1:
                kept = 'result', at[to]
        flags = kept


def agree(a, b):
    if 'on and on' in (a[-1], b[-1]):
        n = min(len(a), len(b)) - 1
        return a[:n] == b[:n]
    if b[-1] == ('gives', None):                 # nobody looks at the answer
        return a[:-1] == b[:-1] and a[-1][0] == 'gives'
    return a == b


def tried(m, inputs, main, loops, choices, r, limit=0, regs=None):
    regs = regs or as_list(r.sample(range(1, 10), 9) if choices else range(1, 10))
    return items(written((as_list(('v', v) for v in inputs), data(main)), as_list((k, (as_list(('v', v) for v in vs), data(b))) for k, (vs, b) in loops.items()),
                         regs, as_list(choices or []), limit))[::-1]


def test_every_value_is_where_it_is_looked_for():
    seen, r = Counter(), Random(3)
    for n in range(1500):
        p = program(r)
        choices = [(k, r.choice([0, 0, 4]) if k % 2 else r.getrandbits(53)) for k in range(400)] if n % 4 else 0
        with backend('both' if n % 10 == 0 else 'python'):
            lines = tried(*p, choices, r)
        seen['written' if lines else 'too few registers'] += 1
        if not lines:
            continue
        assert all(to < 100 for _, (to, _) in lines)
        for way in range(4):
            assert agree(in_registers(p[0], lines, Random(way)), as_given(*p, Random(way))), n
        seen.update(word for _, (_, (word, _)) in lines)
        seen.update('kept as ' + str(c) for c, _ in lines)
    assert min(seen[w] for w in ('written', 'too few registers', 'mov', 'swap', 'ins', 'sum', 'lea', 'widen', 'cmp', 'zero', 'carry', 'bit', 'test', 'cmov', 'set',
                                 'wide', 'andn', 'box', 'sign', 'store', 'jump', 'label', 'if', 'unless', 'ret')) > 10, seen


def named(word, x):
    """The registers of a line that is no move. Its operands are never on the stack."""
    first = {'cmp': lambda: [x[1][0]], 'zero': lambda: [x[1]], 'cmov': lambda: [x[1][1]], 'andn': lambda: x[1], 'lea': lambda: [x[1][0]], 'box': lambda: [x[1]], 'swap': lambda: [x]}

    def of(x):
        return [] if not isinstance(x, tuple) else [x[1]] if x[0] == 'r' else [x[1][0]] if x[0] == 'm' else [k for y in x for k in of(y)]
    return [*of(x[1][0] if word == 'sum' else x), *first.get(word, list)()]


def test_nothing_is_known_at_the_start_of_a_loop():
    """Before it a register gets a large constant, or an operation sets the flags. After the first round both may be different."""
    big, rest = ('n', 2**40), (1, (0, (0, (0, (1, 0)))))
    place = 'm', (('v', 4), ('n', 0))
    more = [[7, 'swap', [('v', 3)], 0, 6]]

    def loop(ops, end):
        m = Maker(None)
        first = [1, 'two', [('v', 1), big], rest, 2]
        m.ops = {o[0]: (o[1], o[3]) for o in [first, *ops, *more]}
        if end[0] == 'asks':
            m.branches[1] = end[2]
        inputs, body, loops = [1], ([first], ('goes', 1, [('v', 2)])), {1: ([3], (ops, end))}
        lines = tried(m, inputs, body, loops, 0, None)
        for way in range(9):
            assert agree(in_registers(m, lines, Random(way)), as_given(m, inputs, body, loops, Random(way)))
        return [word for _, (_, (word, _)) in lines]
    again = 'goes', 1, [('v', 6)]
    ops = [[2, 'two', [('v', 3), big], rest, 4], [3, 'load', [place], (2, 0), 5], [4, 'two', [('v', 4), ('v', 5)], rest, 6], [5, 'store', [('v', 6), place], 0, 0]]
    assert loop(ops, again).count('mov') >= 2
    ops = [[6, 'store', [('v', 3), ('m', (('v', 3), ('n', 0)))], 2, 0]]
    assert 'zero' in loop(ops, ('asks', 1, (0, (1, (('v', 3), ('n', 0)))), (more, again), ([], ('gives', ('v', 3))), 0))


def test_numbers_that_do_not_fit_are_on_the_stack():
    """The same programs with fewer registers, and with places on the stack. No instruction has two operands in memory."""
    seen, r = Counter(), Random(5)
    for n in range(1500):
        p = program(r)
        choices = [(k, r.choice([0, 0, 4]) if k % 2 else r.getrandbits(53)) for k in range(400)] if n % 4 else 0
        regs, limit = as_list(r.sample(range(1, 10), 6)), r.randint(3, 6)
        with backend('both' if n % 10 == 0 else 'python'):
            without, lines = [tried(*p, choices, r, k, regs) for k in (0, limit)]
        seen['written' if lines else 'too few registers'] += 1
        seen['only so'] += bool(lines) and not without
        if not lines:
            continue
        for way in range(4):
            assert agree(in_registers(p[0], lines, Random(way)), as_given(*p, Random(way))), n
        for _, (to, (word, x)) in lines:
            there = isinstance(x, tuple) and x[0] == 'r' and x[1] > 100
            assert word == 'mov' or all(k < 100 for k in named(word, x))
            assert to < 100 or word == 'mov' and not there and (x[0] == 'r' or x[1] in range(-SMALL, SMALL))
            seen['to the stack'] += to > 100
            seen['from the stack'] += there
            seen['a constant there'] += to > 100 and x[0] == 'n'
    assert min(seen[w] for w in ('written', 'only so', 'to the stack', 'from the stack', 'a constant there')) > 20, seen


def test_registers_are_set_at_the_same_time():
    """Every way to set four registers from each other."""
    regs = [1, 2, 3, 4]
    for given in product(regs, repeat=4):
        has = {n: n for n in regs}
        for _, (to, (word, x)) in items(moves(as_list(regs), as_list(('r', g) for g in given), (0, 0))[0])[::-1]:
            if word == 'swap':
                has[to], has[x] = has[x], has[to]
            else:
                has[to] = has[x[1]]
        assert has == dict(zip(regs, given))
