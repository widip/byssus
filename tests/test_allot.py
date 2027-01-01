"""Which register or place on the stack each number of a piece of a program is in, for `compile`: `straight` of x86/placing.py and
prelude/compiler/placing.chyp. test_placing.py is about whole functions, for `optimize`."""
from random import Random

from byssus.backed import as_list, backend, items
from byssus.x86 import placing

NONE_WIDE = 33
ARGS, RESULTS, GIVES = (5, 4, 3, 2, 6, 7, 8, 9), (1, 2, 4, 5, 6, 7), (5, 4, 3, 2, 6, 7)
LINUX = (1, 5, 4, 3, 8, 6, 7)                    # rax has the number of the call
KEPT = (10, 11, 12, 13, 14, 15)                  # a C function gives these back as they were
SHORT = range(-2**31, 2**31)


def straight(steps, nows, start, test, ends, spill):
    """(lines, where the ends are, places on the stack), or None if there are not enough registers."""
    def told(kind, rest):                        # the order of the arguments comes along: x86/convention.py reads it in Chyp
        return (as_list(ARGS), rest) if kind in ('call', 'small') else as_list(LINUX) if kind == 'sys' else as_list(GIVES) if kind == 'lib' else rest
    ops = [(i, (kind, ((as_list(args), told(kind, rest)), (as_list(outs), (as_list(uses), (as_list(now), as_list(later)))))))
           for i, ((uses, kind, args, outs, rest), now, later) in enumerate(zip(steps, nows, nows[1:]))]
    with backend('both'):
        found = placing.straight(as_list(ops), as_list(start), as_list(nows[-1]), (0, (0, tuple(test))) if test else 0,
                                 as_list(map(as_list, ends)), as_list(range(1, 16)), int(spill))
    if found == 0:
        return None
    lines, (ends, frame) = found
    return items(lines)[::-1], [items(e) for e in items(ends)], frame


def piece(r, many):
    """Steps that use values made before them, and what is needed at the end."""
    have = list(range(1, r.randint(1, 14 if many else 5) + 1))
    start = list(zip(have, r.sample(range(1, 16), len(have))))
    steps, wide, n = [], [], 100

    def v():
        return 'v', r.choice(have if r.random() < .5 else have[-8:])

    def o():
        return v() if r.random() < .75 else ('n', r.choice([0, 1, -1, 7, 2**31, 2**40, 2**40, 2**63 - 1, -2**63]))

    def place():
        return 'm', (o(), o() if r.random() < .5 else 0)

    def add(kind, args, made=1, rest=0):
        nonlocal n
        outs = list(range(n, n + made))
        n += made
        steps.append((sorted(values([*args, *compared(kind, rest)])), kind, args, outs, rest))
        return outs
    for _ in range(r.randint(0, 20 if many else 8)):
        q = r.randrange(16)
        if q < 6:
            have += add('two', [v(), o()], 1, (r.randint(0, 1), (0, (0, (0, (r.choice([0, 3]), 0))))))
        elif q == 6:
            have += add('load', [place()], 1, (r.choice([2, 3]), 0))
        elif q == 7:
            add('store', [o(), place()], 0, 3)
        elif q == 8:
            have += add(*r.choice([('same', [o(), o()]), ('load', [o()], 1, (3, 0)), ('set', [('n', r.randint(0, 1))], 1, (0, (0, (o(), o())))),
                                    ('pick', [o(), o()], 1, (0, (0, (o(), o())))), ('load', [], 1, (2, 0))]))
        elif q == 9:
            a = o()
            high, = add('signs', [a])
            by = a if r.random() < .2 else o()
            if r.random() < .3:                  # something between the two may take the register that the division needs
                by = 'v', add('load', [], 1, (2, 0))[0]
            have += add('divides', [by, a, ('v', high)], 2)
        elif q in (10, 11):
            checked = r.randint(0, 1)
            have += add('call', [o() for _ in range(r.randint(0, 8))], checked + r.randint(0, 6), checked)
        elif q == 12:
            given = [o() for _ in range(r.randint(0, 2))]
            add('small', given, 0, as_list(sorted({*ARGS[:len(given)], *r.sample(range(1, 16), 3)})))
        elif q == 13:
            have += add('sys', [('n', 3), *(o() for _ in range(r.randint(0, 6)))])
        elif q == 14:
            have += add('lib', [o() for _ in range(r.randint(0, 6))])
        else:
            have += add('dev', [o(), o()], r.randint(0, 1), as_list([1, 3]))
        if q < 9 and not many and r.random() < .3:            # wide ones, until the next call
            wide += add('wnew', [place()])
            wide += add('wtwo', [('v', r.choice(wide[-3:])), ('v', r.choice(wide[-3:]))]) + add('wnew', [('v', r.choice(wide[-3:])), ('v', r.choice(wide[-3:]))])
            wide += add('wnew', [('v', wide[-1]), place()])
            have += add('load', [('v', wide[-1])], 1, (3, 0))
        elif q >= 9:
            wide = []
    ends = [[o() for _ in range(r.randint(0, 5))] for _ in range(r.randint(1, 2))]
    return steps, start, [o(), o()] if r.random() < .4 else None, ends


def compared(kind, rest):
    """The two that an operation compares."""
    return rest[1][1] if kind in ('set', 'pick') else ()


def values(args):
    return {x for a in args if a for x in ([a[1]] if a[0] == 'v' else values(a[1]) if a[0] == 'm' else [])}


def before_each(steps, last):
    nows = [set(last)]
    for uses, _, _, outs, _ in reversed(steps):
        nows.append(nows[-1] - set(outs) | set(uses))
    return [sorted(vs) for vs in nows[::-1]]


class Machine:
    """What each register and each place on the stack has: ('v', value), ('n', constant), or nothing that is known."""

    def __init__(self, start):
        self.at = {r: ('v', v) for v, r in start}
        self.pushed = []

    def what(self, o):
        return o and (self.at.get(o[1]) if o[0] == 'r' else ('m', (self.at.get(o[1][0]), self.what(o[1][1]))) if o[0] == 'm' else o)

    def has(self, o, meant):
        assert self.what(o) == meant, (o, meant, self.at)

    def lose(self, regs):
        for r in regs:
            self.at.pop(r, None)

    def run(self, lines, steps, start, test):
        done, tests, flags = [], 0, 0
        for c, (r, (word, x)) in lines:
            before = dict(self.at)
            if word == 'mov':
                assert r < 100 or x[0] == 'r' and x[1] < 100 or x[0] == 'n' and x[1] in SHORT
                self.at[r] = self.what(x)
            elif word == 'swap':
                self.at[r], self.at[x] = self.at[x], self.at[r]
            elif word == 'wmov':
                self.at[r] = self.at[x]
            elif word == 'push':
                self.pushed.append(self.at[x])
            elif word == 'pop':
                self.at[r] = self.pushed.pop()
            elif word == 'cmp':
                on = test if len(done) == len(steps) else steps[len(done)][2] if steps[len(done)][1] == 'same' else compared(*steps[len(done)][1::3])
                assert x[1][1][0] == 'r' or x[1][1][1] in SHORT
                assert (self.at.get(x[1][0]), self.what(x[1][1])) == tuple(on)
                tests += len(done) == len(steps)
            elif word == 'then':
                assert not self.pushed
            else:
                i, given = x
                assert i == len(done)
                self.step(steps[i], given[1] if word == 'cmov' else given, r, flags)
                done.append(i)
            changed = {n for n in before | self.at if before.get(n) != self.at.get(n)}
            assert c == 3 or changed <= {r}      # a large constant in another register is still there
            flags = word == 'cmp' or flags and c == 2
        assert len(done) == len(steps) and tests == bool(test)

    def step(self, s, given, out, flags):
        _, kind, args, outs, rest = s
        made = {}
        if kind in ('call', 'small', 'sys', 'lib', 'dev'):
            regs = {'sys': LINUX, 'lib': GIVES, 'dev': (1, 3)}.get(kind, ARGS)
            for r, a in zip(regs, args):
                self.has(('r', r), a)
            self.lose({'call': range(1, 16), 'small': items(rest) if kind == 'small' else (), 'sys': (1, 2, 9), 'lib': set(range(1, 16)) - set(KEPT), 'dev': (1,) if outs else ()}[kind])
            if kind in ('call', 'lib'):
                self.lose(range(17, 33))
            if kind == 'call' and rest:
                made[3], outs = outs[0], outs[1:]
            made |= dict(zip(RESULTS, outs))
        elif kind == 'signs':
            self.has(('r', 1), args[0])
            made[3], = outs
        elif kind == 'divides':
            self.has(('r', given), args[0])
            self.has(('r', 1), args[1])
            self.has(('r', 3), args[2])
            made = {1: outs[0], 3: outs[1]}
        elif kind in ('two', 'wtwo'):            # it changes the register of its first operand
            found, meant = [self.at.get(out), self.what(given)], [*args]
            assert found == meant or (kind == 'wtwo' or rest[0]) and found[::-1] == meant
            made[out], = outs
        elif kind == 'pick':
            assert flags                         # nothing may come between the comparison and what needs the flags
            self.has(('r', out), args[0])
            self.has(('r', given), args[1])
            made[out], = outs
        elif kind == 'set':
            assert flags and self.at[out] == args[0]
            made[out], = outs
        elif kind == 'same':
            assert flags
        elif kind == 'store':
            assert [self.what(o) for o in given] == args and (given[0][0] == 'r' or given[0][1] in SHORT)
        else:                                    # it makes a new one from these, in any register that nobody needs
            given = items(given) if kind == 'wnew' else [given] if given else []
            assert [self.what(o) for o in given] == args and all(o[0] != 'n' for o in given)
            made[out], = outs
        self.at.update((r, ('v', v)) for r, v in made.items())


def without_same(s):
    """After the test, the result of `same` is one of its operands: use that one from then on."""
    steps, start, test, ends = s
    is_ = {}

    def of(a):
        while a and a[0] == 'v' and a[1] in is_:
            a = is_[a[1]]
        return ('m', tuple(map(of, a[1]))) if a and a[0] == 'm' else a
    out = []
    for uses, kind, args, outs, rest in steps:
        args = [of(a) for a in args]
        if kind == 'same':
            is_[outs[0]] = args[0] if args[0][0] == 'v' else args[1]
        elif kind in ('set', 'pick'):
            rest = 0, (0, tuple(map(of, compared(kind, rest))))
        out.append((uses, kind, args, outs, rest))
    return out, [of(a) for a in test] if test else None, [[of(a) for a in e] for e in ends]


def test_every_number_is_where_it_is_used():
    r, went, spilled, full = Random(1), 0, 0, 0
    for k in range(700):
        many = k % 3 == 0
        steps, start, test, ends = s = piece(r, many)
        last = {o[1] for e in [*ends, test or []] for o in e if o[0] == 'v'}
        nows = before_each(steps, last)
        start = [(v, at) for v, at in start if v in nows[0]]
        for spill in (False, True):
            found = straight(steps, nows, start, test, ends, spill)
            if not found:
                full += 1
                continue
            lines, there, frame = found
            assert all(r != NONE_WIDE for _, (r, _) in lines)
            meant, asked, wanted = without_same(s)
            m = Machine(start)
            m.run(lines, meant, start, asked)
            for o, a in ((o, a) for e, w in zip(there, wanted) for o, a in zip(e, w)):
                assert o[0] == 'n' or o[1] < 100         # the places on the stack are gone after this piece
                m.has(o, a)
            assert frame == max([r - 100 for _, (r, _) in lines if r > 100], default=0) and (spill or not frame)
            went += 1
            spilled += frame > 0
    assert went > 1000 and spilled > 40 and full > 10


def test_two_registers_for_one_sum():
    """1 is needed later, so it is copied before 2 is added to it. If the operands may change places, there is no copy."""
    def add(either, last):
        return straight([([1, 2], 'two', [('v', 1), ('v', 2)], [3], (either, (0, (0, (0, (0, 0))))))], [[1, 2], sorted({3, *last})], [(1, 5), (2, 4)], None,
                        [[('v', v) for v in (3, *last)]], False)
    copy = 2, (1, ('mov', ('r', 5)))
    assert add(0, [1]) == ([copy, (0, (1, ('ins', (0, ('r', 4)))))], [[('r', 1), ('r', 5)]], 0)
    assert add(1, [1]) == ([(0, (4, ('ins', (0, ('r', 5)))))], [[('r', 4), ('r', 5)]], 0)
    assert add(0, []) == ([(0, (5, ('ins', (0, ('r', 4)))))], [[('r', 5)]], 0)


def test_a_large_number_is_used_twice():
    """It is still in its register, so it is not loaded again."""
    big, rest = ('n', 2**40), (1, (0, (0, (0, (0, 0)))))
    lines, _, _ = straight([([1], 'two', [('v', 1), big], [2], rest), ([2], 'two', [('v', 2), big], [3], rest)], [[1], [2], [3]], [(1, 5)], None, [[('v', 3)]], False)
    assert [word for _, (_, (word, _)) in lines] == ['mov', 'ins', 'ins']
