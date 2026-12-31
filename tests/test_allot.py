"""Which register or place on the stack each number of a piece of code is in: x86/allot.py and prelude/compiler/allot.chyp."""
from random import Random

from byssus.backed import as_list, backend, items
from byssus.x86 import allot

NONE_LEFT, NONE_WIDE = 16, 33
ARGS, RESULTS, GIVES = (5, 4, 3, 2, 6, 7, 8, 9), (1, 2, 4, 5, 6, 7), (5, 4, 3, 2, 6, 7)
LINUX = (1, 5, 4, 3, 8, 6, 7)                    # rax has the number of the call
KEPT = (10, 11, 12, 13, 14, 15)                  # a C function gives these back as they were
SHORT = range(-2**31, 2**31)


def straight(steps, nows, start, test, ends, spill):
    with backend('both'):
        lines, (ends, frame) = allot.straight(
            as_list((as_list(uses), (kind, (as_list(args), (as_list(outs), rest)))) for uses, kind, args, outs, rest in steps), as_list(map(as_list, nows)),
            as_list(start), as_list(test) if test else 0, as_list(map(as_list, ends)), int(spill))
    return items(lines), [items(e) for e in items(ends)], frame


def piece(r, many):
    """Steps that use values made before them, and what is needed at the end."""
    have = list(range(1, r.randint(1, 14 if many else 5) + 1))
    start = list(zip(have, r.sample(range(1, 16), len(have))))
    steps, wide, n = [], [], 100

    def v():
        return 'v', r.choice(have if r.random() < .5 else have[-8:])

    def o():
        return v() if r.random() < .75 else ('n', r.choice([0, 1, -1, 7, 2**31, 2**40, 2**40, 2**63 - 1, -2**63]))

    def add(kind, args, made=1, rest=0):
        nonlocal n
        outs = list(range(n, n + made))
        n += made
        steps.append((sorted({a[1] for a in args if a[0] == 'v'}), kind, args, outs, rest))
        return outs
    for _ in range(r.randint(0, 20 if many else 8)):
        q = r.randrange(16)
        if q < 6:
            have += add('two', [o(), v()], 1, (r.randint(0, 1), r.randint(0, 1)))
        elif q == 6:
            have += add('load', [o() for _ in range(r.randint(1, 2))], 1, r.randint(0, 1))
        elif q == 7:
            add('save', [o() for _ in range(r.randint(2, 3))], 0)
        elif q == 8:
            have += add(*r.choice([('same', [o(), o()]), ('part', [o()]), ('set', [o(), o(), ('n', r.randint(0, 1))]), ('choose', [o() for _ in range(4)]), ('place', [])]))
        elif q == 9:
            a = o()
            high, = add('signs', [a])
            by = a if r.random() < .2 else o()
            if r.random() < .3:                  # something between the two may take the register that the division needs
                by = 'v', add('place', [])[0]
            have += add('div', [by, a, ('v', high)], 2)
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
            wide += add('wload', [v(), o()])
            wide += add('wtwo', [('v', r.choice(wide[-3:])), ('v', r.choice(wide[-3:]))]) + add('wnew', [('v', r.choice(wide[-3:])), ('v', r.choice(wide[-3:]))])
            wide += add('wload', [('v', wide[-1]), v(), o()], 1, 1)
            have += add('part', [('v', wide[-1])])
        elif q >= 9:
            wide = []
    ends = [[o() for _ in range(r.randint(0, 5))] for _ in range(r.randint(1, 2))]
    return steps, start, [o(), o()] if r.random() < .4 else None, ends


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

    def has(self, o, meant):
        assert (self.at.get(o[1]) if o[0] == 'r' else o) == meant, (o, meant, self.at)

    def lose(self, regs):
        for r in regs:
            self.at.pop(r, None)

    def run(self, lines, steps, start, test):
        done, compared = [], 0
        for k, (word, (r, x)) in enumerate(lines):
            if word in ('mov', 'back'):
                self.at[r] = self.at[x]
            elif word == 'put':
                self.at[r] = 'n', x
            elif word == 'store':
                self.at[x[1]] = self.at[x[0]]
            elif word == 'wide':
                self.at[x[0]] = self.at[x[1]]
            elif word == 'push':
                self.pushed.append(self.at[x])
            elif word == 'pop':
                self.at[x] = self.pushed.pop()
            elif word == 'all':
                given = [(to, self.at[o[1]] if o[0] == 'r' else o) for to, o in items(x)]
                assert len({to for to, _ in given}) == len(given)
                self.at.update(given)
            elif word == 'cmp':
                on = steps[len(done)][2] if len(done) < len(steps) else test
                self.has(('r', r), on[1])
                self.has(x, on[0])
                assert x[0] == 'r' or x[1] in SHORT
                compared += len(done) == len(steps)
            elif word == 'then':
                assert not self.pushed
            else:
                i, (given, out) = x
                assert word == 'box' and i == len(done) + sum(s[1] == 'none' for s in steps[:i])
                self.step(steps[i], items(given), out, lines[k - 1] if k else None)
                assert r in (0, out)
                done.append(i)
        assert len(done) == len(steps) and compared == bool(test)

    def step(self, s, given, out, before):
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
        elif kind == 'div':
            self.has(given[0], args[0])
            self.has(('r', 1), args[1])
            self.has(('r', 3), args[2])
            made = {1: outs[0], 3: outs[1]}
        elif kind in ('two', 'wtwo'):            # it changes the register of its second operand
            text, to = given[0], ('r', out)
            swap = (kind == 'wtwo' or rest[0]) and self.at.get(out) != args[1]
            for o, a in zip((text, to), args[::-1] if swap else args):
                self.has(o, a)
            made[out], = outs
        elif kind == 'choose':
            assert before[0] == 'cmp'            # nothing may come between that and what needs the flags
            self.has(given[0], args[2])
            self.has(('r', out), args[3])
            made[out], = outs
        elif kind == 'set':
            assert self.at[out] == args[2]
            made[out], = outs
        elif kind == 'same':
            assert before[0] == 'cmp'
            self.same = outs[0], args            # this register follows, or it is the one of an operand
        else:                                    # it makes a new one from these, in any register that nobody needs
            assert len(given) == len(args) and all(o[0] == 'r' or o[1] in SHORT for o in given)
            for o, a in zip(given, args):
                self.has(o, a)
            made = dict.fromkeys([out] if outs else [], *outs)
        self.at.update((r, ('v', v)) for r, v in made.items())


def registers(lines):
    """All that the instructions name."""
    found = set()
    for word, (r, x) in lines:
        found.add(r)
        if word == 'box':
            found |= {x[1][1], *(o[1] for o in items(x[1][0]) if o[0] == 'r')}
        elif word == 'all':
            found |= {n for to, o in items(x) for n in (to, o[1] if o[0] == 'r' else 0)}
        elif word in ('wide', 'store'):
            found |= {*x}
        elif word in ('mov', 'push', 'pop'):
            found.add(x)
        elif word == 'cmp' and x[0] == 'r':
            found.add(x[1])
    return found


def without_same(s):
    """After the test, the result of `same` is one of its operands: use that one from then on."""
    steps, start, test, ends = s
    is_ = {}

    def of(a):
        while a[0] == 'v' and a[1] in is_:
            a = is_[a[1]]
        return a
    out = []
    for uses, kind, args, outs, rest in steps:
        args = [of(a) for a in args]
        if kind == 'same':
            is_[outs[0]] = args[1] if args[1][0] == 'v' else args[0]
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
            lines, there, frame = straight(steps, nows, start, test, ends, spill)
            if {NONE_LEFT, NONE_WIDE} & registers(lines):
                full += 1
                continue
            meant, asked, wanted = without_same(s)
            m = Machine(start)
            m.run(lines, meant, start, asked)
            for o, a in ((o, a) for e, w in zip(there, wanted) for o, a in zip(e, w)):
                m.has(o, a)
            assert frame == max([x[1][1] - 100 for word, x in lines if word == 'store'], default=0) and (spill or not frame)
            went += 1
            spilled += frame > 0
    assert went > 1000 and spilled > 40 and full > 10


def test_two_registers_for_one_sum():
    """1 is needed later, so it is copied before 2 is added to it. If the operands may change places, there is no copy."""
    def add(either, last):
        return straight([([1, 2], 'two', [('v', 2), ('v', 1)], [3], (either, 1))], [[1, 2], sorted({3, *last})], [(1, 5), (2, 4)], None, [[('v', v) for v in (3, *last)]], False)
    assert add(0, [1]) == ([('mov', (1, 5)), ('box', (1, (0, (as_list([('r', 4)]), 1))))], [[('r', 1), ('r', 5)]], 0)
    assert add(1, [1]) == ([('box', (4, (0, (as_list([('r', 5)]), 4))))], [[('r', 4), ('r', 5)]], 0)
    assert add(0, []) == ([('box', (5, (0, (as_list([('r', 4)]), 5))))], [[('r', 5)]], 0)


def test_a_large_number_is_used_twice():
    """It is still in its register, so it is not loaded again."""
    big = 'n', 2**40
    lines, _, _ = straight([([1], 'two', [big, ('v', 1)], [2], (1, 1)), ([2], 'two', [big, ('v', 2)], [3], (1, 1))], [[1], [2], [3]], [(1, 5)], None, [[('v', 3)]], False)
    assert [word for word, _ in lines] == ['put', 'box', 'box']
