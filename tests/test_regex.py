"""lib/regex/: random regexes against Python's `re`, and against a separate way to make the smallest state machine, from the places of
the letters (McNaughton, Yamada, Glushkov) and by splitting its states (Moore)."""
import itertools
import os
import random
import re
import shutil

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE

EXAMPLE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'regex')
AB = 'ab'
TEXTS = [''.join(t) for n in range(5) for t in itertools.product(AB, repeat=n)]


@pytest.fixture(scope='module')
def call():
    run = Runtime(load(f'{EXAMPLE}/swap.chyp')).call
    return lambda f, *a: deeply(lambda: run('regex.' + f, list(a)))


def some(rnd, n):
    """A random regex of about n boxes."""
    if n <= 1:
        return rnd.choice([('letter', 'a'), ('letter', 'b')] * 6 + [('blank',), ('nothing',)])
    k = rnd.choice(['or', 'or', 'seq', 'seq', 'seq', 'star'])
    if k == 'star':
        return k, some(rnd, n - 1)
    i = rnd.randint(1, n - 1)
    return k, some(rnd, i), some(rnd, n - i)


def like(rnd, r):
    """Another regex that means the same, by a law of regexes."""
    k = r[0]
    if k in ('or', 'seq'):
        r = k, like(rnd, r[1]), like(rnd, r[2])
    if k == 'star':
        r = k, like(rnd, r[1])
    laws = [('or', r, r), ('or', ('nothing',), r), ('seq', r, ('blank',)), ('seq', ('blank',), r)]
    if k == 'or':
        laws += [(k, r[2], r[1])] * 4
    if k == 'star':
        laws += [('or', ('blank',), ('seq', r[1], r)), (k, r), ('seq', r, r), (k, ('or', r[1], ('blank',)))] * 2
    if k == 'seq' and r[2][0] == 'or':
        laws += [('or', (k, r[1], r[2][1]), (k, r[1], r[2][2]))] * 4
    if k == 'star' and r[1][0] == 'or':
        laws += [('seq', ('star', r[1][1]), ('star', ('seq', r[1][2], ('star', r[1][1]))))] * 4
    return rnd.choice(laws) if rnd.random() < .5 else r


def value(call, r):
    k, *a = r
    return call(k, ord(a[0])) if k == 'letter' else call(k, *(value(call, x) for x in a))


def python(r):
    k, *a = r
    if k == 'letter':
        return a[0]
    if k == 'star':
        return f'(?:{python(a[0])})*'
    if k == 'or':
        return f'(?:{python(a[0])}|{python(a[1])})'
    return {'nothing': '(?!)', 'blank': ''}[k] if not a else python(a[0]) + python(a[1])


def places(r):
    """Its letters, if it matches the empty text, the places where it may start and end, and which place may follow which."""
    letters, after = [], set()

    def go(r):
        k, *a = r
        if k == 'nothing':
            return False, set(), set()
        if k == 'blank':
            return True, set(), set()
        if k == 'letter':
            letters.append(a[0])
            return False, {len(letters) - 1}, {len(letters) - 1}
        empty, first, last = go(a[0])
        if k == 'star':
            after.update(itertools.product(last, first))
            return True, first, last
        empty2, first2, last2 = go(a[1])
        if k == 'or':
            return empty or empty2, first | first2, last | last2
        after.update(itertools.product(last, first2))
        return empty and empty2, first | first2 if empty else first, last | last2 if empty2 else last2
    return letters, *go(r), after


def judge(r):
    """The smallest machine, its states numbered in the order in which they are found: equal exactly for regexes that mean the same.
    And how many states it has that can still match something."""
    letters, empty, first, last, after = places(r)
    start = frozenset([-1])
    states, moves = [start], {}
    for s in states:
        for c in AB:
            t = frozenset(j for i in s for j in (first if i < 0 else [b for a, b in after if a == i]) if letters[j] == c)
            moves[s, c] = t
            if t not in states:
                states.append(t)
    ends = {s: empty if s == start else bool(s & last) for s in states}
    part = dict(ends)
    while True:
        names: dict = {}
        new = {s: names.setdefault((part[s], *(part[moves[s, c]] for c in AB)), len(names)) for s in states}
        if len(names) == len(set(part.values())):
            break
        part = new
    order, one = [part[start]], {part[s]: s for s in states}
    lines = []
    for p in order:
        row = []
        for c in AB:
            t = part[moves[one[p], c]]
            if t not in order:
                order.append(t)
            row.append(order.index(t))
        lines.append((ends[one[p]], *row))
    dead = [i for i, (end, *m) in enumerate(lines) if not end and all(x == i for x in m)]
    return tuple(lines), len(lines) - len(dead)


def text(t):
    v = 0
    for c in reversed(t):
        v = ord(c), v
    return v


def length(v):
    n = 0
    while v != 0:
        n, v = n + 1, v[1]
    return n


@pytest.mark.parametrize('seed', range(4))
def test_random_regexes(call, seed):
    """That `smallest` is an idempotent which gives one machine for each meaning is only tested, and here."""
    rnd, known = random.Random(seed), {}
    for _ in range(100):
        r = some(rnd, rnd.randint(1, 9))
        v = value(call, r)
        machine, states = judge(r)
        s = call('smallest', v)
        assert length(s[1][1]) == states, r
        assert call('smallest', s) == s, r
        assert known.setdefault(machine, s) == s, r
        for t in rnd.sample(TEXTS, 6):
            m = int(bool(re.fullmatch(python(r), t)))
            assert call('match', v, text(t)) == call('match', s, text(t)) == m, (r, t)
        for other in (like(rnd, r), some(rnd, rnd.randint(1, 5))):
            assert call('same', v, value(call, other)) == (judge(other)[0] == machine), (r, other)
        part = some(rnd, rnd.randint(1, 3))         # a machine as a part of a regex
        assert call('same', call('seq', s, value(call, part)), value(call, ('seq', r, part))) == 1, (r, part)
        assert call('same', v, call('swap', v)) == 0, r
    assert len(set(map(repr, known.values()))) == len(known)


@pytest.mark.parametrize('name, proved', [('programs', 0), ('smallest', 0), ('laws', 2), ('same', 4)])
def test_the_library(name, proved, tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    r = check_file(str(shutil.copy(f'{PRELUDE}/regex/{name}.chyp', tmp_path)))
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert len({p.name for p in r.proofs}) == proved


@pytest.mark.parametrize('name, proved', [('meaning_proof', 41), ('swap_proof', 3)])
def test_the_proofs(name, proved):
    r = check_file(f'{EXAMPLE}/{name}.chyp')
    assert r.ok, r.errors
    assert len(r.proofs) == proved and all(p.ok for p in r.proofs)
