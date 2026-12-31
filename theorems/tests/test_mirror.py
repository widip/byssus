"""The laws of granted/spiders and the theories in mirror/, on real relations. A relation is a table: how many times it holds for these ends. With 0 and 1 it is a relation, and
with larger numbers it counts answers, as Prolog does when it finds the same one twice. The laws hold for both. Needs Chyp in PYTHONPATH."""
import itertools
import os
import random
import sys
from collections import Counter

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(HERE, 'tests')]
parser = pytest.importorskip('chyp.parser')

LAWS = ['granted.spiders', 'mirror.wires.given', 'mirror.wires.says', 'mirror.append.given', 'mirror.append.says']


def load(text):
    state = parser.parse(text, os.path.join(HERE, 'x.chyp'))
    assert not [e for e in state.errors if not e[2].endswith('already defined.')], state.errors      # by importing it twice
    return state.rules


def table(g, box, things):
    """how many ways there are to put a thing on every wire, for the ends of the diagram"""
    vs = list(g.vertices())
    found, seen = [({}, 1)], set()
    for e in sorted(g.edges(), key=lambda e: len(box[g.edge_data(e).value])):
        d = g.edge_data(e)
        ends, new = list(d.s) + list(d.t), []
        have = [i for i, v in enumerate(ends) if v in seen]
        index = {}
        for row, n in box[d.value].items():
            index.setdefault(tuple(row[i] for i in have), []).append((row, n))
        for at, n in found:
            for row, m in index.get(tuple(at[ends[i]] for i in have), ()):
                now = {**at}
                if all(now.setdefault(v, x) == x for v, x in zip(ends, row)):
                    new.append((now, n * m))
        found, seen = new, seen | set(ends)
    loose = [v for v in vs if v not in seen]
    out = Counter()
    for at, n in found:
        for xs in itertools.product(things, repeat=len(loose)):
            now = {**at, **dict(zip(loose, xs))}
            out[tuple(now[v] for v in g.inputs() + g.outputs())] += n
    return out


def spiders(things):
    return {'split': {(x, x, x): 1 for x in things}, 'join': {(x, x, x): 1 for x in things}, 'stop': {(x,): 1 for x in things}, 'any': {(x,): 1 for x in things}}


def defined(box, rules, things):
    """the boxes that have a definition: what it says, those that need another one last"""
    todo = {n[:-4]: r.rhs for n, r in rules.items() if n.endswith('_def')}
    while todo:
        name = next(n for n, g in todo.items() if all(g.edge_data(e).value in box for e in g.edges()))
        box[name] = table(todo.pop(name), box, things)
    return box


def wrong(rules, box, things):
    return [n for n, r in rules.items() if table(r.lhs, box, things) != table(r.rhs, box, things)]


@pytest.mark.parametrize('most', [1, 3])
def test_any_relations(most):
    rules, r = load('import mirror.wires.given\nimport mirror.wires.says\n'), random.Random(most)
    assert len(rules) == 1 + 9 + 5 + 10       # refl is Chyp's own
    for size in (1, 2, 2, 3, 3, 3, 4):
        things = range(size)
        box = spiders(things)
        for name, ends in (('r', 2), ('s', 2), ('f', 3)):
            box[name] = {row: n for row in itertools.product(things, repeat=ends) if (n := r.choice([0, r.randint(1, most)]))}
        assert wrong(rules, defined(box, rules, things), things) == []


def trees(leaves):
    out = {1: [0, 'a']}
    for n in range(2, leaves + 1):
        out[n] = [(x, y) for k in range(1, n) for x in out[k] for y in out[n - k]]
    return [t for n in out for t in out[n]]


def joined(x, y):
    """append, for all things as Prolog has it: x has to be a list, y can be anything"""
    while x != 0:
        if not isinstance(x, tuple): return None
        if (rest := joined(x[1], y)) is None: return None
        return (x[0], rest)
    return y


def append_boxes(things):
    box, inside = spiders(things), set(things)
    box['nil'] = {(0,): 1}
    box['pair'] = {(x, y, (x, y)): 1 for x in things for y in things if (x, y) in inside}
    box['append'] = {(x, y, z): 1 for x in things for y in things if (z := joined(x, y)) in inside}
    box |= dict.fromkeys('rsf', {})
    return box


def test_append():
    """on all trees with up to four ends, of which some are lists. In these things nil and a are not the same, so no proof from these laws can say that all things are"""
    things = trees(4)
    rules = load(''.join(f'import {m}\n' for m in LAWS))
    assert len(things) == 2 + 4 + 16 + 80
    box = defined(append_boxes(things), rules, things)
    assert wrong(rules, box, things) == []
    whole = ('a', ('a', ('a', 0)))
    assert {(x, y) for z, x, y in box['append.back'] if z == whole} == {(0, whole), (('a', 0), whole[1]), (('a', ('a', 0)), whole[1][1]), (whole, 0)}


# what sounds right and isn't: these are not in the files, and must not be
FALSE = {'any ; stop = id0': 'only if there is one thing',
         'stop ; any = id': 'forgets the thing',
         'r ; stop = stop': 'r may give nothing',
         'r ; split = split ; r * r': 'r may give two answers',
         'any ; r = any': 'r may never give some thing',
         'split ; r * r ; join = r': 'true for relations, false when answers are counted'}


@pytest.mark.parametrize('law', FALSE)
def test_these_are_false(law):
    rules = load(f'import mirror.wires.given\nrule x : {law}\n')
    box = spiders(range(2)) | {'r': {(0, 0): 2, (0, 1): 1}, 's': {}, 'f': {}}
    assert wrong({'x': rules['x']}, box, range(2)) == ['x']
    if 'counted' in FALSE[law]:
        assert wrong({'x': rules['x']}, box | {'r': {(0, 0): 1, (0, 1): 1}}, range(2)) == []
