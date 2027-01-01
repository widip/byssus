"""tools/collapse_relations.py writes laws as first-order logic. Here both are tried in small worlds: a law and its formula must be true in the same ones. Needs Chyp in PYTHONPATH."""
import itertools
import os
import random
import re
import sys

import numpy as np
import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
import chyp.parser
import collapse_relations as tool

THINGS = (0, 1)


class World:
    """two things, and for each box a function or a relation by chance. Both readings ask it under the name of the formula"""
    def __init__(self, seed): self.seed, self.known = random.Random(seed), {}

    def value(self, box, args): return self.known.setdefault((box, args), self.seed.choice(THINGS))

    def holds(self, box, args): return self.known.setdefault((box, args), self.seed.random() < .6)


def true(formula, world, things=None):
    """the formula as a program: & and | of Python bind as in the formula, and every part has its own brackets"""
    tokens, at = re.findall(r'\w+|<=>|\$true|[()\[\],:&=!?]', formula), 0
    things = iter(things) if things is not None else None

    def eat(x=None):
        nonlocal at
        at += 1
        assert x in (None, tokens[at - 1]), (x, tokens[at - 1:at + 4])
        return tokens[at - 1]

    def see(): return tokens[at] if at < len(tokens) else None

    def whole():
        a = [part()]
        while see() == '&': eat(), a.append(part())
        if see() != '<=>': return lambda e: all(f(e) for f in a)
        eat()
        b = whole()
        return lambda e: all(f(e) for f in a) == b(e)

    def part():
        t = see()
        if t in ('!', '?'):
            eat(), eat('[')
            names = [eat()]
            while eat() == ',': names.append(eat())
            eat(':')
            those = next(things) if things is not None else [THINGS] * len(names)
            body, most = part(), all if t == '!' else any
            return lambda e: most(body({**e, **dict(zip(names, xs))}) for xs in itertools.product(*those))
        if t == '(':
            eat()
            f = whole()
            eat(')')
            return f
        if t == '$true': return eat() and (lambda e: True)
        if t.startswith('p_'):
            eat()
            xs = args()
            return lambda e: world.holds(t, tuple(x(e) for x in xs))
        a = term()
        eat('=')
        b = term()
        return lambda e: a(e) == b(e)

    def args():
        out = []
        if see() == '(':
            eat()
            out.append(term())
            while eat() == ',': out.append(term())
        return out

    def term():
        t = eat()
        if t[0] in 'XYZ': return lambda e: e[t]
        xs = args()
        return lambda e: world.value(t, tuple(x(e) for x in xs))
    f = whole()
    assert at == len(tokens), tokens[at:]
    return f({})


def answers(g, world, known, total, same):
    """all that a diagram says of its outer wires, by trying everything on its wires"""
    wires = sorted(g.vertices())
    checks = []
    for e in tool.boxes(g):
        ends = [*e.s, *e.t]
        if e.value in same: checks.append((ends, lambda *xs: len(set(xs)) < 2))
        elif e.value in tool.ERASE or e.value == 'any' and 'join' in same: pass
        elif e.value in total:
            k, many = len(e.s), len(e.t) > 1
            checks.append((ends, lambda *xs, b=e.value, k=k, many=many: all(
                x == world.value(tool.name(b, 'f') + (f'_{i}' if many else ''), xs[:k]) for i, x in enumerate(xs[k:]))))
        elif e.value + '_def' in known:
            said = answers(known[e.value + '_def'].rhs, world, known, total, same)
            checks.append((ends, lambda *xs, said=said: xs in said))
        else: checks.append((ends, lambda *xs, b=e.value: world.holds(tool.name(b), xs)))
    last = {}
    for ends, f in checks: last.setdefault(max((wires.index(v) for v in ends), default=-1), []).append((ends, f))
    out = set()

    def go(k, at):
        if not all(f(*(at[v] for v in ends)) for ends, f in last.get(k - 1, ())): return
        if k == len(wires): out.add(tuple(at[v] for v in [*g.inputs(), *g.outputs()]))
        else:
            for x in THINGS: go(k + 1, {**at, wires[k]: x})
    go(0, {})
    return out


@pytest.mark.parametrize('theory', ['relations/loops', 'computer/calls', 'computer/counts', 'computer/one_direction', 'computer/always', 'algebra/bands', 'granted/maximum'])
def test_a_law_and_its_formula_say_the_same(theory):
    known = tool.rules(theory)
    related = 'special' in known and 'join_any' in known
    same, (total, plain) = tool.COPY | ({'join'} if related else set()), tool.functions(known)
    seen = {True: 0, False: 0}
    for law, rule in known.items():
        if max(len(list(g.vertices())) for g in (rule.lhs, rule.rhs)) > 12: continue
        f = tool.formula(rule, known, total, same)
        for seed in range(8):
            world = World(f'{law} {seed}')
            a, b = (answers(g, world, known, total, same) for g in (rule.lhs, rule.rhs))
            assert (a == b) == (f is None or true(f, world)), (law, seed, f)
            if f is not None: seen[a == b] += 1
    assert theory == 'computer/one_direction' or min(seen.values()) > 10, seen             # five laws, about things that have no formula but one


def test_what_a_function_is():
    assert {'pair', 'apart'} & tool.functions(tool.rules('computer/calls'))[0] == {'pair'}


def test_a_box_that_is_called_stop_is_another_one_without_the_relations():
    assert 'f_own_2e_stop' in tool.problem('programs/loops')[0]['own.stop_def'] and 'stop_def' not in tool.rules('programs/loops')


def test_the_laws_of_a_theory_are_all_given():
    laws, relations, constants = tool.problem('computer/calls')
    assert {'any_apart', 'apart_pair'} <= set(laws) and {'in', 'prove'} <= set(relations)
    assert not {'run'} & set(constants)


@pytest.mark.parametrize('theory, most, sizes', [('algebra/bands', 3, None), ('logic/when', 2, None), ('core/pairs', 4, [2] * 6 + [4] * 3), ('mersenne/lucas_3', 3, None)])
def test_small_worlds(theory, most, sizes):
    """every law is tried again in the world that was found, by the other program above. It knows no kinds, so it is told them"""
    pytest.importorskip('pysat')
    import small_worlds
    formulas = list(tool.problem(theory, one=True)[0].values())
    found = small_worlds.world(formulas, most)
    assert sizes is None or sorted(found.size.values()) == sizes
    world = World(0)
    world.known = {(b, tuple(map(int, xs))): t[xs].item() for b, t in found.table.items() for xs in np.ndindex(t.shape)}
    for f, parsed in zip(formulas, found.formulas): assert true(f, world, found_things(found, parsed)), f
    world.known = {k: not v if isinstance(v, bool) else 0 if v else 1 for k, v in world.known.items()}
    assert not all(true(f, world, found_things(found, parsed)) for f, parsed in zip(formulas, found.formulas))


def found_things(world, f):
    """the things for each quantifier of a formula, in the order in which they are written"""
    if f[0] in ('and', 'iff'): return [x for g in (f[1] if f[0] == 'and' else f[1:]) for x in found_things(world, g)]
    if f[0] in ('equal', 'holds'): return []
    return [[range(world.size[k]) for k in world.of[id(f)]], *found_things(world, f[2])]


def test_no_small_world():
    pytest.importorskip('pysat')
    import small_worlds
    pairs = list(tool.problem('categories/arrows')[0].values())
    assert small_worlds.world(pairs, 3) is small_worlds.world(pairs, 4) is False
    f = ['![X0]: (f_a(f_a(X0))=X0)', '![X0]: ((p_r(X0)) <=> (?[Y0]: (Y0=f_a(X0) & p_s(Y0))))', '?[X0]: (p_r(X0))']
    assert small_worlds.world(f, 2)
    assert small_worlds.world([*f, '![X0,X1]: (X0=X1)'], 3) is False
    # a pair of a kind of its own, and pairs of pairs
    f = ['![X0,X1]: (f_first(f_pair(X0,X1))=X0)', '![X0,X1]: (f_second(f_pair(X0,X1))=X1)']
    assert sorted(small_worlds.world(f, 4).size.values()) == [2, 2, 4]
    assert small_worlds.world([*f, '![X0]: (f_first(X0)=f_second(X0))'], 4) is False


def test_examples_are_asked():
    never, always = tool.examples('computer/calls')
    assert never['never.nil_pair'] == '?[Y0,Y1]: (p_apart(f_nil,Y0,Y1))' and 'always.front' in always and 'front_def' in always
    more = tool.examples('computer/traces')[0]
    assert set(never) < set(more) and 'never.trace_no' in more
    assert tool.examples('algebra/bands') == ({}, {})


def test_the_laws_near_a_question():
    laws = {'one': '![X0]: (f_a(X0)=f_b(X0))', 'two': '![X0]: (f_b(f_b(X0))=f_c(X0))', 'far': '![X0]: (f_c(X0)=f_d(X0))'}
    assert set(tool.near('f_a(X)=X', laws, 1)) == {'one'}
    assert set(tool.near('f_a(X)=X', laws, 2)) == {'one', 'two'} == set(tool.near('f_a(X)=X', laws, 5))          # far has f_d, which is rarer than f_c
