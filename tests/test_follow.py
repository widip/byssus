"""What is known to end, asked in Python and in prelude/compiler/follow.chyp, about random programs."""
import random

import pytest

from byssus import ends, follow
from byssus.backed import backend
from byssus.runtime import deeply
from byssus.values import Name

BOXES = ['fst', 'snd', 'fst', 'snd', 'sub', 'add', 'div', 'mod', 'shr', 'lt', 'eq', 'band', 'mul', 'pairp', 'ite', 'run', 'run', 'pev', 'comp', 'dyn', 'checked', 'stop']
SHAPES = frozenset(('pure.shape.list', 'pure.shape.number'))


def program(r, names, deep):
    """A random program. Calls to itself with a part of the input, or with a smaller number, come up often."""
    kind = r.random()
    if deep == 0 or kind < .25:
        return r.choice([('id', 0), ('op', 'fst'), ('op', 'snd'), ('op', r.choice(BOXES)), ('const', r.choice([0, 1, 2, -1, 'word'])),
                         ('const', ('call', Name(r.choice(names)))), ('call', Name(r.choice(names))),
                         ('recursion', (r.choice(sorted(ends.RECURSIONS)), SHAPES))])
    if kind < .45:
        return ('seq', (program(r, names, deep - 1), program(r, names, deep - 1)))
    if kind < .6:
        return ('fork', (program(r, names, deep - 1), program(r, names, deep - 1)))
    if kind < .8:
        test = r.choice([('id', 0), ('op', 'pairp'), pair(('const', 0), ('id', 0), 'lt'), pair(('op', 'fst'), ('op', 'snd'), 'lt'), program(r, names, deep - 1)])
        return ('if', (test, (program(r, names, deep - 1), program(r, names, deep - 1))))
    if kind < .9:
        return pair(program(r, names, deep - 1), ('const', r.choice([1, 2])), r.choice(['sub', 'add', 'div', 'shr', 'mod']))
    return ('seq', (r.choice([('op', 'fst'), ('op', 'snd'), pair(('id', 0), ('const', 1), 'sub')]), ('mcall', Name(r.choice(names)))))


def pair(a, b, box):
    return ('seq', (('fork', (a, b)), ('op', box)))


def programs(seed):
    r = random.Random(seed)
    names = [f'f{i}' for i in range(r.randint(1, 5))]
    codes = {n: program(r, [*names, 'nowhere', *sorted(SHAPES)], r.randint(1, 4)) for n in names}
    return codes, {n: program(r, names, 2) for n in names if r.random() < .3}


def answers(codes, hidden):
    bad, needs = ends.erasable(codes, hidden)
    return bad, needs, ends.not_known_to_end(codes), [ends.look(c, codes, needs, bad, run=run) for c in codes.values() for run in (False, True)]


@pytest.mark.parametrize('part', range(4))
def test_both_languages_say_the_same(part):
    seen = set()
    for seed in range(part * 100, part * 100 + 100):
        case, got = programs(seed), []
        for one in ('python', 'chyp'):
            with backend(one):
                got.append(deeply(lambda: answers(*case)))
        assert got[0] == got[1], seed
        seen |= {why.split(', which ')[-1] for why in got[0][0].values()} | set(got[0][2].values()) | {'needs' for n in got[0][1].values() if n}
    assert len(seen) > 6                        # the programs are not all of one kind


def test_a_value_that_uses_itself_twice_is_given_up():
    """Each step makes the input twice as large. Looking for the program itself in it stops after some steps."""
    twice = ('fork', (('id', 0), ('id', 0)))
    code = ('call', Name('f'))
    for _ in range(60):
        code = ('seq', (twice, code))
    codes = {'f': ('if', (('id', 0), (('seq', (pair(('op', 'fst'), ('id', 0), 'add'), code)), ('id', 0))))}
    big = ('op', 'add')
    for _ in range(60):
        big = ('seq', (twice, big))
    assert ends.not_known_to_end({'f': ('fork', (codes['f'], big))}) == {'f': ends.WHY[1]}


def test_a_program_that_is_too_deep_is_not_known_to_end():
    c = ('id', 0)
    for _ in range(3000):
        c = ('fork', (c, ('id', 0)))
    bad, needs = ends.erasable({'f': c}, {})
    assert bad == {'f': 'is too large to follow'} and needs == {'f': set()}
    assert deeply(lambda: follow.start(c, 0, (0, (1, (0, 0)))))[1][1][0] == 1
