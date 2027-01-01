"""From a diagram to a program: coding.py and prelude/compiler/coding.chyp say the same, and the program does what the diagram says."""
import random

import pytest

from byssus.backed import as_list, backend
from byssus.coding import code, whole
from byssus.runtime import deeply

ID = ('id', 0)
PROGRAMS = [('op', 'fst'), ('op', 'snd'), ('op', 'add'), ID]                      # what a box may call or quote
BOXES = {'add': lambda a, b: num(a) + num(b), 'mul': lambda a, b: num(a) * num(b), 'cons': lambda a, b: (a, b), 'fst': lambda a: a[0] if type(a) is tuple else 0,
         'snd': lambda a: a[1] if type(a) is tuple else 0, 'ite': lambda t, a, b: a if t != 0 else b}
SIZE = {'add': 2, 'mul': 2, 'cons': 2, 'fst': 1, 'snd': 1, 'ite': 3, 'run': 2}


def num(a):
    return a if type(a) is int else 0


def run(c, v):
    """The program c on the input v."""
    tag, a = c
    if tag == 'seq':
        return run(a[1], run(a[0], v))
    if tag == 'fork':
        return run(a[0], v), run(a[1], v)
    if tag == 'if':
        return run(a[1][0] if run(a[0], v) != 0 else a[1][1], v)
    if tag == 'op':
        return box(a, parts(v, SIZE[a]))
    return v if tag == 'id' else a


def box(name, args):
    if name == 'run':
        return run(args[0], args[1]) if type(args[0]) is tuple and args[0] in PROGRAMS else 0
    return BOXES[name](*args)


def parts(v, n):
    """A tuple of n values is a pair whose second half has the others."""
    out = []
    for _ in range(n - 1):
        v = v if type(v) is tuple else (0, 0)
        out.append(v[0])
        v = v[1]
    return [*out, v]


def together(vs):
    return vs[0] if len(vs) == 1 else (vs[0], together(vs[1:]))


def diagram(r):
    """Random boxes in order, each on wires that are not used yet, the inputs, and what the wires carry for a random input."""
    n = r.randint(1, 4)
    value = {i: r.choice([0, 1, 5, (2, 3), ((1, 0), 7)]) for i in range(n)}
    free, boxes, ins = list(range(n)), [], as_list(range(n))

    def add(what, args, results):
        out = list(range(len(value), len(value) + len(results)))
        value.update(zip(out, results))
        free.extend(out)
        boxes.append((what, (as_list(args), (as_list(out), int(what[0] in ('call', 'prim') and r.random() < .1)))))
        return out

    def take(k):
        while len(free) < k:
            add(('const', 4), [], [4])
        return [free.pop(r.randrange(len(free))) for _ in range(k)]
    for _ in range(r.randint(1, 14)):
        kind = r.choice(['copy', 'copy', 'copy', 'del', 'const', 'quoted', 'choice', 'call', 'prim', 'prim', 'prim'])
        if kind == 'copy':
            a, = take(1)
            add(('copy', 0), [a], [value[a]] * 2)
        elif kind == 'del':
            add(('del', 0), take(1), [])
        elif kind == 'const':
            c = r.randint(0, 3)
            add(('const', c), [], [c])
        elif kind == 'quoted':
            p = r.choice(PROGRAMS)
            add(('quoted', (p, p)), [], [p])
        elif kind == 'choice':                  # as `ite ; run`, with programs that are known or not
            test, x = take(2)
            sides = [add(('quoted', (p, p)), [], [p])[0] if r.random() < .8 else take(1)[0] for p in r.choices(PROGRAMS, k=2)]
            for s in sides:
                if s in free:
                    free.remove(s)
            args = [test, *sides]
            if len(set(args)) < 3 or x in args:
                continue
            f, = add(('prim', 'ite'), args, [box('ite', [value[a] for a in args])])
            free.remove(f)
            add(('prim', 'run'), [f, x], [box('run', [value[f], value[x]])])
        elif kind == 'call':
            args, p = take(r.randint(1, 3)), r.choice([ID, ('op', 'fst')])
            v = run(p, together([value[a] for a in args]))
            add(('call', p), args, parts(v, 2) if type(v) is tuple and r.random() < .5 else [v])
        else:
            name = r.choice(sorted(BOXES))
            args = take(SIZE[name])
            add(('prim', name), args, [box(name, [value[a] for a in args])])
    outs = take(r.randint(1, 3))
    return (as_list(boxes), ins, as_list(outs)), together([value[i] for i in range(n)]), together([value[o] for o in outs])


@pytest.mark.parametrize('part', range(4))
def test_random_diagrams(part):
    shapes = set()
    for seed in range(part * 150, part * 150 + 150):
        asked, given, wanted = diagram(random.Random(seed))
        made = []
        for f in (code, whole):
            for one in ('python', 'chyp'):
                with backend(one):
                    made.append(deeply(lambda: f(*asked)))
        assert made[0] == made[1] and made[2] == made[3], seed
        assert run(made[0], given) == run(made[2], given) == wanted, seed
        shapes |= {tag for tag in ('if', 'fork', 'const', 'run') if repr(tag) in repr(made[0])}
    assert len(shapes) == 4


def test_what_is_used_twice_is_worked_out_once():
    boxes = as_list([(('prim', 'mul'), (as_list([0, 1]), (as_list([2]), 0))), (('copy', 0), (as_list([2]), (as_list([3, 4]), 0))),
                     (('prim', 'add'), (as_list([3, 4]), (as_list([5]), 0)))])
    made = code(boxes, as_list([0, 1]), as_list([5]))
    assert repr(made).count("'mul'") == 1 and run(made, (3, 4)) == 24


def test_a_result_that_nobody_uses():
    """It is left out, unless its box has to run."""
    def made(stays):
        return code(as_list([(('call', ('op', 'fst')), (as_list([0]), (as_list([1]), stays))), (('del', 0), (as_list([1]), (0, 0))),
                             (('const', 7), (0, (as_list([2]), 0)))]), as_list([0]), as_list([2]))
    assert made(0) == ('const', 7) and "'fst'" in repr(made(1)) and run(made(1), (1, 2)) == 7


def test_a_program_that_runs_all_that_is_drawn():
    """Also what is copied before it is erased, a box that gives nothing, what only such a box needs, and a box without a meaning, as `stop`."""
    def call(n, ins, outs):
        return (('call', ('const', n)), (as_list(ins), (as_list(outs), 0)))
    boxes = [call(11, [0], [1]), (('copy', 0), (as_list([1]), (as_list([2, 3]), 0))), (('del', 0), (as_list([2]), (0, 0))), (('del', 0), (as_list([3]), (0, 0))),
             call(12, [], [4]), call(13, [4], []), call(7, [], [5])]
    for one in ('python', 'chyp'):
        with backend(one):
            made = whole(as_list(boxes), as_list([0]), as_list([5]))
            assert all(repr(made).count(n) == 1 for n in ('11', '12', '13')) and run(made, 5) == 7
            made = whole(as_list([*boxes, (('prim', 'nobody'), (0, (0, 0)))]), as_list([0]), as_list([5]))
            assert repr(made).count("'stop'") == 1 and 'nobody' not in repr(made)
