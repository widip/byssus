"""Are the laws of arrays/ true of real arrays? Tries every axiom and every theorem on random ones, and on laws that are false on purpose.

    PYTHONPATH=FOLDER_OF_CHYP python tests/test_arrays.py

A place is a stream of coordinates that is 0 from some point on, so it has room for any number of axes, and a choice of axes is a choice of coordinates, the evens or
the odds for example. An array is a function of places, a sequence is a function of numbers. The operations are plus and times, "the shorter" and plus,
"or" and "and", and products of 2 by 2 matrices, which don't commute. The rules X_make, only_loop and the definition of goes are not tried: differing, apart, moved and breaks are choices
that no program makes. They are true here: two functions that are the same wherever they could differ are the same."""
import os
import random
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'tools'))
from theories import CASES, places

THEORIES = ['arrays/cells', 'arrays/ranks', 'arrays/numbered', 'arrays/tensors', 'arrays/jagged', 'arrays/loops']

INF = float('inf')
Z2 = (0, 0, 0, 0)
RINGS = {
    'numbers': (lambda a, b: a + b, 0, lambda a, b: a * b, lambda r: r.randrange(-5, 6)),
    'roads': (min, INF, lambda a, b: a + b, lambda r: r.choice([INF, 0, 1, 2, 3, 7])),
    'relations': (lambda a, b: a or b, False, lambda a, b: a and b, lambda r: r.random() < .5),
    'matrices': (lambda a, b: tuple(x + y for x, y in zip(a, b)), Z2, lambda a, b: (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3], a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3]),
                 lambda r: tuple(r.randrange(-2, 3) for _ in range(4))),
}


class Fun:
    """an array ('cell'), a sequence ('at'), a change of places ('via') or a map ('give', 'send'): what it is, and what it gives"""

    def __init__(self, kind, f, **more):
        self.kind, self.f = kind, f
        self.__dict__.update(more)

    def __call__(self, x):
        return self.f(x)


class Program:
    """what a loop does with what there is so far and the number of the round"""

    def __init__(self, f):
        self.f = f

    def __call__(self, x, i):
        return self.f(x, i)


class Op:
    def __init__(self, f, unit):
        self.f, self.unit = f, unit


tidy = lambda p: tuple(p[:max((i + 1 for i, x in enumerate(p) if x), default=0)])
coord = lambda p, i: p[i] if i < len(p) else 0


class Lens:
    """the coordinates to(0), to(1), ..., where back(j) is i if j is to(i), or None"""

    def __init__(self, to, back):
        self.to, self.back = to, back

    def get(self, p):
        return tidy([coord(p, self.to(i)) for i in range(len(p) + 1)])

    def put(self, q, p):
        n = max(len(p), self.to(len(q)) + 1)
        return tidy([coord(p, j) if self.back(j) is None else coord(q, self.back(j)) for j in range(n)])


def every(m, k):
    return Lens(lambda i: m * i + k, lambda j: (j - k) // m if j >= k and (j - k) % m == 0 else None)


def nest(x, y):
    return Lens(lambda i: x.to(y.to(i)), lambda j: None if x.back(j) is None else y.back(x.back(j)))


arr, seq, go = (lambda f: Fun('cell', f)), (lambda f: Fun('at', f)), (lambda f: Fun('via', f))


def put_together(k, a, b):
    if isinstance(k, Fun):
        return Fun(k.kind, lambda i: put_together(k(i), a(i), b(i)))
    return k.f(a, b)


def unit(k):
    return Fun(k.kind, lambda i: unit(k(i))) if isinstance(k, Fun) else k.unit


def lifted(which):
    def box(r):
        return Fun(r.kind, lambda i: box(r(i))) if isinstance(r, Fun) else which(r)
    return box


adding, multiply = lifted(lambda r: Op(RINGS[r][0], RINGS[r][1])), lifted(lambda r: Op(RINGS[r][2], None))


def fold(k, s, f, n):
    for i in range(n):
        s = put_together(k, s, f(i))
    return s


visit = lambda s, a: seq(lambda i: a(s[i % len(s)] if s else ()))
total = lambda r, s, a: fold(adding(r), unit(adding(r)), visit(s, a), len(s))
part = lambda x, p, a: arr(lambda q: a(x.put(q, p)))
send = lambda c, x: c(x) if c.kind == 'send' else Fun(c.kind, lambda i: send(c(i), x(i)))
lengths, composing = Op(lambda a, b: a + b, 0), Op(lambda s, t: go(lambda p: s(t(p))), go(lambda p: p))
start = lambda w, n: sum(w(i) for i in range(n))
along = lambda x, l, a: arr(lambda p: l(part(x, p, a))(x.get(p)))
row_folds = lambda k, f, w: seq(lambda i: fold(k, k.unit, lambda j: f(start(w, i) + j), w(i)))


def shrunk(k, f, v, d):
    for i in range(d):
        f = row_folds(k, f, v(i))
    return f


tail = Lens(lambda i: i + 1, lambda j: j - 1 if j else None)


def skip(n):
    return Lens(lambda i: i + n, lambda j: j - n if j >= n else None)


def loop(g, s, n):
    for i in range(n):
        s = g(s, i)
    return s


def by_rows(t, g, e, w):
    return Program(lambda s, i: (s[0] + w(i), t(s[1], loop(moved_by(g, s[0]), e, w(i)))))


moved_by = lambda g, p: Program(lambda x, i: g(x, p + i))
same = lambda x: x
BOXES = {
    'with': put_together, 'none': lambda: 0, 'next': lambda n: n + 1, 'plus': lambda m, n: m + n, 'fold': fold, 'folds': lambda k, s, f: seq(lambda n: fold(k, s, f, n)), 'at': lambda f, i: f(i),
    'flat': lambda x: seq(lambda i: x), 'past': lambda f, m: seq(lambda i: f(m + i)), 'full': same, 'unit': unit, 'turning': same, 'source': lambda c: c.source, 'target': lambda c: c.target, 'send': send,
    'cell': lambda a, p: a(p), 'filled': lambda v: arr(lambda p: v), 'every': lambda l, a: arr(lambda p: l(a(p))), 'give': lambda l, a: l(a), 'move': lambda s, a: arr(lambda p: a(s(p))),
    'via': lambda s, p: s(p), 'unmoved': lambda: composing.unit, 'onto': composing.f, 'reader': lambda x: go(x.get), 'writer': lambda x, p: go(lambda q: x.put(q, p)),
    'axes': same, 'get': lambda x, p: x.get(p), 'put': lambda x, q, p: x.put(q, p), 'absent': lambda: (), 'one': lambda z: z[0], 'other': lambda z: z[1],
    'across': lambda x, a: arr(lambda p: a(x.get(p))), 'slice': part,
    'along': along, 'idle': lambda: Fun('give', same), 'chain': lambda k, l: Fun('give', lambda a: k(l(a))), 'working': lambda x, l: Fun('give', lambda a: along(x, l, a)),
    'whole': lambda: every(1, 0), 'nest': nest,
    'sum.of': adding, 'product.of': multiply, 'adding': adding, 'multiply': multiply, 'size': len, 'nth': lambda s, i: s[i % len(s)] if s else (), 'visit': visit, 'sum': total,
    'on_left': lambda r, x: Fun('send', lambda y: put_together(multiply(r), x, y), source=adding(r), target=adding(r)),
    'on_right_of': lambda r, x: Fun('send', lambda y: put_together(multiply(r), y, x), source=adding(r), target=adding(r)),
    'by.left': lambda r, x: BOXES['on_left'](r, x), 'by.right': lambda r, x: BOXES['on_right_of'](r, x),
    'spot': lambda k, p: Fun('send', lambda a: a(p), source=arr(lambda q: k), target=k),
    'sum_over': lambda r, s: Fun('send', lambda a: total(r, s, a), source=arr(lambda q: adding(r)), target=adding(r)),
    'ever': lambda c, a: arr(lambda p: c(a(p))), 'contract': lambda r, x, s, a: arr(lambda p: total(r, s, part(x, p, a))), 'steady': lambda x, a: arr(lambda p: a(x.put((), p))),
    'planes': lambda x, y, p, a: arr(lambda q: part(x, y.put(q, p), a)),
    'lengths': lambda: lengths, 'composing': lambda: composing, 'start': start, 'starts': lambda w: go(lambda n: start(w, n)), 'table': lambda f: go(f), 'picked': lambda f, s: seq(lambda i: f(s(i))),
    'row_folds': row_folds, 'levels': lambda v: seq(lambda d: go(lambda n: start(v(d), n))), 'shrunk': shrunk, 'tables': lambda k, s, f, v: seq(lambda d: go(lambda n: fold(k, s, shrunk(k, f, v, d), n))),
    'deep': lambda v, d: go(lambda n: [n := start(v(i), n) for i in reversed(range(d))][-1] if d else n), 'yes': lambda: True,
    'later': lambda f: seq(lambda i: f(i + 1)), 'nesting': lambda: Op(nest, every(1, 0)), 'tail': lambda: tail, 'skip': lambda n: skip(n), 'push': lambda i, p: tidy((i, *p)), 'row': lambda i, a: arr(lambda p: a(tidy((i, *p)))),
}
BOXES |= {
    'loop': loop, 'loops': lambda g, s: seq(lambda n: loop(g, s, n)), 'does': lambda g, x, i: g(x, i), 'takes': lambda t, x, y: t(x, y), 'folding': lambda k, f: Program(lambda x, i: put_together(k, x, f(i))),
    'joining': lambda k: Program(lambda x, y: put_together(k, x, y)), 'moved_by': moved_by, 'after': lambda t, r: Program(lambda x, i: t(x, r(i))), 'by_rows': by_rows, 'both': lambda x, y: (x, y),
    'row_loops': lambda g, e, w: seq(lambda i: loop(moved_by(g, start(w, i)), e, w(i))), 'side': lambda a, b: seq(lambda i: (a(i), b(i))),
    'shrinking': lambda k, v: Program(lambda f, i: row_folds(k, f, v(i))),
    'goes': lambda g, h, i: alike(h(i + 1), g(h(i), i), random.Random(i)),
}
BOXES |= {                                                 # a value is read as a function in four ways
    'some_sequences': lambda: seq, 'some_arrays': lambda: arr, 'some_moves': lambda: go, 'some_doings': lambda: (lambda f: Fun('give', f)),
    'value.at': lambda way, f, x: f(x), 'constant': lambda way, x: way(lambda p: x), 'entry.at': lambda way, f, x: f(x), 'entry.all': lambda way, x: way(lambda p: x), 'chaining': lambda way: composing, 'still': lambda way: way(same), 'chained': lambda way, f, g: way(lambda x: f(g(x))),
}
BOXES['follows'] = lambda k, h, f, i: alike(h(i + 1), put_together(k, h(i), f(i)), random.Random(i))


# ------------------------------------------------------------ random values. What a variable stands for is told by the places where it stands: the first of these
WHERE = [(kind, [(box, int(i)) for box, i in (x.rsplit('.', 1) for x in at.split())]) for kind, at in (
    ('apart', 'one.0 other.0'),
    ('lens', 'axes.0 across.0 along.0 contract.1 get.0 nest.0 nest.1 planes.0 planes.1 put.0 reader.0 slice.0 steady.0 working.0 writer.0'),
    ('ring', 'adding.0 sum.of.0 product.of.0 by.left.0 by.right.0 contract.0 multiply.0 on_left.0 on_right_of.0 sum.0 sum_over.0'),
    ('monoid', 'full.0 row_folds.0 shrunk.0 shrinking.0'),
    ('joins', 'after.0 by_rows.0 takes.0'),
    ('program', 'loop.0 loops.0 moved_by.0 row_loops.0 by_rows.1 goes.0 does.0'),
    ('levels', 'deep.0 levels.0 shrunk.2 tables.3 shrinking.1'),
    ('lengths', 'start.0 starts.0 row_folds.2 row_loops.2 by_rows.3'),
    ('shape', 'contract.2 nth.0 size.0 sum.1 sum_over.1 visit.0'),
    ('number', 'deep.1 fold.3 next.0 nth.1 past.1 plus.0 plus.1 push.0 row.0 shrunk.3 skip.0 start.1 at.1 loop.2 moved_by.1 goes.2'),
    ('jump', 'picked.1'),
    ('move', 'move.0 onto.0 onto.1 via.0'),
    ('add', 'spot.0 unit.0 folding.0 joining.0'),
    ('sum_left', 'ever.0'),
    ('map', 'every.0'),
    ('maps', 'along.1 chain.0 chain.1 give.0 working.1'),
    ('place', 'cell.1 get.1 planes.2 push.1 put.1 put.2 slice.1 spot.1 via.1 writer.1'),
    ('planes', 'ever.1'),
    ('array', 'across.1 along.2 cell.0 contract.3 every.1 give.1 move.1 row.1 slice.2 steady.1 sum.2 visit.1'),
    ('sequence', 'at.0 fold.2 folds.2 past.0 picked.0 row_folds.1 shrunk.1 table.0 tables.2 after.1 folding.1 goes.1 side.0 side.1'),
    ('value', 'filled.0 flat.0 fold.1 folds.1 on_left.1 on_right_of.1 by.left.1 by.right.1 send.1 with.1 with.2 loop.1 loops.1 row_loops.1 by_rows.2 does.1 does.2 takes.1 takes.2'))]
ARRAY = {('ever', 1): 'array'}
ROWS = {('fold', 2): 'rows'}
OTHER = {                                                  # the laws where a place holds something else
    'cell_with': {('filled', 0): 'mul'}, 'move_with': {('filled', 0): 'mul'}, 'across_with': {('filled', 0): 'mul'}, 'slice_with': {('filled', 0): 'mul'}, 'visit_with': {('filled', 0): 'add'},
    'visit_ever': ARRAY, 'cell_ever': ARRAY, 'ever_left': ARRAY, 'ever_right': ARRAY, 'fold_spot': ROWS, 'fold_sum': ROWS, 'contract_group': {('with', 1): 'array'}, 'steady_contract': {('with', 1): 'array'}, 'deep_none': {('via', 1): 'number'}, 'does_shrinking': {('does', 1): 'sequence'},
}


def kind_of(name, where):
    special = OTHER.get(name, {})
    return next((special[p] for p in sorted(where) if p in special), None) or next((kind for kind, at in WHERE if where & set(at)), None)


def value(kind, r, ring):
    one = RINGS[ring][3]
    seed = r.randrange(10**9)
    at = lambda what: (lambda i: what(random.Random(f'{seed} {i}')))
    place = lambda r: tidy([r.randrange(3) for _ in range(r.randrange(6))])
    if kind == 'lens':
        return r.choice([every(1, 0), every(2, 0), every(2, 1), every(3, 1), nest(every(2, 1), every(2, 0))])
    if kind == 'apart':
        return r.choice([(every(2, 0), every(2, 1)), (every(2, 1), every(2, 0)), (every(3, 0), every(3, 2)), (nest(every(2, 0), every(2, 0)), every(2, 1))])
    if kind == 'move':
        x, p, n = value('lens', r, ring), place(r), r.randrange(3)
        return r.choice([go(x.get), go(lambda q: x.put(q, p)), go(lambda q: tidy(q[::-1])), go(lambda q: q[n:])])
    if kind == 'maps':                                     # from arrays to arrays, and not cell by cell
        x, n, s = value('lens', r, ring), r.randrange(3), value('shape', r, ring)
        return r.choice([Fun('give', lambda a: arr(lambda p: a(tidy(p[::-1])))), Fun('give', lambda a: arr(lambda p: a(p[n:]))),
                         Fun('give', lambda a: arr(lambda p: total(ring, s, arr(lambda q: a(x.put(q, p))))))])
    if kind == 'map':
        c = one(r)
        return Fun('give', lambda v: put_together(multiply(ring), c, v))
    return {
        'ring': lambda: ring, 'add': lambda: adding(ring), 'mul': lambda: multiply(ring), 'monoid': lambda: r.choice([adding(ring), Op(lambda a, b: a + b, ())]), 'place': lambda: place(r), 'value': lambda: one(r),
        'array': lambda: arr(at(one)), 'sequence': lambda: seq(at(one)), 'number': lambda: r.randrange(5),
        'rows': lambda: seq(lambda i: arr(lambda p: at(one)((i, p)))), 'planes': lambda: arr(lambda q: arr(lambda p: at(one)((q, p)))), 'shape': lambda: [place(r) for _ in range(r.randrange(5))],
        'lengths': lambda: seq(at(lambda r: r.randrange(4))), 'levels': lambda: seq(lambda d: seq(lambda i: at(lambda r: r.randrange(3))((d, i)))),
        'program': lambda: Program(lambda x, i, c=[one(r) for _ in range(5)]: put_together(adding(ring), put_together(multiply(ring), x, c[i % 5]), c[-1 - i % 3])),
        'joins': lambda: Program(lambda x, y, c=one(r): put_together(adding(ring), put_together(multiply(ring), x, c), y)), 'sum_left': lambda: BOXES['on_left'](ring, one(r)), 'jump': lambda: go(at(lambda r: r.randrange(9))),
    }[kind]()


def alike(a, b, r):
    if isinstance(a, Lens):
        return all(a.to(i) == b.to(i) for i in range(6))
    if isinstance(a, Op):                                   # on what it can put together
        return alike(a.unit, b.unit, r) and a.f is b.f
    if not isinstance(a, Fun):
        return a == b
    if a.kind != b.kind:
        return False
    for _ in range(4):
        p = r.randrange(5) if a.kind == 'at' or getattr(a, 'numbers', 0) else tidy([r.randrange(3) for _ in range(r.randrange(6))])
        try:
            x, y = a(p), b(p)
        except TypeError:                                   # a change of places that takes a number
            p = r.randrange(5)
            x, y = a(p), b(p)
        if not alike(x, y, r):
            return False
    return True


def run(t, env):
    return env[t[1]] if t[0] == 'v' else BOXES[t[0]](*(run(x, env) for x in t[1:]))


def true(theory, name, left, right, times=120):
    kinds = {v: kind_of(name, where) for v, where in places(left, right).items()}
    assert all(kinds.values()), f'{theory}, {name}: nothing tells what a variable stands for'
    for n in range(times):
        r = random.Random(f'{name} {n}')
        ring = r.choice(list(RINGS))
        env = {v: value(kind, r, ring) for v, kind in kinds.items()}
        if any(kind == 'monoid' and env[v].unit == () for v, kind in kinds.items()):          # texts: an operation that doesn't commute
            texts = {'value': (1, 2), 'sequence': seq(lambda i, s=r.randrange(9): (i, s))}
            env = {v: texts.get(kinds[v], x) for v, x in env.items()}
        if not alike(run(left, env), run(right, env), r):
            return False
    return True


def laws():
    for theory in THEORIES:
        for name, (left, right) in CASES[theory].equations.items():
            if not name.endswith('_make') and name not in ('only_loop', 'goes', 'on_left', 'on_right_of', 'apart', 'differing', 'moved', 'chain', 'idle'):          # the last two are maps of core/rings with another name
                yield theory, name, left, right


def read(text, letters):
    """a side of an equation, as tools/theories.py has it"""
    tok = re.findall(r'[\w.]+|[(),]', text)

    def term():
        t = tok.pop(0)
        if t.isupper():
            return 'v', letters.setdefault(t, len(letters))
        inside = []
        if tok and tok[0] == '(':
            while tok.pop(0) != ')':
                inside.append(term())
                if tok[0] == ')':
                    tok.pop(0)
                    break
        return t, *inside
    return term()


def sides(equation):
    letters = {}
    return [read(x, letters) for x in equation.split(' = ')]


FALSE = [
    ('arrays/cells', 'move_move', 'move(S, move(T, A)) = move(onto(S, T), A)'),
    ('arrays/cells', 'slice_across', 'slice(axes(X), P, across(axes(X), A)) = filled(cell(A, P))'),
    ('arrays/ranks', 'along_chain', 'along(axes(X), chain(K, L), A) = along(axes(X), L, along(axes(X), K, A))'),
    ('arrays/ranks', 'along_working', 'along(X, working(Y, L), A) = along(nest(Y, X), L, A)'),
    ('arrays/tensors', 'times_sum', 'with(multiply(R), X, sum(R, S, A)) = sum(R, S, with(filled(multiply(R)), A, filled(X)))'),
    ('arrays/tensors', 'steady_contract', 'contract(R, X, S, with(filled(multiply(R)), B, A)) = with(filled(multiply(R)), B, contract(R, X, S, A))'),
    ('arrays/tensors', 'contract_across', 'contract(R, axes(X), S, across(axes(X), A)) = across(axes(X), A)'),
    ('arrays/jagged', 'jagged_fold', 'fold(full(K), S, F, start(W, N)) = fold(full(K), S, row_folds(K, F, W), start(W, N))'),
    ('arrays/jagged', 'any_depth', 'fold(full(K), S, F, via(deep(V, D), N)) = fold(full(K), S, shrunk(K, F, V, next(D)), N)'),
    ('arrays/loops', 'rows_once', 'loop(by_rows(T, G, E, W), both(none, S), N) = both(start(W, N), loop(after(T, row_loops(G, S, W)), S, N))'),
    ('arrays/loops', 'rows_flat', 'loop(by_rows(joining(full(K)), folding(full(K), F), E, W), both(none, S), N) = both(start(W, N), loop(folding(full(K), F), S, start(W, N)))'),
    ('arrays/numbered', 'rank_row', 'cell(along(skip(next(N)), L, A), push(I, P)) = cell(along(skip(N), L, A), P)'),
]


def test_laws():
    wrong = [law[1] for law in laws() if not true(*law)]
    assert not wrong, wrong


def test_false_laws_are_found():
    missed = [e for t, n, e in FALSE if true(t, n, *sides(e))]
    assert not missed, missed


if __name__ == '__main__':
    test_laws()
    test_false_laws_are_found()
    print(len(list(laws())), 'laws, 120 times each: none is false.', len(FALSE), 'false ones: all found')
