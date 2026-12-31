"""What rewriting/ takes on trust, tried. Needs Chyp in PYTHONPATH.
1. the definitions of rewriting/patterns.chyp, run on random patterns, against another way to say them: two left sides overlap if some term has both forms
2. rewriting/table has the left sides of rules.txt, written here a second time by hand
3. the granted theorem on 3,000 random terms with these 11 rules: two random orders of evaluation, each to its end, give one term
4. a table whose left sides overlap: `orthogonal` is 0, and there two orders do give two results"""
import os
import random
import sys

import pytest

parser = pytest.importorskip('chyp.parser')
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); random.seed(1); sys.setrecursionlimit(10000)


def test_rewriting():
    H = ('hole',)
    app = lambda f, *xs: f if not xs else app(('app', f, xs[0]), *xs[1:])
    con = lambda c: ('con', c)
    # ---- a second way: fill both with fresh names and unify by walking down
    def like(p, q):
        if p == H or q == H: return True
        if p[0] != q[0]: return False
        return p[1] == q[1] if p[0] == 'con' else all(map(like, p[1:], q[1:]))
    def parts(t): return [] if t == H else [t] if t[0] == 'con' else [t, *parts(t[1]), *parts(t[2])]
    def orthogonal(ls): return all(not like(p, x) for i, p in enumerate(ls) for j, q in enumerate(ls) for x in parts(q)[i == j:])
    st = parser.parse('import rewriting.answer.given\n', os.path.join(ROOT, 'x.chyp')); assert all(e[2].endswith('already defined.') for e in st.errors), st.errors
    def run(g, args=()):
        val, todo = dict(zip(g.inputs(), args)), list(g.edges())
        while todo:
            e = next(e for e in todo if all(v in val for v in g.edge_data(e).s)); todo.remove(e); d = g.edge_data(e); a = [val[v] for v in d.s]
            if d.value == 'copy': val.update(dict.fromkeys(d.t, a[0])); continue
            if d.value == 'del': continue
            val[d.t[0]] = box(d.value, a)
        return [val[v] for v in g.outputs()]
    BOX = dict(hole=lambda: H, app=lambda a, b: ('app', a, b), lam=lambda a, b: ('lam', a, b), con=lambda c: ('con', c), like=lambda a, b: like(a, b), rule=lambda l, r: (l, r), none=lambda: (), more=lambda x, l: (x, *l),
               inside=lambda p, q: any(like(p, x) for x in parts(q)), below=lambda p, q: any(like(p, x) for x in parts(q)[1:]), alone=lambda p, R: all(not any(like(p, x) for x in parts(l)) and not any(like(l, x) for x in parts(p)) for l, _ in R),
               orthogonal=lambda R: orthogonal([l for l, _ in R]), all=lambda: True, **{'not': lambda a: not a, 'or': lambda a, b: a or b, 'and': lambda a, b: a and b, 'is': lambda a, b: a == b})
    def box(n, a):
        if n in BOX: return BOX[n](*a)
        if n + '_def' in st.rules: return run(st.rules[n + '_def'].rhs, a)[0]
        return n.split('.', 1)[1] if n.startswith('k.') else n
    names = [n[2:] for n in ('k.split', 'k.when', 'k.pair')]
    def pattern(d): x = random.random(); return H if x < .35 else con(random.choice(names)) if d == 0 or x < .55 else (random.choice(('app', 'app', 'lam')), pattern(d - 1), pattern(d - 1))
    KIND = {'none': 'table', 'more': 'table', 'rule': 'rule'}
    def table(): return tuple((pattern(3), 'r') for _ in range(random.randint(0, 3)))
    tried = 0
    wants = {'alone_none': 'p', 'alone_more': 'pprt', 'orthogonal_more': 'prt', 'like_con': 'cc', 'inside_con': 'pc', 'like_app_con': 'ppc', 'like_con_app': 'cpp', 'like_lam_con': 'ppc', 'like_con_lam': 'cpp'}
    for n, r in st.rules.items():
        if n.startswith(('like_', 'inside_', 'below_', 'alone_', 'orthogonal_', 'is.')):
            kinds = wants.get(n, 'p' * len(r.lhs.inputs()))
            for _ in range(300 if n[:3] != 'is.' else 1):
                a = [dict(p=lambda: pattern(3), c=lambda: random.choice(names), r=lambda: 'r', t=table)[k]() for k in kinds]
                assert run(r.lhs, a) == run(r.rhs, a), (n, a); tried += 1
    print('ok   the definitions,', tried, 'values')
    # ---- 2
    h = lambda n: [H] * n
    mine = {'apply': ('app', ('lam', H, H), H), 'split.pair': app(con('split'), *h(4), app(con('pair'), *h(4))), 'when.left': app(con('when'), *h(5), app(con('left'), *h(3))), 'when.right': app(con('when'), *h(5), app(con('right'), *h(3))),
            'path.refl': app(con('path'), *h(5), app(con('refl'), *h(2))), 'only.unit': app(con('only'), *h(2), con('unit')), 'if.true': app(con('if'), *h(3), con('true')), 'if.false': app(con('if'), *h(3), con('false')),
            'rec.zero': app(con('rec'), *h(3), con('zero')), 'rec.next': app(con('rec'), *h(3), app(con('next'), H)), 'walk.sup': app(con('walk'), *h(4), app(con('sup'), *h(4)))}
    got = {n[5:-4]: run(r.rhs)[0] for n, r in st.rules.items() if n.startswith('left.')}
    assert got == mine and len(run(st.rules['table_def'].rhs)[0]) == 11 and orthogonal(list(mine.values()))
    print('ok   the 11 left sides')
    # ---- 3. terms: ('var', i), ('con', c), ('app', f, a), ('lam', type, body), variables counted from the inside
    def up(t, k=0, by=1): return t if t[0] == 'con' else ('var', t[1] + by * (t[1] >= k)) if t[0] == 'var' else ('lam', up(t[1], k, by), up(t[2], k + 1, by)) if t[0] == 'lam' else ('app', up(t[1], k, by), up(t[2], k, by))
    def put(t, a, k=0):
        if t[0] == 'con': return t
        if t[0] == 'var': return a if t[1] == k else ('var', t[1] - (t[1] > k))
        return ('lam', put(t[1], a, k), put(t[2], up(a), k + 1)) if t[0] == 'lam' else ('app', put(t[1], a, k), put(t[2], a, k))
    def holes(p, t): return [t] if p == H else [] if p[0] == 'con' else holes(p[1], t[1]) + holes(p[2], t[2])
    v0 = ('var', 0)
    RIGHT = {'split.pair': lambda A, B, C, d, A2, B2, a, b: app(d, a, b), 'when.left': lambda A, B, C, d, e, A2, B2, a: app(d, a), 'when.right': lambda A, B, C, d, e, A2, B2, b: app(e, b), 'path.refl': lambda A, a, C, d, b, A2, a2: d, 'only.unit': lambda C, d: d,
             'if.true': lambda C, d, e: d, 'if.false': lambda C, d, e: e, 'rec.zero': lambda C, d, e: d, 'rec.next': lambda C, d, e, n: app(e, n, app(con('rec'), C, d, e, n)),
             'walk.sup': lambda A, B, C, d, A2, B2, a, b: app(d, a, b, ('lam', app(B, a), app(con('walk'), *map(up, (A, B, C, d)), app(up(b), v0)))), 'apply': lambda A, b, a: put(b, a)}
    fits = lambda p, t: p == H or p[0] == t[0] and (p[1] == t[1] if p[0] == 'con' else all(map(fits, p[1:], t[1:])))
    def steps(t, L):
        """every term one step away"""
        out = [RIGHT[n](*holes(p, t)) for n, p in L.items() if fits(p, t)]
        return out + ([(t[0], x, t[2]) for x in steps(t[1], L)] + [(t[0], t[1], x) for x in steps(t[2], L)] if t[0] in ('app', 'lam') else [])
    def end(t, L):
        n = 0
        while s := steps(t, L):
            t = random.choice(s); n += 1
            if n > 60 or len(repr(t)) > 6000: return None, 0
        return t, n
    def term(d, k):
        if d == 0 or random.random() < .15: return ('var', random.randrange(k)) if k and random.random() < .7 else con(random.choice(('unit', 'true', 'zero')))
        n = random.choice(list(mine)); x = random.random()
        if x < .6: return RIGHT_SIDE(mine[n], d, k)
        return ('lam', term(d - 1, k), term(d - 1, k + 1)) if x < .8 else ('app', term(d - 1, k), term(d - 1, k))
    def RIGHT_SIDE(p, d, k):
        return term(d - 1, k) if p == H else p if p[0] == 'con' else ('lam', RIGHT_SIDE(p[1], d, k), RIGHT_SIDE(p[2], d, k + 1)) if p[0] == 'lam' else ('app', RIGHT_SIDE(p[1], d, k), RIGHT_SIDE(p[2], d, k))
    done = most = other = 0
    while done < 3000:
        t = term(2, 0); (a, n), (b, m) = end(t, mine), end(t, mine)
        if a is None or b is None or n == 0: continue
        assert a == b, t
        done += 1; most = max(most, n, m); other += n != m
    print(f'ok   {done} terms, up to {most} steps, {other} of them with ways of different length')
    # ---- 4. choose(x, y) = x and choose(x, y) = y
    bad = {'one': app(con('pair'), H, H), 'two': app(con('pair'), H, H)}; RIGHT.update(one=lambda x, y: x, two=lambda x, y: y)
    assert not BOX['orthogonal'](tuple((l, 0) for l in bad.values()))
    assert len({end(app(con('pair'), con('true'), con('false')), bad)[0] for _ in range(50)}) == 2
    print('ok   with overlapping rules `orthogonal` is 0, and there are two results')
