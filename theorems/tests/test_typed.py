"""What rewriting/calls, rewriting/typed and rewriting/ends take on trust, tried. Needs Chyp in PYTHONPATH.
1. each definition and each fact about our types, run on random types, terms and tables, against the same notions written here a second time
2. tables that can go on for ever are not `safe`: `fix`, a call on something larger, two inputs that decide, a constructor on a function from its own type
3. `no_overlap` on random tables, against the overlaps of rewriting/patterns.chyp
4. the granted theorem on random typed terms with these rules: two random orders of evaluation come to an end, and to the same term"""
import glob
import os
import random
import re

import pytest

parser = pytest.importorskip('chyp.parser')
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
st = parser.parse('import rewriting.ends.given\n', os.path.join(ROOT, 'x.chyp')); assert all(e[2].endswith('already defined.') for e in st.errors), st.errors
rnd = random.Random(1)
# ---- types: ('to', A, B), ('by', A, B), ('less', A), ('t.nat',), ...
LEAF = [('t.nat',), ('t.bool',), ('t.a',), ('t.b',), ('t.c',)]
def bad(op, t): return ('no ' + op, t)                   # what has no meaning is no other thing
def arrow(t): return t[0] in ('to', 'by')
def inside(s, t): return s == t or any(inside(s, x) for x in t[1:])
def end(t): return end(t[2]) if arrow(t) else t
def ins(t): return [t[1], *ins(t[2])] if arrow(t) else []
def bys(t): return (t[0] == 'by') + bys(t[2]) if arrow(t) else 0
def smaller(t): return ('to', ('less', t[1]), t[2]) if t[0] == 'by' else ('to', t[1], smaller(t[2])) if t[0] == 'to' else bad('smaller', t)
def fits(a, b): return a == b or a == ('less', b)
# ---- terms: ('var', n), ('con', n), ('again', n), ('app', f, x). A name is a text, and KIND gives its type
def kind(n): return KIND[n]
def typ(t):
    if t[0] == 'app': f = typ(t[1]); return f[2] if arrow(f) else bad('out', f)
    return smaller(kind(t[1])) if t[0] == 'again' else kind(t[1])
def well(t):
    if t[0] != 'app': return True
    f = typ(t[1]); return well(t[1]) and well(t[2]) and arrow(f) and fits(typ(t[2]), f[1])
def spine(t): return (*spine(t[1]), t[2]) if t[0] == 'app' else (t,)
def makes(n): return n in CONS
def good(n): k = kind(n); return makes(n) and 'by' not in str(k) and all(x == end(k) or not inside(end(k), x) for x in ins(k))
def maker(t): h, *xs = spine(t); return h[0] == 'con' and good(h[1]) and all(x[0] == 'var' for x in xs)
def starts(t):
    h, *xs = spine(t)
    if h[0] != 'con' or makes(h[1]) or bys(kind(h[1])) > 1: return False
    k = kind(h[1])
    for x in xs:
        if not arrow(k) or not (kind(x[1]) == k[1] if x[0] == 'var' else k[0] == 'by' and maker(x)): return False
        k = k[2]
    return True
def leaves(t): return leaves(t[1]) + leaves(t[2]) if t[0] == 'app' else [t]
def known(l, r): return all(('var', n) in leaves(l) if w == 'var' else maker((w, n)) if w == 'con' else n == spine(l)[0][1] for w, n in leaves(r))
def mark(t):
    h, *xs = spine(t)
    for x in xs[::-1]:
        if x[0] != 'var': return spine(x)[0][1]
def fair(l, r): return starts(l) and well(l) and well(r) and known(l, r) and fits(typ(r), typ(l))
def safe(T): return all(fair(*x) for x in T)
def later(l, m):
    f, g = spine(l)[0][1], spine(m)[0][1]
    if f != g: return ORDER[f] < ORDER[g]
    return mark(l) is not None and mark(m) is not None and ORDER[mark(l)] < ORDER[mark(m)]
def ordered(T): return all(later(T[i][0], T[i + 1][0]) for i in range(len(T) - 1))
H = ('hole',)
def holes(t): return H if t[0] == 'var' else t if t[0] == 'con' else ('app', holes(t[1]), holes(t[2])) if t[0] == 'app' else bad('holes', t)
BETA = ('app', ('lam', H, H), H)
def drawn(T): return [*((holes(l), r) for l, r in T), (BETA, 'put')]
def like(p, q): return p == H or q == H or p[0] == q[0] and (p[1] == q[1] if p[0] == 'con' else all(map(like, p[1:], q[1:])))
def pieces(t): return [] if t == H else [t] if t[0] == 'con' else [t, *pieces(t[1]), *pieces(t[2])]
def orthogonal(R): return all(not like(p, x) for i, (p, _) in enumerate(R) for j, (q, _) in enumerate(R) for x in pieces(q)[i == j:])
# ---- the boxes, and the diagrams of Chyp
C2 = lambda n: lambda a, b: (n, a, b)
BOX = dict(to=C2('to'), by=C2('by'), less=lambda a: ('less', a), end=end, once=lambda t: bys(t) <= 1, flat=lambda t: bys(t) == 0, picks=lambda t: t[0] == 'by', part=lambda a, s: a == s or not inside(s, a), builds=lambda t, s: all(a == s or not inside(s, a) for a in ins(t)),
           out=lambda t: t[2] if arrow(t) else bad('out', t), fits=fits, smaller=smaller, kind=kind, type=typ, well=well, var=lambda n: ('var', n), con=lambda n: ('con', n), again=lambda n: ('again', n), app=C2('app'), makes=makes, maker=maker, starts=starts, holds=lambda t, n: ('var', n) in leaves(t),
           head=lambda t: spine(t)[0][1], mark=mark, known=known, fair=fair, safe=safe, later=later, ordered=ordered, before=lambda a, b: a is not None and b is not None and ORDER[a] < ORDER[b], holes=holes, drawn=drawn, hole=lambda: H, lam=C2('lam'), put=lambda: 'put', orthogonal=orthogonal,
           rule=lambda l, r: (l, r), none=lambda: [], more=lambda x, T: [x, *T], all=lambda: True, **{'in': lambda t: t[1] if arrow(t) else bad('in', t), 'not': lambda a: not a, 'and': lambda a, b: a and b, 'or': lambda a, b: a or b, 'is': lambda a, b: a == b})
def box(n, a):
    if n in BOX: return BOX[n](*a)
    if n + '_def' in st.rules: return run(st.rules[n + '_def'].rhs, a)[0]
    return n if n[:2] in ('c.', 'v.') else (n, *a)
def run(g, args=()):
    val, todo = dict(zip(g.inputs(), args)), list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s)); todo.remove(e); d = g.edge_data(e); a = [val[v] for v in d.s]
        if d.value == 'copy': val.update(dict.fromkeys(d.t, a[0]))
        elif d.value != 'del': val[d.t[0]] = box(d.value, a)
    return [val[v] for v in g.outputs()]
KIND = {}
for n, r in st.rules.items():
    if n.startswith('kind.'): KIND[('' if n[5:7] == 'v.' else 'c.') + n[5:]] = run(r.rhs)[0]
CONS = {'c.' + n[6:] for n, r in st.rules.items() if n.startswith('makes.') and run(r.rhs)[0]}
TABLE = run(st.rules['rules_def'].rhs)[0]
pairs = [n[7:].split('.') for n in st.rules if n.startswith('before.')]; ORDER = {}
for _ in pairs:
    for a, b in pairs: ORDER.setdefault('c.' + a, 0); ORDER['c.' + b] = max(ORDER.get('c.' + b, 0), ORDER['c.' + a] + 1)
for i, n in enumerate(KIND): ORDER.setdefault(n, 100 + i)
SIG = {'to': 'TT', 'by': 'TT', 'less': 'T', 'in': 'T', 'out': 'T', 'smaller': 'T', 'fits': 'TT', 'once': 'T', 'flat': 'T', 'picks': 'T', 'end': 'T', 'builds': 'TT', 'part': 'TT', 'type': 'X', 'var': 'N', 'con': 'N', 'kind': 'N', 'again': 'N', 'well': 'X', 'head': 'X', 'mark': 'X', 'maker': 'X', 'makes': 'N',
       'starts': 'X', 'holds': 'XN', 'known': 'XX', 'fair': 'XX', 'safe': 'R', 'later': 'XX', 'before': 'NN', 'ordered': 'R', 'holes': 'X', 'drawn': 'R', 'app': 'XX', 'rule': 'XX', 'more': 'UR', 't.both': 'TT', 't.either': 'TT', 't.list': 'T', 'is': 'NN'}
def a_type(d): return rnd.choice(LEAF) if d == 0 or rnd.random() < .3 else (lambda n: (n, *(a_type(d - 1) for _ in range(1 if n in ('t.list', 'less') else 2))))(rnd.choice(['to', 'to', 'by', 'less', 't.both', 't.either', 't.list']))
def a_name(): return rnd.choice(list(KIND))
def a_term(d): return (rnd.choice(('var', 'con', 'again')), a_name()) if d == 0 or rnd.random() < .3 else ('app', a_term(d - 1), a_term(d - 1))
def changed(t): return t if rnd.random() < .7 else (t[0], rnd.choice([n for n in KIND if n[0] == t[1][0]])) if t[0] != 'app' else ('app', changed(t[1]), changed(t[2]))
def a_rule(): return tuple(map(changed, rnd.choice(TABLE))) if rnd.random() < .8 else (a_term(2), a_term(2))
def a_table(): return [a_rule() for _ in range(rnd.randint(0, 3))]
def inputs(g):
    out = []
    for v in g.inputs():
        seen = [v]; k = None
        while seen and k is None:
            u = seen.pop()
            for e in g.out_edges(u):
                d = g.edge_data(e)
                if d.value == 'copy': seen += d.t
                elif d.value != 'del' and d.value in SIG: k = SIG[d.value][list(d.s).index(u)]
        out.append(k)
    return out


def test_definitions():
    tried = 0
    core = {n for f in glob.glob(os.path.join(ROOT, 'core/*/[gs]*.chyp')) for n in re.findall(r'(?m)^rule (\S+)', open(f).read())}      # tests/test_core.py tries those
    for n, r in st.rules.items():
        if n in core or n.endswith('_def') or n.split('.')[0] in ('dup', 'drop') or re.match(r'like|below|inside|alone|orthogonal|stays|same_|confluent|ending|last_is|no_overlap|copy|or_|huntington|excluded', n): continue
        kl, kr = inputs(r.lhs), inputs(r.rhs); ks = [a or b or 'T' for a, b in zip(kl, kr)]
        if n == 'is_same': ks = ['N']
        for _ in range(200 if ks else 1):
            a = [dict(T=lambda: a_type(2), N=a_name, X=lambda: rnd.choice([a_term(2), changed(rnd.choice(TABLE)[0]), changed(rnd.choice(TABLE)[1])]), R=a_table)[k]() for k in ks]
            assert run(r.lhs, a) == run(r.rhs, a), (n, a); tried += 1
    assert len(TABLE) == 19 and safe(TABLE) and ordered(TABLE) and orthogonal(drawn(TABLE))
    print('ok  ', tried, 'values')


def test_rules_that_go_on():
    con, var, again = (lambda n: ('con', n)), (lambda n: ('var', n)), (lambda n: ('again', n))
    app = lambda f, *xs: app(('app', f, xs[0]), *xs[1:]) if xs else f
    nat = ('t.nat',); less = ('less', nat); s, zero = con('c.succ'), con('c.zero')
    old = dict(KIND); D = ('t.loop',)
    KIND.update({'c.fix': ('to', ('to', nat, nat), nat), 'v.g': ('to', nat, nat), 'c.up': ('by', nat, nat), 'c.two': ('by', nat, ('by', nat, nat)), 'v.k': nat, 'v.i': less, 'v.j': less, 'c.first': ('to', nat, ('by', nat, nat)), 'c.fold': ('to', ('to', D, nat), D), 'c.open': ('by', D, ('to', nat, nat)), 'v.d': ('to', D, nat)})
    CONS.add('c.fold')
    try:
        assert not fair(app(con('c.fix'), var('v.g')), app(var('v.g'), app(again('c.fix'), var('v.g'))))                 # fix g = g (fix g)
        assert not fair(app(con('c.fix'), var('v.g')), app(var('v.g'), app(con('c.fix'), var('v.g'))))
        assert not fair(app(con('c.up'), app(s, var('v.i'))), app(again('c.up'), app(s, var('v.i'))))                    # up (succ i) = up (succ i)
        assert not fair(app(con('c.two'), app(s, var('v.i')), var('v.k')), app(again('c.two'), var('v.i'), app(s, var('v.k'))))   # two inputs decide
        assert not fair(app(con('c.first'), app(s, var('v.i')), var('v.k')), app(again('c.first'), var('v.k'), var('v.i')))      # the input that doesn't decide
        assert not fair(app(con('c.open'), app(con('c.fold'), var('v.d')), var('v.k')), app(var('v.d'), app(con('c.fold'), var('v.d'))))   # a type that takes itself
        assert not fair(app(con('c.up'), var('v.i')), app(again('c.up'), var('v.i')))                                    # a variable that says it is smaller
        assert fair(app(con('c.up'), app(s, var('v.i'))), app(s, app(again('c.up'), var('v.i'))))
    finally:
        KIND.clear(); KIND.update(old); CONS.discard('c.fold')


def test_no_overlap():
    both = bad = 0
    for _ in range(4000):
        T = [(l, r) for l, r in rnd.sample(TABLE, rnd.randint(1, 6))]
        if rnd.random() < .7: T.sort(key=lambda x: TABLE.index(x))
        if rnd.random() < .5: T = [tuple(map(changed, x)) for x in T]
        if rnd.random() < .3: i = rnd.randrange(len(T)); T.insert(i, T[i])
        if safe(T) and ordered(T): both += 1; assert orthogonal(drawn(T)), T
        elif not orthogonal(drawn(T)): bad += 1
    assert both > 500 and bad > 500
    print('ok  ', both, 'tables with no overlap,', bad, 'with one, all refused')


# ---- typed terms: ('var', i) counts from the inside, ('con', c), ('app', f, x), ('lam', type, body)
def up(t, k=0): return t if t[0] == 'con' else ('var', t[1] + (t[1] >= k)) if t[0] == 'var' else ('lam', t[1], up(t[2], k + 1)) if t[0] == 'lam' else ('app', up(t[1], k), up(t[2], k))
def put(t, a, k=0):
    if t[0] == 'con': return t
    if t[0] == 'var': return a if t[1] == k else ('var', t[1] - (t[1] > k))
    return ('lam', t[1], put(t[2], up(a), k + 1)) if t[0] == 'lam' else ('app', put(t[1], a, k), put(t[2], a, k))
def match(p, t, env):
    if p[0] == 'var': env[p[1]] = t; return True
    return p[0] == t[0] and (p[1] == t[1] if p[0] == 'con' else match(p[1], t[1], env) and match(p[2], t[2], env))
def fill(r, env): return env[r[1]] if r[0] == 'var' else ('con', r[1]) if r[0] == 'again' else r if r[0] == 'con' else ('app', fill(r[1], env), fill(r[2], env))
def steps(t):
    out = [put(t[1][2], t[2])] if t[0] == 'app' and t[1][0] == 'lam' else []
    for l, r in TABLE:
        env = {}
        if match(l, t, env): out.append(fill(r, env))
    return out + ([('lam', t[1], x) for x in steps(t[2])] if t[0] == 'lam' else [('app', x, t[2]) for x in steps(t[1])] + [('app', t[1], x) for x in steps(t[2])] if t[0] == 'app' else [])
def plain(t): return plain(t[1]) if t[0] == 'less' else ('to', *map(plain, t[1:])) if arrow(t) else (t[0], *map(plain, t[1:]))
def solve(p, t, env): return env.setdefault(p[0], t) == t if p[0] in ('t.a', 't.b', 't.c') else p[0] == t[0] and all(solve(x, y, env) for x, y in zip(p[1:], t[1:]))
def inst(p, env): return env.setdefault(p[0], small_type(1)) if p[0] in ('t.a', 't.b', 't.c') else (p[0], *(inst(x, env) for x in p[1:]))
def small_type(d): return rnd.choice([('t.nat',), ('t.bool',)]) if d == 0 or rnd.random() < .5 else (lambda n: (n, *(small_type(d - 1) for _ in range(1 if n == 't.list' else 2))))(rnd.choice(['to', 't.both', 't.either', 't.list']))
def constant(c, env): return ('con', c)
def make(a, g, d):
    """a term of type a, with the variables of g"""
    ways = [('var', i) for i, b in enumerate(g) if b == a]
    if ways and rnd.random() < .5: return rnd.choice(ways)
    if d <= 0 or rnd.random() < .35:
        if a[0] == 'to': return ('lam', a[1], make(a[2], [a[1], *g], d))
        env = {}; c = rnd.choice([n for n in CONS if solve(end(plain(KIND[n])), a, {})]); solve(end(plain(KIND[c])), a, env)
        t = constant(c, env)
        for x in ins(plain(KIND[c])): t = ('app', t, make(inst(x, env), g, d - 1))
        return t
    if rnd.random() < .25: b = small_type(1); return ('app', ('lam', b, make(a, [b, *g], d - 1)), make(b, g, d - 1))
    f = rnd.choice([n for n in KIND if n[0] == 'c' and n not in CONS and solve(end(plain(KIND[n])), a, {})]); env = {}; solve(end(plain(KIND[f])), a, env)
    t = constant(f, env)
    for x in ins(plain(KIND[f])): t = ('app', t, make(inst(x, env), g, d - 1))
    return t
def size(t): return 1 if t[0] in ('var', 'con') else size(t[2]) + 1 if t[0] == 'lam' else size(t[1]) + size(t[2])


def test_typed_terms_end():
    done = most = other = skipped = 0
    while done < 1500:
        t = make(small_type(1), [], 2); ends = []
        for _ in range(2):
            u, n = t, 0
            while size(u) < 400 and n < 400 and (s := steps(u)): u = rnd.choice(s); n += 1
            ends.append((u, n) if not steps(u) else None)
        if None in ends or ends[0][1] == 0: skipped += None in ends; continue
        assert ends[0][0] == ends[1][0], t
        done += 1; most = max(most, ends[0][1], ends[1][1]); other += ends[0][1] != ends[1][1]
    assert skipped < done / 50
    print('ok  ', done, 'typed terms, up to', most, 'steps,', other, 'with ways of different length,', skipped, 'given up as too long')
