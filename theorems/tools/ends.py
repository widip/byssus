"""Writes unification/ends: which programs of the proof end, and that their answers can be copied, from one rule for each program that calls itself.

    PYTHONPATH=FOLDER_OF_CHYP:tools python tools/ends.py      run in the folder of the library, once, before the rules leave the files programs.chyp"""
import re, glob, os, sys
import shorten as S
import chyp.parser as CP
from chyp.matcher import find_iso, match_rule
from chyp.rewrite import rewrite
from chyp.term import graph_to_term as T
P = 'unification/'
CORE = {'covers': 'both halves of the term', 'equations': 'the rest of the list', 'pairs': 'the rest of the list', 'term.apply.from': 'both halves of the term', 'term.count': 'both halves',
        'term.differ.from': 'the first halves, then the second ones', 'term.look': 'the rest of the substitution', 'term.occurs.from': 'one half, then the other', 'term.size': 'both halves',
        'unify.loop': 'one round less, and it stops at 0 (unify starts it with one more round than there are variables)'}
code = 'import unification.answer.programs\nimport unification.substitutions.programs\nrule copy_run : run ; copy = copy * copy ; id * sw * id ; run * run\nrule del_run : run ; del = del * del\n'
code = S.inline(code, set()) + re.sub('^import', '#mport', code, flags=re.M); 
names = set()
def first(m):
    if m[1] in names: return ''
    names.add(m[1]); return m[0]
code = re.sub(r'^rule (\S+)\s*:.*(?:\n\s+.*)*\n', first, code, flags=re.M)
st = CP.parse(code, 'here.chyp'); assert not st.errors, st.errors[:3]
R = st.rules; src = {}
files = sorted(glob.glob(P + '*/programs.chyp'))
for f in files:
    for m in re.finditer(r'^rule (\S+)\s*:(.*(?:\n\s+.*)*)\n', open(f).read(), re.M): src[m[1]] = (f, m[0])
dup, drop = {}, {}; todo = {'drop': {}, 'dup': {}}
for n, r in R.items():
    k = S.shape(r)
    if not k or n in ('copy_run', 'del_run'): continue
    if n in src and not k[1].startswith('quote.') and k[1] != 's.no': todo[k[0]][k[1]] = n
    else: (dup if k[0] == 'dup' else drop).setdefault(k[1], n)
print(len(todo['drop']), 'boxes that end,', len(todo['dup']), 'to copy')
WHERE = ('tree.where.from', 'down.where.from')
for x in CORE: drop[x] = todo['drop'].pop(x)
for x in WHERE: drop[x] = 'del_' + x
quoted = {}                                                    # quote.Y * id ; run = Y
for n, r in R.items():
    es = sorted(r.lhs.edge_data(e).value for e in r.lhs.edges())
    if len(es) == 2 and es[1] == 'run' and es[0].startswith('quote.') or len(es) == 2 and es[0].startswith('quote.') and 'run' in es: quoted[[x for x in es if x != 'run'][0]] = n
out = []; texts = []
sim = lambda u: 'simp(' + ', '.join(['+nodefs', *sorted(u)]) + ')'
def one(rule, g, at=None):
    for m in match_rule(R[rule], g):
        if at is None or at in m.edge_image(): return rewrite(R[rule], m)
def end(x, busy=()):
    if x in drop: return
    if x in busy: raise SystemExit(f'{x} calls itself: {busy}')
    n = todo['drop'].get(x, 'del_' + x); A = CP.parse(f'gen {x} : {len(R[x + "_def"].lhs.inputs())} -> 1\ngen del : 1 -> 0\nlet g = {x} ; del').graphs['g']
    steps = []; g = None
    for m in match_rule(R[x + '_def'], A): g = rewrite(R[x + '_def'], m); break
    steps.append((g, x + '_def'))
    for _ in range(300):
        for e in g.edges():                                    # a text that nobody uses can be discarded
            d = g.edge_data(e)
            if d.value.startswith('quote.') and d.value not in drop: drop[d.value] = 'drop_' + d.value; texts.append(d.value)
        for e in g.edges():                                    # boxes that are erased and not known to end: show that first
            b = g.edge_data(e).value
            if b not in drop and b not in ('run', 'copy', 'del') and b + '_def' in R: end(b, (*busy, x))
        h = S.simp(g, {}, drop)
        if h[1]: g = h[0]; steps.append((g, sim(h[1])))
        if all(g.edge_data(e).value == 'del' for e in g.edges()): break
        for e in g.edges():
            d = g.edge_data(e); o = [x_ for x_ in g.out_edges(d.t[0])] if d.t else []
            if d.value == 'run' and o and g.edge_data(o[0]).value == 'del':
                by = g.edge_data(list(g.in_edges(d.s[0]))[0]).value if g.in_edges(d.s[0]) else None
                if by == 'ite': rule = 'run_ite'
                elif by in quoted: rule = quoted[by]
                else: raise SystemExit(f'{x}: run of {by}')
                h = None
                for m in match_rule(R[rule], g):
                    if list(d.t)[0] in m.vertex_map.values(): h = rewrite(R[rule], m); break
                g = h; steps.append((g, rule)); break
        else: raise SystemExit(f'{x}: stuck at {T(g)}')
    drop[x] = n; k = len(A.inputs())
    out.append((n, f'{x} ; del', ' * '.join(['del'] * k) or 'id0', steps))
for x in list(todo['drop']): end(x)
extra = [o for o in out if o[0] not in src]
print('ends', len(out), 'steps', sum(len(o[3]) for o in out), 'more', len(extra))
# ---------------------------------------------- copies
dup['run'] = 'copy_run'; cop = []; twice = []
fake = object.__new__(S.File); fake.dup, fake.drop = dup, drop
def copies(x):
    if x in dup: return
    n = todo['dup'].get(x, 'copy_' + x); D = R[x + '_def'].rhs; r = R[n] if n in R else None
    for e in D.edges():
        b = D.edge_data(e).value
        if b.startswith('quote.') and b not in dup: dup[b] = 'dup_' + b; twice.append(b)
        if b not in dup and b != 'copy' and b + '_def' in R and b != x: copies(b)
    k = len(R[x + '_def'].lhs.inputs())
    A = CP.parse(f'gen {x} : {k} -> 1\ngen copy : 1 -> 2\nlet g = {x} ; copy').graphs['g']; Z = r.rhs if r else CP.parse(f'gen {x} : {k} -> 1\ngen copy : 1 -> 2\nlet g = ' + ' * '.join(['copy'] * k) + f' ; sw[{", ".join(map(str, [*range(0, 2 * k, 2), *range(1, 2 * k, 2)]))}] ; {x} * {x}').graphs['g']
    m = next(iter(match_rule(R[x + '_def'], A))); a1 = rewrite(R[x + '_def'], m)
    z1 = rewrite(R[x + '_def'], next(iter(match_rule(R[x + '_def'], Z)))); z2 = rewrite(R[x + '_def'], next(iter(match_rule(R[x + '_def'], z1))))
    s = S.File.short(fake, a1, z2)
    if s is None: print({D.edge_data(e).value for e in D.edges()} - set(dup)); raise SystemExit(f'{x}: copies do not meet')
    dup[x] = n; cop.append((n, x, r, a1, s, z2, z1, Z))
for x in list(todo['dup']): copies(x)
M = S.Moves('turn.1.1'); 
for c in cop:
    for y in c[4]:
        if len(y) == 2 and y[1][0] == 'move': _, v, a, b, e, l = y[1]; M.uses[(b - a, e - b, l)] += 1
M.decide()
proof = ['import unification.ends.given', '', *M.text()]
for n, x, r, a1, s, z2, z1, Z in cop:
    L = [(T(a1), x + '_def')]; h = None
    for y in s:
        if y == ('last',): continue
        g, w = y
        if w[0] == 'simp': L.append((T(g) if g else T(z2), sim(w[1])))
        else:
            _, v, a, b, e, l = w; h = g if h is None else h
            todo_ = [(a, b, e, l)] if (b - a, e - b, l) in M.keep or (b - a) * (e - b) == 1 else [(k, k + 1, k + 2, l and k + 2 == e) for t in range(e - b) for k in range(b + t - 1, a + t - 1, -1)]
            for a, b, e, l in todo_: h = S.swapped(h, v, a, b, e); L.append((T(h), M.name(b - a, e - b, l)))
    if s: L[-1] = (T(z2), L[-1][1])
    L += [(T(z1), f'-{x}_def'), (T(Z), f'-{x}_def')]
    proof.append(f'rewrite {n} :\n  {x} ; copy\n' + '\n'.join(f'  = {t} by {w}' for t, w in L))
for n, l, r, steps in out:
    L = [(T(g) or 'id0', w) for g, w in steps]; L[-1] = (r, L[-1][1])
    proof.append(f'rewrite {n} :\n  {l}\n' + '\n'.join(f'  = {t} by {w}' for t, w in L))
says = ['import unification.ends.given', '', '# Each of these programs is made from the ones that given.chyp speaks of. It ends, and its answer can be copied.']
says += [f'rule {n} : {x} ; copy = {T(c[-1])}' for c in cop for n, x in [c[:2]]] + [f'rule {n} : {l} = {r}' for n, l, r, _ in out]
given = ['''# What is assumed about programs that end. The equations here can't prove that a program ends: they also hold where both sides run for ever. So each program that calls itself
# has one rule here, and says on what it calls itself: only a part of what came in, or one round less. All the others are made from these, and
# unification.ends proves that they end too.
import unification.answer.programs
import unification.substitutions.programs

# running the same program on the same input twice gives the same
rule copy_run : run ; copy = copy * copy ; id * sw * id ; run * run
# ------------------------------------------------------------ programs that call themselves''']
for x, why in CORE.items(): given.append(f'# {x} calls itself on {why}\n' + src[drop[x]][1].strip())
given.append('# ------------------------------------------------------------ the place that an induction asks about: any place where the claim fails, if there is one. No program has to find it')
for x in WHERE: given.append(f'rule del_{x} : {x} ; del = del\nrule copy_{x} : {x} ; copy = copy ; {x} * {x}')
used = ' '.join(proof); texts = [x for x in texts if 'drop_' + x + ',' in used or 'drop_' + x + ')' in used]
if texts: given += ['# ------------------------------------------------------------ the text of a program can be discarded', *(f'rule drop_{x} : {x} ; del = id0' for x in texts)]
if twice: given += ['# ------------------------------------------------------------ and copied', *(f'rule dup_{x} : {x} ; copy = {x} * {x}' for x in twice)]
os.makedirs(P + 'ends', exist_ok=True)
for f, x in (('given', given), ('says', says), ('proof', proof)): open(P + f'ends/{f}.chyp', 'w').write('\n'.join(x) + '\n')
gone = {o[0] for o in out} | {c[0] for c in cop} | {drop[x] for x in CORE}
n = 0
for f in files:
    t = open(f).read()
    for g in gone:
        if g in src and src[g][0] == f: t = t.replace(src[g][1], ''); n += 1
    open(f, 'w').write(t)
for f in glob.glob(P + '*/proof.chyp') + glob.glob(P + '*/says.chyp'):
    d = f.split('/')[1]
    if d in ('ends', 'copies') or 'says' in f: continue
    t = open(f).read(); L = t.split('\n'); i = next(i for i, l in enumerate(L) if l.startswith('import')); L.insert(i + 1, 'import unification.ends.says'); open(f, 'w').write('\n'.join(L))
print(len(texts), 'texts');print('rules taken out of programs.chyp:', n, 'steps', sum(t.count('\n  = ') for t in proof))
