"""Writes rewriting/table from rewriting/rules.txt: the left sides of the rules of Martin-Löf's theory, and the proof that none overlaps another.

    python tools/rewriting_table.py

A left side is a pattern: `hole` is a place for any term, and as holes have no names, no left side can ask that two terms are equal."""
import os, re
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
types, on = {}, []
for l in open('rewriting/rules.txt'):
    if m := re.match(r'(\w+)\s+on\s+(\w+)\s*=', l): on.append((m[1], m[2]))
    elif m := re.match(r'(\w+)\s*:\s*(.*)', l): types[m[1]] = m[2].strip()
def inputs(t):
    """how many inputs a constant takes: the arrows of its type that are not in brackets, or in the type of an input"""
    n = 0
    while True:
        depth, cut = 0, None
        for i, c in enumerate(t):
            depth += (c in '([') - (c in ')]')
            if depth == 0 and (t.startswith('. ', i) if t.startswith('Pi ') else t.startswith('->', i)): cut = i + 2; break
        if cut is None: return n
        n, t = n + 1, t[cut:].strip()
names = sorted({x for r in on for x in r}, key=lambda x: list(types).index(x))
app = lambda f, a: ('app', f, a)
def spine(c, n):
    t = ('con', c)
    for _ in range(n): t = app(t, ('hole',))
    return t
# the function applied to its input, and each constant on its last input
lefts = {'apply': app(('lam', ('hole',), ('hole',)), ('hole',))}
for f, c in on: lefts[f'{f}.{c}'] = app(spine(f, inputs(types[f]) - 1), spine(c, inputs(types[c])))
def show(t): return {'hole': lambda: 'hole', 'con': lambda: f'k.{t[1]} ; con'}[t[0]]() if t[0] in ('hole', 'con') else f'({show(t[1])}) * ({show(t[2])}) ; {t[0]}'
def heads(t): return set() if t[0] == 'hole' else {t[1]} if t[0] == 'con' else heads(t[1]) | heads(t[2])
simp = lambda *r: f'simp({", ".join(["+nodefs", "+nobound", *dict.fromkeys(r)])})'
given = ['# The left sides of the rules, from rewriting/rules.txt: a function on its input, and each constant on a value that another one made.', 'import rewriting.patterns', '']
for c in names: given += [f'gen k.{c} : 0 -> 1', f'rule dup.k.{c} : k.{c} ; copy = k.{c} * k.{c}', f'rule drop.k.{c} : k.{c} ; del = id0']
given += ['', '# two constants are the same or not'] + [f'rule is.{a}.{b} : k.{a} * k.{b} ; is = ' + ('all' if a == b else 'all ; not') for a in names for b in names]
given += ['', '# the left sides, and their right sides: what a rule makes of what is in the holes. Nothing about them is used']
L = list(lefts)
for r in L: given += [f'def left.{r} = {show(lefts[r])}', f'gen right.{r} : 0 -> 1', f'rule dup.right.{r} : right.{r} ; copy = right.{r} * right.{r}', f'rule drop.right.{r} : right.{r} ; del = id0']
given += [f'def table.{len(L)} = none'] + [f'def table.{i} = (left.{L[i]} * right.{L[i]} ; rule) * table.{i+1} ; more' for i in range(len(L) - 1, -1, -1)] + ['def table = table.0']
P, steps = [], 0
def rewrite(name, first, *way):
    P.append(f'rewrite {name} : {first}\n' + '\n'.join(f'  = {t} by {w}' for t, w in way))
pat = lambda *ks: [f'{w}.{b}' for w in ('dup', 'drop') for b in ('app', 'lam', 'hole', 'con', *(f'k.{k}' for k in sorted(ks)))]
LIKE = ['like_hole', 'like_any', 'like_app', 'like_lam', 'like_con', 'like_app_lam', 'like_lam_app', 'like_app_con', 'like_con_app', 'like_lam_con', 'like_con_lam']
IN = ['inside_hole', 'inside_con', 'inside_lam', 'inside_app', 'below_app']
BOOL = ['none_or', 'none_and', 'and_none', 'all_and', 'and_all', 'drop.all', 'drop.not', 'or_none_', 'drop.and', 'drop.or', 'drop.like']
rewrite('none_or', 'all * id ; not * id ; or', ('all * id ; not * id ; sw ; or', 'or_turn'), ('id', 'or_none'))
rewrite('or_none_', 'id * all ; id * not ; or', ('id', 'or_none'))
rewrite('and_none', 'id * all ; id * not ; and', ('del * all ; not', 'and_never'))
rewrite('none_and', 'all * id ; not * id ; and', ('all * id ; not * id ; sw ; and', 'and_turn'), ('all * del ; not', 'and_none'))
rewrite('all_and', 'all * id ; and', ('all * id ; sw ; and', 'and_turn'), ('id', 'and_all'))
for r in L:
    ks = heads(lefts[r])
    rewrite(f'dup.left.{r}', f'left.{r} ; copy', (f'left.{r} * left.{r}', simp(f'left.{r}_def', *pat(*ks))))
    rewrite(f'drop.left.{r}', f'left.{r} ; del', ('id0', simp(f'left.{r}_def', *pat(*ks))))
for r in L:                                                # what inside asks of the left side r, one application at a time
    f, x = lefts[r][1:]; L_ = f'left.{r}'
    if x == ('hole',): both, one = f'({show(f)}) * id * del ; like', f'({show(f)}) * id ; like'
    else: both, one = f'({show(f)}) * id * ({show(x)}) * id ; like * like ; and', f'({show(f)}) * id ; like'
    more = ['drop.hole', 'and_all', *BOOL]
    rewrite(f'like.{r}', f'{L_} * app ; like', (both, simp(f'{L_}_def', 'like_app', 'like_hole', *more)))
    rewrite(f'con.{r}', f'{L_} * con ; inside', ('del ; all ; not', simp('inside_con', f'{L_}_def', 'like_app_con', *pat(*heads(lefts[r])))))
    rewrite(f'split.{r}', f'{L_} * app ; inside', (f'copy * copy ; id * sw * id ; (app ; {L_} * id ; like) * (({L_} * id ; inside) * ({L_} * id ; inside) ; or) ; or', simp('inside_app', f'dup.{L_}')))
    rewrite(f'skip.{r}', f'{L_} * (id * hole ; app) ; inside', (f'copy ; (({show(f)}) * id ; like) * ({L_} * id ; inside) ; or',
            simp(f'split.{r}', 'inside_hole', 'dup.hole', f'dup.{L_}', f'drop.{L_}', f'like.{r}', 'like_any', 'or_none_', 'and_all', *pat(*heads(lefts[r])))))
    rewrite(f'lam.{r}', f'{L_} * lam ; like', ('del * del ; all ; not', simp(f'{L_}_def', 'like_app_lam', *pat(*heads(lefts[r])))))
holes = lambda t: 1 if t[0] == 'hole' else 0 if t[0] == 'con' else holes(t[1]) + holes(t[2])
def rules(a, kb): return [f'skip.{a}', f'con.{a}', f'like.{a}', f'lam.{a}', *LIKE, *(f'is.{x}.{y}' for x in sorted(heads(lefts[a])) for y in sorted(kb)), *BOOL, 'inside_hole', 'inside_lam', 'inside_app', 'below_app', f'dup.left.{a}', f'drop.left.{a}', *pat(*(heads(lefts[a]) | kb))]
cleared = {}
def clear(a, t):
    """nothing in a constant and its inputs is like the left side a"""
    c = next(iter(heads(t)))
    if (a, c) not in cleared:
        cleared[a, c] = f'clear.{a}.{c}'
        rewrite(f'clear.{a}.{c}', f'left.{a} * ({show(t)}) ; inside', ('all ; not', simp(*rules(a, {c}))))
    return cleared[a, c]
def apart(what, a, b):
    ka, kb = heads(lefts[a]), heads(lefts[b])
    if holes(lefts[b]) > 6 and what == 'inside':
        f, x = lefts[b][1:]; w1, w2 = clear(a, f), clear(a, x)
        rewrite(f'{what}.{a}.{b}', f'left.{a} * left.{b} ; {what}', (f'left.{a} * ({show(lefts[b])}) ; {what}', f'left.{b}_def'), (f'({show(f)}) * ({show(x)}) ; copy * copy ; id * sw * id ; (app ; left.{a} * id ; like) * ((left.{a} * id ; inside) * (left.{a} * id ; inside) ; or) ; or', f'split.{a}'), (f'left.{a} * left.{b} ; like', simp(f'left.{b}_def', *pat(*kb), w1, w2, 'none_or', 'or_none_')), ('all ; not', simp(f'left.{b}_def', *rules(a, kb))))
        return
    rewrite(f'{what}.{a}.{b}', f'left.{a} * left.{b} ; {what}', ('all ; not', simp(f'left.{b}_def' if a != b else f'open.{a}', *rules(a, kb))))
for a in L:                                                # of itself: one of the two is taken apart
    rewrite(f'open.{a}', f'left.{a} * left.{a} ; below', (f'left.{a} * ({show(lefts[a])}) ; below', simp(f'left.{a}_def', *(['dup.k.zzz'] if 0 else []))))
    apart('below', a, a)
    for b in L:
        if a != b: apart('inside', a, b)
n = len(L)
for i in range(n - 1, -1, -1):
    r = L[i]
    rewrite(f'orthogonal.{i}', f'table.{i} ; orthogonal', (f'(left.{r} * left.{r} ; below ; not) * (left.{r} * table.{i+1} ; alone) ; and ; id * (table.{i+1} ; orthogonal) ; and'.replace('and ; id * ', 'and ; id * '), simp(f'table.{i}_def', 'orthogonal_more', f'dup.left.{r}', f'drop.right.{r}', f'dup.table.{i+1}')) if 0 else
            (f'left.{r} * table.{i+1} ; alone', simp(f'table.{i}_def', 'orthogonal_more', f'dup.left.{r}', f'drop.right.{r}', f'dup.table.{i+1}', f'below.{r}.{r}', 'not_not', 'all_and', 'and_all', *( [f'orthogonal.{i+1}'] if i + 1 < n else [f'table.{n}_def', 'orthogonal_none']))),
            ('all', simp(*(f'table.{j}_def' for j in range(i + 1, n + 1)), 'alone_more', 'alone_none', f'dup.left.{r}', f'drop.left.{r}', *(f'{w}.{L[j]}' for j in range(i + 1, n) for w in ('dup.left', 'drop.left', 'drop.right')), *(f'inside.{x}.{y}' for j in range(i + 1, n) for x, y in ((r, L[j]), (L[j], r))), 'not_not', 'all_and', 'and_all')))
    # its copies are needed by the one before
    rewrite(f'dup.table.{i}', f'table.{i} ; copy', (f'table.{i} * table.{i}', simp(f'table.{i}_def', 'dup.more', 'dup.rule', f'dup.left.{r}', f'dup.right.{r}', f'dup.table.{i+1}')))
rewrite('table_is_orthogonal', 'table ; orthogonal', ('table.0 ; orthogonal', 'table_def'), ('all', 'orthogonal.0'))
rewrite('dup.table', 'table ; copy', ('table.0 ; copy', 'table_def'), ('table.0 * table.0', 'dup.table.0'), ('table * table', simp('table_def')))
base = f'rewrite dup.table.{n} : table.{n} ; copy\n  = none ; copy by table.{n}_def\n  = none * none by dup.none\n  = table.{n} * table.{n} by simp(+nodefs, table.{n}_def)'
k = next(i for i, t in enumerate(P) if t.startswith('rewrite orthogonal.')); P.insert(k, base)
os.makedirs('rewriting/table', exist_ok=True)
for f, t in (('given', given), ('says', ['import rewriting.table.given', '', f'# no left side is like a part of another one, or of itself further in: {n} rules', 'rule table_is_orthogonal : table ; orthogonal = all', 'rule dup.table : table ; copy = table * table']),
             ('proof', ['import rewriting.table.given', 'import logic.boolean.says', '', *P])):
    open(f'rewriting/table/{f}.chyp', 'w').write('\n'.join(t) + '\n')
print(n, 'rules', {r: show(lefts[r]).count('hole') for r in L})
