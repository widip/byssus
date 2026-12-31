"""Shortens a proof: the steps between two real steps only copy, erase and reorder. They become one simp and a few swaps of whole blocks of copies.

    PYTHONPATH=FOLDER_OF_CHYP python tools/shorten.py FILE... [--out FILE]      run in the folder from which the imports are read

A row of n copies can give its copies in any order. One swap of two neighbours at a time needs up to n(n - 1)/2 steps. Two blocks that change places are one
theorem, turn.a.b, from associativity (part.k) and copy_comm, so n - 1 steps are always enough, and mostly far fewer. Chyp judges the result: nothing here is trusted."""
import collections, itertools, re, sys
import chyp.parser as CP
from chyp.matcher import find_iso
from chyp.parts import RewritePart, TheoremPart
from chyp.term import graph_to_term
sys.setrecursionlimit(100000)

def shape(rule):
    """('dup', box) or ('drop', box) for a rule that copies or erases a box"""
    L, R = rule.lhs, rule.rhs; el = [L.edge_data(e) for e in L.edges()]; er = [R.edge_data(e).value for e in R.edges()]
    if len(el) != 2: return
    for b, c in (el, el[::-1]):
        if c.value in ('copy', 'del') and b.value not in ('copy', 'del') and len(b.t) == 1 and list(c.s) == list(b.t):
            n = len(b.s); want = [b.value] * 2 + ['copy'] * n if c.value == 'copy' else ['del'] * n
            if sorted(er) == sorted(want): return ('dup' if c.value == 'copy' else 'drop', b.value)

def simp(g, dup, drop, assoc=True):
    """copies pushed up to the inputs, in one row each. Gives the graph and the rules used. simp.count: how many times"""
    g = g.copy(); used = set(); simp.count = 0
    def fuse(v, b):                                  # b becomes v
        for e in list(g.out_edges(b)):
            d = g.edge_data(e); s = [v if x == b else x for x in d.s]; t = list(d.t); val = d.value; g.remove_edge(e); g.add_edge(s, t, val)
        g.set_outputs([v if x == b else x for x in g.outputs()]); g.remove_vertex(b)
    for _ in range(100000):
        done = True
        for e in list(g.edges()):
            if e not in g.edata: continue
            d = g.edge_data(e)
            if d.value == 'copy':
                v = d.s[0]; a, b = d.t
                for x, y, n in ((a, b, 'copy_del_l'), (b, a, 'copy_del_r')):
                    o = list(g.out_edges(x))
                    if o and g.edge_data(o[0]).value == 'del':
                        g.remove_edge(o[0]); g.remove_edge(e); g.remove_vertex(x); fuse(v, y); used.add(n); done = False; break
                if not done: break
                o = list(g.out_edges(a))
                if assoc and o and g.edge_data(o[0]).value == 'copy':
                    p, q = g.edge_data(o[0]).t; g.remove_edge(e); g.remove_edge(o[0]); g.add_edge([v], [p, a], 'copy'); g.add_edge([a], [q, b], 'copy'); used.add('copy_assoc'); done = False; break
            if d.value in ('copy', 'del'):
                v = d.s[0]; ie = list(g.in_edges(v))
                if not ie: continue
                b = g.edge_data(ie[0])
                if d.value == 'copy' and b.value in dup and len(b.t) == 1:
                    s = list(b.s); x, y = d.t; val = b.value; g.remove_edge(e); g.remove_edge(ie[0]); g.remove_vertex(v); S = [], []
                    for w in s:
                        p, q = g.add_vertex(), g.add_vertex(); g.add_edge([w], [p, q], 'copy'); S[0].append(p); S[1].append(q)
                    g.add_edge(S[0], [x], val); g.add_edge(S[1], [y], val); used.add(dup[val]); done = False; break
                if d.value == 'del' and b.value in drop and len(b.t) == 1:
                    s = list(b.s); val = b.value; g.remove_edge(e); g.remove_edge(ie[0]); g.remove_vertex(v)
                    for w in s: g.add_edge([w], [], 'del')
                    used.add(drop[val]); done = False; break
        if done: return g, used
        simp.count += 1
        if g.num_edges() > 3000: return None
    return None

MOST = 170          # Chyp's simp stops after 255 rewrites
def stages(g, dup, drop, most=MOST):
    """the same as simp, a few rules at a time, so that no part is too long for Chyp: a list of (graph, rules)"""
    out = []; units = sorted(set(dup) | set(drop)) + [None]; n = len(units)
    while True:
        k = n
        while True:
            u = set(units[:k]); h, used = simp(g, {b: r for b, r in dup.items() if b in u}, {b: r for b, r in drop.items() if b in u}, None in u)
            if simp.count <= most or k == 1: break
            k = max(1, k // 2)
        if used: g = h; out.append((g, used))
        if k == n: return out
        units = units[k:] + units[:k]                 # the others next

def comb(g, v):
    """the ends of the copies of v, in order, and the edges"""
    ends, es = [], []
    while True:
        o = list(g.out_edges(v))
        if not o or g.edge_data(o[0]).value != 'copy': return ends + [v], es
        es.append(o[0]); a, v = g.edge_data(o[0]).t; ends.append(a)

def root(g, v):
    while True:
        ie = list(g.in_edges(v))
        if not ie or g.edge_data(ie[0]).value != 'copy': return v
        v = g.edge_data(ie[0]).s[0]

def matching(g, h):
    """the leaf of h for each leaf of g, if they are one diagram but for the order of copies"""
    if len(g.outputs()) != len(h.outputs()) or g.num_edges() != h.num_edges(): return
    to, seen, todo = {}, {}, list(zip(g.outputs(), h.outputs()))
    dg = [e for e in g.edges() if not g.edge_data(e).t]; dh = [e for e in h.edges() if not h.edge_data(e).t]
    # erased wires: match those at inputs
    def pump():
        while todo:
            v, w = todo.pop()
            if v in to:
                if to[v] != w: return False
                continue
            to[v] = w; a, b = root(g, v), root(h, w); ie, je = list(g.in_edges(a)), list(h.in_edges(b))
            if (a in seen) != (b in seen.values()) or a in seen and seen[a] != b: return False
            seen[a] = b
            if bool(ie) != bool(je): return False
            if not ie:
                if g.inputs().index(a) != h.inputs().index(b): return False
                continue
            x, y = g.edge_data(ie[0]), h.edge_data(je[0])
            if x.value != y.value or list(x.t).index(a) != list(y.t).index(b): return False
            todo.extend(zip(x.s, y.s))
        return True
    if not pump(): return
    for e in dg:
        v = g.edge_data(e).s[0]; ie = list(g.in_edges(v))
        if ie: return
        w = h.inputs()[g.inputs().index(v)]; o = list(h.out_edges(w))
        if not o or h.edge_data(o[0]).value != 'del': return
    return to, seen

def plan(q):
    """swaps of neighbouring blocks that sort q, each time the one that joins most"""
    q, out = list(q), []; n = len(q); bad = lambda x, y: y != x + 1
    while q != list(range(n)):
        c = [0] + [i for i in range(1, n) if bad(q[i - 1], q[i])] + [n]; e = [-1] + q + [n]; best = None
        for i, m, j in itertools.combinations(c, 3):
            d = bad(e[i], e[m + 1]) + bad(e[j], e[i + 1]) + bad(e[m], e[j + 1]) - bad(e[i], e[i + 1]) - bad(e[m], e[m + 1]) - bad(e[j], e[j + 1])
            if best is None or (d, j - i) < best[0]: best = ((d, j - i), (i, m, j))
        i, m, j = best[1]; q = q[:i] + q[m:j] + q[i:m] + q[j:]; out.append((i, m, j))
        if len(out) > 300: return
    return out

def swapped(g, v, i, m, j):
    g = g.copy(); ends, es = comb(g, v); n = len(ends); new = ends[:i] + ends[m:j] + ends[i:m] + ends[j:]
    inner = [g.edge_data(e).s[0] for e in es]; mid = inner[1:]
    for e in es: g.remove_edge(e)
    for k in range(n - 1): g.add_edge([inner[k]], [new[k], inner[k + 1] if k < n - 2 else new[-1]], 'copy')
    return g

C = lambda n: 'id' if n == 1 else 'copy' if n == 2 else f'copy ; id * ({C(n - 1)})'
P = lambda n: C(n) if n < 3 else f'({C(n)})'
def sw(a, b, more):
    return '(sw' + ('' if a == b == 1 else '[' + ', '.join(map(str, [*range(a, a + b), *range(a)])) + ']') + ')' + (' * id' if more else '')

class Moves:
    """the theorems turn.a.b and last.a.b that a file needs"""
    def __init__(s, swap): s.uses = collections.Counter(); s.swap = swap
    def name(s, a, b, last): return ('copy_comm' if last else s.swap) if a == b == 1 else f'{"last" if last else "turn"}.{a}.{b}'
    def decide(s):
        """which are worth a theorem"""
        keep = {k for k in s.uses if k[0] * k[1] > 1}
        while True:
            parts = {x for a, b, l in keep for x in ((a,) if l else (a, b)) if x > 1}; top = 2 * max(parts, default=1)
            out = {k for k in keep if s.uses[k] * k[0] * k[1] <= s.uses[k] + s.cost(k)}
            if not out:
                if keep and sum(s.uses[k] * (k[0] * k[1] - 1) - s.cost(k) for k in keep) <= top: keep = set()
                s.keep = keep; return
            keep -= out
    def cost(s, k):
        a, b, last = k; return 1 + (a > 1) + (b > 1) if last else 1 + 2 * (a > 1) + 2 * (b > 1)
    def text(s):
        out = []
        if s.swap == 'turn.1.1' and any(not k[2] for k in s.uses): out.append('rewrite turn.1.1 :\n  copy ; id * copy\n  = copy ; copy * id by -copy_assoc\n  = copy ; copy * id ; sw * id by copy_comm\n  = copy ; id * copy ; sw * id by copy_assoc')
        top = max([x for a, b, l in s.keep for x in ((a, b))], default=1)
        for a in range(2, top + 1):
            if a == 2: out.append('rewrite part.2 :\n  copy ; id * copy\n  = copy ; copy * id by -copy_assoc')
            else: out.append(f'rewrite part.{a} :\n  {C(a + 1)}\n  = copy ; id * (copy ; {P(a - 1)} * id) by part.{a - 1}\n  = copy ; {P(a)} * id by -copy_assoc')
        for a, b, last in sorted(s.keep):
            n = s.name(a, b, last); W = sw(b, a, not last); r = []
            if last:
                r = [f'{C(a + b)}']
                if a > 1: r.append(f'copy ; {P(a)} * {P(b)} by part.{a}')
                r.append(f'copy ; {P(b)} * {P(a)} ; {W} by copy_comm')
                if b > 1: r.append(f'{C(a + b)} ; {W} by -part.{b}')
            else:
                r = [f'{C(a + b + 1)}']
                if a > 1: r.append(f'copy ; {P(a)} * {P(b + 1)} by part.{a}')
                if b > 1: r.append(f'copy ; {P(a)} * (copy ; {P(b)} * id) by part.{b}')
                r.append(f'copy ; {P(b)} * (copy ; {P(a)} * id) ; {W} by {s.swap}')
                if a > 1: r.append(f'copy ; {P(b)} * {P(a + 1)} ; {W} by -part.{a}')
                if b > 1: r.append(f'{C(a + b + 1)} ; {W} by -part.{b}')
            out.append(f'rewrite {n} :\n  ' + '\n  = '.join(r))
        return out

def told(u, keep=lambda n: False):
    """the theorems of a text as rules, without their proofs"""
    def go(m):
        if keep(m[2]): return m[0]
        s = re.split(r'\n\s*= ', m[0].rstrip()); last = re.split(r' by [^\n]*$', s[-1])[0]; h = re.sub(r'^(rewrite|theorem)', 'rule', s[0])
        return re.sub(r'\s*\n\s*', ' ', h) + ' = ' + last + '\n'
    return re.sub(r'^(rewrite|theorem) (\S+)[ :](?:.*\n)(?:[ \t]+.*\n?)*', go, u, flags=re.M)

def inline(text, seen):
    """the files that a text imports, each once"""
    out = []
    for m in re.findall(r'^import (\S+)', text, re.M):
        f = m.replace('.', '/') + '.chyp'
        if f not in seen: seen.add(f); u = open(f).read(); out += [inline(u, seen), re.sub(r'^import', '#mport', told(u), flags=re.M)]
    return '\n'.join(out)

class File:
    def __init__(s, path, text=None, keep=None):
        s.path = path; own = text or open(path).read(); own = told(own, keep) if keep else own; s.pre = inline(own, set()) + '\n'; s.text = s.pre + re.sub(r'^import', '#mport', own, flags=re.M); s.st = CP.parse(s.text, 'here.chyp')
        s.st.errors = [e for e in s.st.errors if 'already defined' not in e[2]]
        if s.st.errors: sys.exit(f'{path}: {s.st.errors[:3]}')
        s.dup, s.drop, s.moves, s.laws = {}, {}, set(), set()
        s.th = collections.OrderedDict()
        for p in s.st.parts:
            if isinstance(p, RewritePart) and p.start >= len(s.pre): s.th.setdefault(p.name, []).append(p)
        for n, r in s.st.rules.items():
            if n in s.th: continue
            if (k := shape(r)): (s.dup if k[0] == 'dup' else s.drop).setdefault(k[1], n); s.laws.add(n)
        s.laws |= {n for n in ('copy_assoc', 'copy_comm', 'copy_del_l', 'copy_del_r') if n in s.st.rules}
        def moves_only(r): return all(r.lhs.edge_data(e).value == 'copy' for e in r.lhs.edges()) and all(r.rhs.edge_data(e).value == 'copy' for e in r.rhs.edges()) and r.lhs.num_edges() == r.rhs.num_edges()
        s.laws |= {n for n, r in s.st.rules.items() if moves_only(r) and r.lhs.num_edges() > 0}
        for n, ps in s.th.items():                                      # a theorem that only moves copies is a move itself
            if all(s.structural(p) for p in ps): s.laws.add(n)
        s.M = Moves('copy_swap' if 'copy_swap' in s.st.rules else 'turn.1.1')
    def structural(s, p):
        if p.tactic == 'refl': return True
        args = [a.lstrip('-') for a in p.tactic_args if a[0] != '+']
        return all(a in s.laws for a in args)
    def why(s, p): return (p.tactic + '(' + ', '.join(p.tactic_args) + ')') if p.tactic != 'rule' else p.tactic_args[0]
    careful = True
    def short(s, A, Z):
        """steps from A to Z: [graph or None for Z, reason]"""
        if find_iso(A, Z): return []
        x = simp(A, s.dup, s.drop); n = simp.count; y = simp(Z, s.dup, s.drop)
        if not x or not y or s.careful and max(n, simp.count) > MOST: return             # too long for Chyp: the old steps stay
        (g, ug), (h, uh) = x, y; out = []; m = matching(g, h)
        if not m: return
        to, seen = m; put = [('simp', ug)] if ug else []; swaps = []
        for v, w in seen.items():
            ends, _ = comb(g, v); want, _ = comb(h, w)
            if len(ends) < 2: continue
            if len(ends) != len(want) or any(x not in to for x in ends): return
            at = {x: k for k, x in enumerate(want)}; q = [at[to[x]] for x in ends]; pl = plan(q)
            if pl is None: return
            for i, m_, j in pl: swaps.append((v, i, m_, j, j == len(ends)))
        if not swaps: return [(None, ('simp', ug | uh))]
        if ug: out.append((g, ('simp', ug)))
        for v, i, m_, j, l in swaps: out.append((g, ('move', v, i, m_, j, l)))
        return out + ([(None, ('simp', uh))] if uh else [('last',)])
    def work(s, keep=()):
        new = {}
        for n, ps in s.th.items():
            i = 0; seq = []
            if n == 'copy_swap': new[n] = list(ps); continue
            while i < len(ps):
                if not s.structural(ps[i]): seq.append(ps[i]); i += 1; continue
                j = i
                while j < len(ps) and s.structural(ps[j]): j += 1
                try: r = s.short(ps[i].lhs, ps[j - 1].rhs)
                except (KeyError, ValueError, IndexError) as e: r = None; s.odd = repr(e)
                old = ps[i:j]
                if r is None: seq += old
                else:
                    seq.append(('run', r, old)); 
                    for x in r:
                        if len(x) == 2 and x[1][0] == 'move': _, v, a, b, c, l = x[1]; s.M.uses[(b - a, c - b, l)] += 1
                i = j
            new[n] = seq
        s.M.decide(); return new
    def simp_text(s, u):
        if {'copy_del_l', 'copy_del_r'} & set(u):         # Chyp may copy a box first and erase it then
            u = {*u, *({'copy_del_l', 'copy_del_r'} & s.laws), *(s.drop[b] for b, n in s.dup.items() if n in u and b in s.drop)}
        return 'simp(' + ', '.join(['+nodefs', *sorted(u)]) + ')'
    def write(s, new):
        src = s.text; edits = []; n0 = n1 = 0
        T = lambda g: graph_to_term(g) or 'id0'
        cut = lambda p: src[p.term_pos[0]:p.term_pos[1]].strip()
        for n, seq in new.items():
            ps = s.th[n]; n0 += len(ps); lines = []
            for x in seq:
                if not isinstance(x, tuple): lines.append(f'  = {cut(x)} by {s.why(x)}'); continue
                _, r, old = x; new_, h, last = [], None, cut(old[-1])
                for y in r:
                    if y == ('last',): break
                    g, w = y
                    if w[0] == 'simp': new_.append((g and T(g), s.simp_text(w[1])))
                    else:
                        _, v, a, b, c, l = w; h = g if h is None else h
                        if (b - a, c - b, l) in s.M.keep or (b - a) * (c - b) == 1: todo = [(a, b, c, l)]
                        else: todo = [(k, k + 1, k + 2, l and k + 2 == c) for t in range(c - b) for k in range(b + t - 1, a + t - 1, -1)]
                        for a, b, c, l in todo: h = swapped(h, v, a, b, c); new_.append((T(h), s.M.name(b - a, c - b, l)))
                if new_: new_[-1] = (last, new_[-1][1])
                elif lines and False: pass
                if len(new_) >= len(old): lines += [f'  = {cut(p)} by {s.why(p)}' for p in old if p.tactic != 'refl']
                else: lines += [f'  = {t} by {w}' for t, w in new_]
            if not lines: lines = [f'  = {cut(ps[-1])}']
            head = re.compile(r'\s*=').match
            a = ps[0].start; first = src[a:ps[0].term_pos[0]]; first = first[:first.rindex('=')].rstrip()
            edits.append((a, ps[-1].end, first + '\n' + '\n'.join(lines), n, len(lines))); n1 += len(lines)
        # leave out what only the old steps used
        body = {e[3]: e[2] for e in edits}; steps = {e[3]: e[4] for e in edits}; says = s.wanted()
        need, todo = set(), [n for n in body if n in says or not says]
        while todo:
            n = todo.pop()
            if n in need: continue
            need.add(n); todo += [x for x in re.findall(r'(?<![\w.])-?([A-Za-z_][\w.]*)', '\n'.join(re.findall(r'\bby (.*)', body[n]))) if x in body]
        out, at = [], len(s.pre)
        for a, b, t, n, _ in edits:
            out.append(src[at:a]); at = b
            if n in need: out.append(t)
            else: out[-1] = re.sub(r'(\n#(?!mport )[^\n]*)*\n?$', '\n', out[-1])
        out.append(src[at:]); text = re.sub(r'^#mport', 'import', ''.join(out), flags=re.M); extra = s.M.text()
        first = re.search(r'^(#[^\n]*\n)*(rewrite|theorem)\b', text, re.M)
        if extra: 
            if s.M.swap == 'copy_swap' and 'copy_swap' in s.th:
                m = re.search(r'^rewrite copy_swap\b.*?(?=^(#|rewrite|theorem|def|rule|let|gen))', text, re.M | re.S); p = m.end() if m else first.start()
            else: p = first.start()
            text = text[:p] + '# A row of copies may be cut in two parts, and two blocks of it may change places.\n' + '\n'.join(extra) + '\n' + text[p:]
        return text, n0, sum(steps[n] for n in need) + sum(t.count('\n  = ') for t in extra)
    def wanted(s):
        import os
        f = os.path.join(os.path.dirname(s.path), 'says.chyp')
        return set(re.findall(r'^rule (\S+)', open(f).read(), re.M)) if os.path.exists(f) else set()

def part(a):
    """the theorems number i, i + k, ... of a file: for each its steps, with both ways to write a swap of blocks"""
    path, i, k = a; own = open(path).read(); names = re.findall(r'^(?:rewrite|theorem) (\S+?) ?:', own, re.M)
    size = {m[1]: len(m[0]) for m in re.finditer(r'^(?:rewrite|theorem) (\S+?) ?:.*\n(?:[ \t]+.*\n?)*', own, re.M)}
    load = [0] * k; mine = set()
    for n in sorted(names, key=lambda n: -size[n]):
        j = load.index(min(load)); load[j] += size[n]
        if j == i: mine.add(n)
    f = File(path, None, lambda n: n in mine); new = f.work(); T = lambda g: graph_to_term(g) or 'id0'; cut = lambda p: f.text[p.term_pos[0]:p.term_pos[1]].strip(); res = {}
    for n, seq in new.items():
        L = []
        for x in seq:
            if not isinstance(x, tuple): L.append(('step', cut(x), f.why(x))); continue
            _, r, old = x; h = None; N = []
            for y in r:
                if y == ('last',): break
                g, w = y
                if w[0] == 'simp': N.append(('step', T(g) if g else '', f.simp_text(w[1])))
                else:
                    _, v, a, b, c, l = w; h = g if h is None else h; one = swapped(h, v, a, b, c); q = h; many = []
                    if (b - a) * (c - b) <= 40:
                        for t in range(c - b):
                            for z in range(b + t - 1, a + t - 1, -1): q = swapped(q, v, z, z + 1, z + 2); many.append((T(q), l and z + 2 == c))
                    N.append(('move', (b - a, c - b, l), T(one), many)); h = one
            L.append(('run', N, [(cut(p), f.why(p)) for p in old if p.tactic != 'refl'] or [], cut(old[-1])))
        res[n] = L
    return res, dict(f.M.uses)

def big(path, out, k, jobs):
    """a file too large to read at once"""
    import multiprocessing as mp
    own = open(path).read(); res = {}; M = Moves('copy_swap' if re.search(r'^(rule|rewrite) copy_swap ', own, re.M) else 'turn.1.1')
    with mp.get_context('fork').Pool(jobs, maxtasksperchild=1) as p:
        for r, u in p.imap_unordered(part, [(path, i, k) for i in range(k)]): res.update(r); M.uses.update(u); print(path, len(res), 'theorems', flush=True)
    M.decide(); n0 = n1 = 0; body = {}; steps = {}
    def lines(seq):
        L = []
        for x in seq:
            if x[0] == 'step': L.append(x[1:]); continue
            _, N, old, last = x; new = []
            for y in N:
                if y[0] == 'step': new.append(y[1:])
                elif y[1] in M.keep or not y[3]: new.append((y[2], M.name(*y[1]))); M.keep.add(y[1]) if y[1][0] * y[1][1] > 1 else 0
                else: new += [(t, M.name(1, 1, l)) for t, l in y[3]]
            if new: new[-1] = (last, new[-1][1])
            L += new if len(new) < len(old) else old
        return L
    head = {m[1]: m[0].rstrip() for m in re.finditer(r'^(?:rewrite|theorem) (\S+?) ?:(?:.*\n)(?:(?![ \t]*= )[ \t]+.*\n)*', own, re.M)}
    for n, seq in res.items(): L = lines(seq); body[n] = head[n] + ''.join(f'\n  = {t} by {w}' for t, w in L) + '\n'; steps[n] = len(L); n0 += sum(1 if x[0] == 'step' else len(x[2]) for x in seq)
    used = set(re.findall(r'\bby -?([\w.]+)$', '\n'.join(body.values()), re.M))
    gone = {n for n in body if re.search(r'\.copies\.\d+$', n) and n not in used}
    while True:
        used = set(re.findall(r'\bby -?([\w.]+)$', '\n'.join(b for n, b in body.items() if n not in gone), re.M)); g = {n for n in body if re.search(r'\.copies\.\d+$', n) and n not in used}
        if g == gone: break
        gone = g
    text = re.sub(r'^(rewrite|theorem) (\S+?) ?:(?:.*\n)(?:[ \t]+.*\n?)*', lambda m: '' if m[2] in gone else body[m[2]], own, flags=re.M)
    ex = M.text(); at = re.search(r'^(rewrite|theorem) ', text, re.M).start(); text = text[:at] + '\n'.join(ex) + '\n' + text[at:]
    n1 = sum(s for n, s in steps.items() if n not in gone) + sum(t.count('\n  = ') for t in ex); open(out or path, 'w').write(text)
    print(path, n0, '->', n1, 'steps', len(own), '->', len(text), 'bytes,', len(gone), 'theorems no longer needed', flush=True)

if __name__ == '__main__':
    a = sys.argv[1:]; out = a[a.index('--out') + 1] if '--out' in a else None
    if a[0] == '--parts': big(a[2], out, int(a[1]), 4); sys.exit()
    for p in [x for x in a if x not in ('--out', out)]:
        f = File(p); text, n0, n1 = f.write(f.work())
        if n1 < n0: open(out or p, 'w').write(text)
        print(p, n0, '->', n1, 'steps', len(f.text) - len(f.pre), '->', len(text), 'bytes', getattr(f, 'odd', ''), flush=True)
