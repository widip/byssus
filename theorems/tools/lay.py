"""Writes a diagram as a short Chyp term. i2, i3, ... stand for id * id, id * id * id (see `idents`)."""
import re
IDS = 'i'
CD = ('copy', 'del', 'copy.turned', 'copy.crossed'); used = set(); combs = set()
def lab(g, e): return str(g.edge_data(e).value)
def prod(g, v): return next(iter(g.in_edges(v)), None)
def cons(g, v): return next(iter(g.out_edges(v)), None)
def par(xs):
    """side by side; neighbours that do nothing in one name"""
    out, n = [], 0
    def flush():
        nonlocal n
        if n == 1: out.append('id')
        elif n > 1: used.add(n); out.append(f'{IDS}{n}')
        n = 0
    for x in xs:
        if x == 'id': n += 1
        else: flush(); out.append(x)
    flush(); return '*'.join(out) if out else 'id0'
def wrap(x): return f'({x})' if ';' in x else x
def perm(p):
    """what goes where: the i-th wire below is wire p[i] above. Cut in blocks"""
    out, i = [], 0
    while i < len(p):
        m, j = p[i], i
        while m > j: j += 1; m = max(m, p[j])
        b = [x - i for x in p[i:j + 1]]
        out.append('id' if len(b) == 1 else 'sw' if b == [1, 0] else 'sw[' + ','.join(map(str, b)) + ']'); i = j + 1
    return out
def write(g):
    front = list(g.inputs()); outs = list(g.outputs()); place = {v: i for i, v in enumerate(outs)}
    left = set(g.edges()); L = {e: lab(g, e) for e in left}; C = {v: cons(g, v) for v in g.vertices()}
    layers = []
    def add(xs):
        if any(x != 'id' for x in xs): layers.append(par(xs))
    def split(v):
        """the copies of a wire as a term, and its ends"""
        e = C[v]
        if e is None or L[e] not in CD: return 'id', [v]
        left.discard(e)
        if L[e] == 'del': return 'del', []
        a, b = (split(t) for t in g.target(e))
        nm = L[e]
        if nm == 'copy' and a[0] == 'id' and len(b[1]) < 55 and (b[0] == 'copy' or re.fullmatch(r'c\d+', b[0])): n = len(b[1]) + 1; combs.add(n); return f'c{n}', a[1] + b[1]
        return (nm if a[0] == b[0] == 'id' else nm + ';' + par([wrap(a[0]), wrap(b[0])])), a[1] + b[1]
    def copies():
        nonlocal front
        xs, new = [], []
        for v in front:
            t, ends = split(v); xs.append(wrap(t)); new += ends
        add(xs); front = new
    copies()
    while left:
        have = set(front); ready = set(); grew = True
        rest = [e for e in left if L[e] not in CD]
        consts = [e for e in rest if not g.source(e)]
        single = lambda e: len(g.target(e)) == 1
        made = {}
        # a constant is there when a box asks for it
        for e in consts: made[g.target(e)[0]] = e
        ok = set(have) | set(made)
        while grew:
            grew = False
            for e in rest:
                if e in ready or not g.source(e): continue
                if all(v in ok for v in g.source(e)):
                    ready.add(e); grew = True
                    for v in g.target(e): made[v] = e; ok.add(v)
        inner = lambda v: C[v] is not None and C[v] in ready
        roots = [e for e in ready if not all(inner(v) for v in g.target(e))]
        last = not any(L[e] in CD for e in left) 
        for e in consts:                                            # constants that something else than a ready box takes
            v = g.target(e)[0]
            if not inner(v) and (last or not ready or C[v] is not None and L[C[v]] in CD): roots.append(e)
        pos = {v: i for i, v in enumerate(front)}
        def build(e):
            left.discard(e); xs, ls = [], []
            for v in g.source(e):
                if v in pos: xs.append('id'); ls.append(v)
                else: t, l = build(made[v]); xs.append(t); ls += l
            if all(x == 'id' for x in xs): return L[e], ls
            return f'({par(xs)};{L[e]})', ls
        segs = []
        waiting = [v for v in front if not inner(v)]
        for v in waiting: segs.append((pos[v], 'id', [v], [v]))
        for e in roots:
            assert single(e); t, l = build(e); m = sorted(pos[v] for v in l)
            segs.append((m[len(m) // 2] if m else len(front), t, l, list(g.target(e))))
        if last and not left: segs.sort(key=lambda s: place[s[3][0]])
        else: segs.sort(key=lambda s: s[0])
        add(perm([pos[v] for s in segs for v in s[2]])); add([s[1] for s in segs]); front = [v for s in segs for v in s[3]]
        copies()
    at = {v: i for i, v in enumerate(front)}
    add(perm([at[v] for v in outs]))
    t = ';'.join(layers) if layers else par(['id'] * len(front))
    if t.startswith('(') and len(layers) == 1 and t.endswith(')') and '*' not in re.sub(r'\([^()]*\)', '', t): pass
    return t
def idents():
    m = max(combs, default=2)
    return [f'let c{n} = copy ; id * ' + ('copy' if n == 3 else f'c{n - 1}') for n in range(3, m + 1)] + [f'let {IDS}{n} = ' + ' * '.join(['id'] * n) for n in sorted(used)]
