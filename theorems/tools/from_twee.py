"""Finds the proof of a theorem with the prover Twee (github.com/nick8325/twee, 2.4.2), and prints it for proof.chyp.

    PYTHONPATH=FOLDER_OF_CHYP python tools/from_twee.py TWEE sets/pairs first_one [RULE ...]

TWEE is the program. The theorem is one of says.chyp. The prover is told what the theory is given, what it says before this theorem, and all of the theories below;
or only the RULEs, where they are named. A short list gives a short proof, and one that has to be long shows that a notion is missing below.
Nothing that Twee says is trusted: tools/check.py gives every step to Chyp."""
import os
import re
import subprocess
import sys
import tempfile

import draw as W
from chyp.rule import Rule
from theories import CASES

twee, name, goal, *told = sys.argv[1:]

def read(text, names):
    tok = re.findall(r"[\w.']+|[(),]", text)
    def term():
        t = tok.pop(0)
        if tok and tok[0] == '(':
            tok.pop(0); args = [term()]
            while tok.pop(0) == ',': args.append(term())
            return (quoted.get(t, t), *args)
        return ('v', names.setdefault(t, len(names))) if t[0].isupper() else (quoted.get(t, t),)
    return term()

# Twee's names have no dots
quoted = {}
def plain(n):
    out = re.sub(r'\W', '_', n)
    out = out if out[0].islower() else 'b_' + out
    while quoted.setdefault(out, n) != n: out += '_'
    return out
show = lambda t: f'X{t[1]}' if t[0] == 'v' else plain(t[0]) + ('(' + ','.join(map(show, t[1:])) + ')' if len(t) > 1 else '')
const = lambda t: ('c_%d' % t[1],) if t[0] == 'v' else (t[0], *map(const, t[1:]))
back = lambda t: ('v', int(t[0][2:])) if re.fullmatch(r'c_\d+', t[0]) else t if t[0] == 'v' else (t[0], *map(back, t[1:]))

# what may be used: the rules of the theory and of those below, as they stand there
theory, eqs, below = CASES[name], {}, []
def add(n):
    if n not in below:
        for m in CASES[n]['on']: add(m)
        below.append(n)
add(name)
for n in below:
    here = CASES[n]
    for r, e in here.equations.items():
        if n == name and r == goal and r not in here['axioms']: break
        eqs[r + '_def' * (r in here.boxes)] = e
stated = theory.rules[goal]; left, right = theory.equations[goal]
c = W.Ctx(); c.rules = {k: r for n in below for k, r in CASES[n].rules.items()}; swap = 'copy_swap' not in c.rules
W.AR.update({'copy': (1, 2), 'del': (1, 0)})
for r in c.rules.values():
    for g in (r.lhs, r.rhs):
        for e in g.edges(): d = g.edge_data(e); W.AR[d.value] = len(d.s), len(d.t)
structure = {}
for n, r in c.rules.items():                     # the rules that copy a box or erase it, whatever they are called
    d = [r.lhs.edge_data(e) for e in r.lhs.edges()]
    if len(d) == 2 and d[1].value in ('copy', 'del') and d[1].s == d[0].t: structure.setdefault((d[0].value, d[1].value), n)
c.nat = structure

def unfolded(l, r, names):
    """The two sides rewritten from left to right with these rules until they meet, or None. Twee is slow where a rule repeats its variables."""
    def match(p, t, env):
        if p[0] == 'v': return env.setdefault(p[1], t) == t
        return p[0] == t[0] and len(p) == len(t) and all(match(x, y, env) for x, y in zip(p[1:], t[1:]))
    fill = lambda t, env: env[t[1]] if t[0] == 'v' else (t[0], *(fill(x, env) for x in t[1:]))
    def once(t):
        if t[0] == 'v': return None
        for i, x in enumerate(t[1:], 1):
            if (new := once(x)): return (*t[:i], new[0], *t[i + 1:]), new[1]
        for n in names:
            env = {}
            if match(eqs[n][0], t, env): return fill(eqs[n][1], env), n
    def down(t):
        way = [t]
        while len(way) < 400 and (new := once(way[-1])): way += [(new[1], 1), new[0]]
        return way
    a, b = down(l), down(r)
    if a[-1] == b[-1]: return a + [(x[0], -1) if i % 2 else x for i, x in enumerate(b[-2::-1], 1)]


P = [f'cnf({plain(k)},axiom,{show(a)}={show(b)}).' for k, (a, b) in eqs.items() if not told or k in told] + [f'cnf(goal,negated_conjecture,{show(const(left))}!={show(const(right))}).']
constant = next(((b,) for b, (n, m) in W.AR.items() if (n, m) == (0, 1)), None)
way = unfolded(left, right, told)
if way: W.theorem(c, goal, way, eqs)
else:
    with tempfile.NamedTemporaryFile('w', suffix='.p', delete=False) as f: f.write('\n'.join(P) + '\n')
    out = subprocess.run([twee, f.name, '--no-colour', '--no-flatten-goal'], capture_output=True, text=True, timeout=int(os.environ.get('SECONDS_EACH', '100'))).stdout
    if 'RESULT: Unsatisfiable' not in out or not re.search(r'Goal 1.*Goal 1', out, re.S): sys.exit(f'{goal}: not proved\n{out[:300]} ... {out[-900:]}')
    out = out[out.index('The conjecture is true!') if 'The conjecture is true!' in out else out.index('Axiom 1 (', out.index('Goal 1')):]
    named, count = {}, 0
    for n, k, e in re.findall(r'^\s*Axiom (\d+) \((\w+)\): (.*)\.$', out, re.M):
        named['axiom ' + n] = quoted[k]
    blocks = re.split(r'\n(?=Lemma \d+:|Goal 1)', out)
    for b in blocks[1:]:
        m = re.match(r'(Lemma (\d+)|Goal 1 \(\w+\)): (.*)\.\nProof:\n(.*)', b, re.S)
        if not m: continue
        lines = [x for x in re.split(r'\n', m[4].split('\n\nLemma')[0].split('\n\nRESULT')[0]) if x.strip()]
        names, way = {}, []
        for x in lines:
            if x.startswith('= {'):
                j = re.match(r'= \{ by (axiom|lemma) (\d+)(?: \(\w+\))?( R->L)? \}', x); way.append((named[f'{j[1]} {j[2]}'], -1 if j[3] else 1))
            else: way.append(read(x.strip(), names))
        a, b_ = way[0], way[-1]
        if m[2]:
            count += 1; new = f'{goal}.{count}'; named['lemma ' + m[2]] = new; eqs_way = way
        else: new = goal; eqs_way = [back(t) if i % 2 == 0 else t for i, t in enumerate(way)]
        # number the variables in the order in which they come
        order = {}
        def number(t): return ('v', order.setdefault(t[1], len(order))) if t[0] == 'v' else (t[0], *map(number, t[1:]))
        if m[2]: eqs_way = [number(t) if i % 2 == 0 else t for i, t in enumerate(eqs_way)]
        # a variable that only occurs on the way can be any value: take the first one, or a constant
        n = max(W.size(eqs_way[0]), W.size(eqs_way[-1])); free = ('v', 0) if n else constant
        ground = lambda t: (t if t[1] < n else free) if t[0] == 'v' else (t[0], *map(ground, t[1:]))
        eqs_way = [ground(t) if i % 2 == 0 else t for i, t in enumerate(eqs_way)]
        W.theorem(c, new, eqs_way, eqs)
if not any(l[1] == goal for l in c.lines): sys.exit(f'{goal}: no proof was read')
text = lambda g: W.graph_to_term(g) or 'id0'
for kind, n, l, r, src in c.lines:
    if kind != 'rewrite': continue
    if n == goal:                                     # from the diagram that says.chyp has, and to it: the copies may stand in another order
        first, last = c.graph(l), r[-1][0]
        r = [x for x in c.connect(stated.lhs, first, []) if x[1] != 'refl'] + r + [x for x in c.connect(last, stated.rhs, []) if x[1] != 'refl']; l = text(stated.lhs)
    if swap and any('copy_swap' in w for _, w in r):
        swap = False; print('rewrite copy_swap : copy ; id * copy ; sw * id\n  = copy ; copy * id ; sw * id by -copy_assoc\n  = copy ; copy * id by copy_comm\n  = copy ; id * copy by copy_assoc\n')
    print(f'# {src}\nrewrite {n} : {l}\n' + '\n'.join(f'  = {text(g)} by {w}' for g, w in r) + '\n')
