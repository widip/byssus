"""Finds a proof with the prover Twee (github.com/nick8325/twee, 2.4.2) and writes it as a theory for Chyp.

    PYTHONPATH=FOLDER_OF_CHYP python tools/from_twee.py TWEE NAME

TWEE is the program, and NAME is a theory in tools/theories.py. Nothing that Twee says is trusted: tools/check.py gives every step to Chyp."""
import os
import re
import subprocess
import sys
import tempfile

import draw as W
from theories import CASES

twee, name = sys.argv[1:]
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
spec = CASES[name]

def read(text, names):
    tok = re.findall(r'[\w.]+|[(),]', text)
    def term():
        t = tok.pop(0)
        if tok and tok[0] == '(':
            tok.pop(0); args = [term()]
            while tok.pop(0) == ',': args.append(term())
            return (t, *args)
        return ('v', names.setdefault(t, len(names))) if t[0].isupper() else (t,)
    return term()

def equations(text):
    out = {}
    for l in text.strip().split('\n'):
        n, e = l.split(' : '); names = {}; out[n.strip()] = tuple(read(t, names) for t in e.split(' = '))
    return out

show = lambda t: f'X{t[1]}' if t[0] == 'v' else t[0] + ('(' + ','.join(map(show, t[1:])) + ')' if len(t) > 1 else '')
const = lambda t: ('c_%d' % t[1],) if t[0] == 'v' else (t[0], *map(const, t[1:]))
back = lambda t: ('v', int(t[0][2:])) if re.fullmatch(r'c_\d+', t[0]) else t if t[0] == 'v' else (t[0], *map(back, t[1:]))
W.AR.update({'copy': (1, 2), 'del': (1, 0)})
c = W.Ctx(); c.comon(); eqs = {}
def paper(t): return 'xyzwvabcdefgh'[t[1]] if t[0] == 'v' else t[0] + ('(' + ', '.join(map(paper, t[1:])) + ')' if len(t) > 1 else '')
W.paper = paper
def begin(spec):
    """its axioms and definitions, and that its boxes can be copied and erased"""
    some = lambda k: equations(spec[k]) if spec.get(k) else {}
    ax, defs, goals = some('axioms'), some('defs'), some('goals')
    old = set(W.AR) - {'copy', 'del'}
    for l, r in [*ax.values(), *defs.values(), *goals.values()]: W.signature(l); W.signature(r)
    for k, (l, r) in {**ax, **defs}.items():
        n = max(W.size(l), W.size(r)); L, R = W.build(n, [l], c), W.build(n, [r], c)
        rule = k + '_def' if k in defs else k
        c.rules[rule] = W.Rule(L, R, rule); eqs[rule] = (l, r)
        c.lines.append(('def' if k in defs else 'rule', rule, W.graph_to_term(L), W.graph_to_term(R) or 'id0', paper(l) + ' = ' + paper(r)))
    for b in W.AR:
        if b not in old and b not in ('copy', 'del'): c.natural(b, 'copy'); c.natural(b, 'del')
    return ax, defs, goals, [b for b in W.AR if b not in old and b not in defs and b not in ('copy', 'del')]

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

below, todo = [], list(spec.get('on', []))                     # the theories under this one, the lowest first
while todo:
    x = todo.pop(0); below.insert(0, x); todo += CASES[x].get('on', [])
below = list(dict.fromkeys(below))
for x in below:
    _, _, told, _ = begin(CASES[x])
    for g, (l, r) in told.items():
        if g in eqs: sys.exit(f'{g}: two theories have a theorem of this name')
        n = max(W.size(l), W.size(r)); c.rules[g] = W.Rule(W.build(n, [l], c), W.build(n, [r], c), g); eqs[g] = (l, r)
c.lines = [] if below else c.lines
if 'use' in spec: eqs = {k: v for k, v in eqs.items() if k in spec['use'].split()}      # what the prover is told of them
ax, defs, goals, new_boxes = begin(spec)
total, count, hints = 0, 0, spec.get('use_for', {})
for g, (l, r) in goals.items():
    if g in c.rules: sys.exit(f'{g}: a theory below has a rule of this name')
    if (way := unfolded(l, r, [k for k in hints.get(g, '').split() if k in eqs])):
        W.theorem(c, g, way, eqs); eqs[g] = (l, r); total += len(way) // 2
        continue
    P = [f'cnf({k},axiom,{show(a)}={show(b)}).' for k, (a, b) in eqs.items() if not k.startswith('step.') and (g not in hints or k in hints[g].split())] + [f'cnf(goal,negated_conjecture,{show(const(l))}!={show(const(r))}).']
    with tempfile.NamedTemporaryFile('w', suffix='.p', delete=False) as f: f.write('\n'.join(P) + '\n')
    out = subprocess.run([twee, f.name, '--no-colour', '--no-flatten-goal'], capture_output=True, text=True, timeout=int(os.environ.get('SECONDS_EACH', '100'))).stdout
    if 'RESULT: Unsatisfiable' not in out or not re.search(r'Goal 1.*Goal 1', out, re.S): sys.exit(f'{g}: not proved\n{out[:300]} ... {out[-900:]}')
    out = out[out.index('The conjecture is true!') if 'The conjecture is true!' in out else out.index('Axiom 1 (', out.index('Goal 1')):]
    named = {}
    for n, k, e in re.findall(r'^\s*Axiom (\d+) \((\w+)\): (.*)\.$', out, re.M):
        named['axiom ' + n] = k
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
            count += 1; new = f'step.{count}'; named['lemma ' + m[2]] = new; eqs_way = way
        else: new = g; eqs_way = [back(t) if i % 2 == 0 else t for i, t in enumerate(way)]
        # number the variables in the order in which they come
        order = {}
        def number(t): return ('v', order.setdefault(t[1], len(order))) if t[0] == 'v' else (t[0], *map(number, t[1:]))
        if m[2]: eqs_way = [number(t) if i % 2 == 0 else t for i, t in enumerate(eqs_way)]
        # a variable that only occurs on the way can be any value: take the first one, or a constant
        n = max(W.size(eqs_way[0]), W.size(eqs_way[-1])); free = ('v', 0) if n else (spec['constant'],)
        ground = lambda t: (t if t[1] < n else free) if t[0] == 'v' else (t[0], *map(ground, t[1:]))
        eqs_way = [ground(t) if i % 2 == 0 else t for i, t in enumerate(eqs_way)]
        W.theorem(c, new, eqs_way, eqs); total += len(eqs_way) // 2
text = lambda g: W.graph_to_term(g) or 'id0'
mod = name.replace('/', '.'); os.makedirs(name, exist_ok=True)
imports = [f'import {x.replace("/", ".")}.' for x in spec.get('on', [])]
given = [('# ' + x).rstrip() for x in spec['about'].split('\n')] + [i + 'given' for i in imports] + [''] + ([] if below else ['gen copy : 1 -> 2', 'gen del : 1 -> 0'])
given += [f'gen {b} : {W.AR[b][0]} -> {W.AR[b][1]}' for b in new_boxes]
proof, says = [f'import {mod}.given', *(f'import {x.replace("/", ".")}.says' for x in dict.fromkeys(below)), ''], [f'import {mod}.given', '']
sections, copies = {'rule': [], 'def': [], 'structure': []}, []
for kd, n, l, r, src in c.lines:
    if kd == 'copy_swap':
        proof.append('rewrite copy_swap : copy ; id * copy ; sw * id\n  = copy ; copy * id ; sw * id by -copy_assoc\n  = copy ; copy * id by copy_comm\n  = copy ; id * copy by copy_assoc')
        copies.append('rule copy_swap : copy ; id * copy ; sw * id = copy ; id * copy')
    elif kd == 'def': sections['def'].append(f'# {src}\ndef {n[:-4]} = {r}')
    elif kd == 'rule' and n.split('.')[-1] in defs:               # copying and erasing a defined box is no assumption
        way = c.connect(c.rules[n].lhs, c.rules[n].rhs, [d + '_def' for d in defs if d + '_def' in c.rules])
        proof.append(f'rewrite {n} : {l}\n' + '\n'.join(f'  = {text(g)} by {w}' for g, w in way)); copies.append(f'rule {n} : {l} = {r}')
    elif kd == 'rule': sections['rule' if n in ax else 'structure'].append((f'# {src}\n' if n in ax else '') + f'rule {n} : {l} = {r}')
    else:
        proof.append(f'# {src}\nrewrite {n} : {l}\n' + '\n'.join(f'  = {text(g)} by {w}' for g, w in r))
        if n in goals: says.append(f'# {src}\nrule {n} : {l}\n  = {text(r[-1][0])}\n')
if copies: says += ['# ' + '-' * 60 + ' values can be copied and erased', *copies]
for k, title in (('def', 'definitions'), ('rule', 'axioms'), ('structure', 'values can be copied and erased')):
    if sections[k]: given += ['', '# ' + '-' * 60 + ' ' + title, *sections[k]]
for f, x in (('given', given), ('says', says), ('proof', proof)): open(f'{name}/{f}.chyp', 'w').write('\n'.join(x) + '\n')
print(name, f'{count} lemmas, {total} steps found, {sum(len(l[3]) for l in c.lines if l[0] == "rewrite")} rewrites')
