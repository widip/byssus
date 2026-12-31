"""Writes the theories in mersenne/: that 2^P - 1 is prime, with and without a granted theorem.

    python tools/mersenne.py trial_19 lucas_31 lucas_521     # into the library: more exponents than it comes with
    python tools/mersenne.py --root DIR pieces_31            # 2^31 - 1 by trying its 46,339 divisors: 73 MB, in 17 theories. Judging it takes 43 minutes of one processor
    python tools/mersenne.py --root DIR wrong                # a library of its own, with a wrong copy of the granted theorem and a proof of 0 = 1 from it

    granted/lucas_lehmer        the known theorem, and the boxes it speaks of
    mersenne/trial_P            2^P - 1 is prime, by trying every divisor up to its root. Nothing granted
    mersenne/lucas_P            the same statement, from the granted theorem

The facts of arithmetic (n_3 * n_4 ; mul = n_12) are worked out here with Python's integers and stand in each given.chyp. tests/test_mersenne.py works them out again.
Both kinds of proof are written the same way: one rule of Chyp for each step, or one `simp` that moves copies."""
import argparse
import os
import re

BOXES = '''gen copy : 1 -> 2
gen del : 1 -> 0
gen ite : 3 -> 1
gen lt : 2 -> 1
gen add : 2 -> 1
gen sub : 2 -> 1
gen mul : 2 -> 1
gen mod : 2 -> 1
gen is_prime : 1 -> 1
gen n_0 : 0 -> 1
gen n_1 : 0 -> 1
gen n_2 : 0 -> 1
gen n_4 : 0 -> 1
'''
CHOICE = '''
# ite(1, x, y) = x and ite(0, x, y) = y
rule ite_yes : n_1 * id * id ; ite = id * del
rule ite_no : n_0 * id * id ; ite = del * id
'''
GRANTED = '''# Theorem: the Lucas-Lehmer test, the half that says "is prime"
# Says: let p > 1, M = 2^p - 1, S(0) = 4 and S(i + 1) = S(i)^2 - 2. If M divides S(p - 2), then M is prime.
# Here: rounds(M, k, s) does k rounds of s -> (s s - 2) mod M. lucas(p) is what is left after p - 2 rounds from 4 mod M: 0 when M divides S(p - 2). As in Lean, p - 2 is 0
#   for p < 2: no rounds. ite(c, x, y) is x, or y if c is 0. So the rule says: "if 1 < p and lucas(p) < 1, then is_prime(2^p - 1) is 1". mod(a, b) is never below 0, so 0 is the only rest below 1.
#   is_prime(n) is 1 if n is prime and 0 if not. The rule says nothing when the rest is not 0. The other half (for p > 2, if M is prime then the rest is 0) is not used and not granted.
# Source: J. W. Bruce, A really trivial proof of the Lucas-Lehmer test, American Mathematical Monthly 100 (1993), 370-371. The idea is E. Lucas's (1876), who settled 2^127 - 1
#   with a test of this kind; the test as it is used now is D. H. Lehmer's. History: The sesquicentennial of the prime number 2^127 - 1, https://arxiv.org/abs/2608.05319
# Formal: Lean 4, mathlib, lucas_lehmer_sufficiency, Mathlib/NumberTheory/LucasLehmer.lean: for 1 < p, LucasLehmerTest p -> (mersenne p).Prime
# Original: not read
# Checked: the statement in mathlib's text (lucas_lehmer_sufficiency, and its definitions mersenne, sMod and LucasLehmerTest). The theorem and Bruce's entry in arXiv 2608.05319 through a summary, and https://t5k.org/notes/proofs/LucasLehmer.html, which proves this half; not Bruce's paper itself.
# Kind: proved

''' + BOXES + '''gen pow : 1 -> 1
gen rounds : 3 -> 1

'''


def draw(t, var):
    """t uses the wires of var in this order, any number of times. Copies come first, then a permutation, then the boxes"""
    order = []

    def go(t):
        if isinstance(t, str):
            if t in var:
                order.append(t)
                return 'id', 1
            return t, 0
        parts = [go(a)[0] for a in t[1:]]
        return '(' + ' * '.join(parts) + ' ; ' + t[0] + ')', 1
    body = go(t)[0]
    count = [order.count(v) for v in var]

    def copies(n):
        return {0: 'del', 1: 'id'}.get(n) or '(' + ' ; '.join(' * '.join(['id'] * i + ['copy']) for i in range(n - 1)) + ')'
    first = ' * '.join(copies(n) for n in count)
    starts, seen, perm = {}, 0, []
    for v, n in zip(var, count):
        starts[v], seen = seen, seen + n
    for v in order:
        perm.append(starts[v])
        starts[v] += 1
    out = []
    if any(n != 1 for n in count):
        out.append(first)
    if perm != sorted(perm):
        out.append(f'sw[{", ".join(map(str, perm))}]')
    return ' ; '.join([*out, body])


def rule(kind, name, var, a, b, note=''):
    show = lambda t: t if isinstance(t, str) else f'{t[0]}({", ".join(map(show, t[1:]))})'
    n = f'{note}: ' if note else ''
    return f'# {n}{show(a)} = {show(b)}\n{kind} {name} : {draw(a, var)}\n  = {draw(b, var)}\n'


def n(k):
    return f'n_{k}' if k >= 0 else f'n_m{-k}'


class Facts:
    """arithmetic on constants: each is a rule without inputs"""
    DO = dict(add=lambda a, b: a + b, sub=lambda a, b: a - b, mul=lambda a, b: a * b, mod=lambda a, b: a % b, lt=lambda a, b: int(a < b), pow=lambda a: 2**a)

    def __init__(self):
        self.rules, self.numbers = {}, {}

    def __call__(self, box, *args):
        out = self.DO[box](*args)
        self.rules.setdefault((box, *args), out)
        self.numbers.update(dict.fromkeys([*args, out]))
        return out

    def name(self, box, *args):
        return '.'.join([box, *(n(a)[2:] for a in args)])

    def text(self):
        out = [f'gen {n(k)} : 0 -> 1' for k in self.numbers if k not in (0, 1, 2, 4)]
        for k in self.numbers:
            out.append(f'rule dup.{n(k)} : {n(k)} ; copy = {n(k)} * {n(k)}')
            out.append(f'rule drop.{n(k)} : {n(k)} ; del = id0')
        out += [f'rule {self.name(*k)} : {" * ".join(map(n, k[1:]))} ; {k[0]} = {n(v)}' for k, v in self.rules.items()]
        return '\n'.join(out) + '\n'


class Chain:
    """a proof: from one diagram to the next, one rule each time"""

    def __init__(self, name, start):
        self.lines, self.now, self.steps = [f'rewrite {name} : {draw(start, ())}'], start, 0

    def to(self, t, by):
        self.now, self.steps = t, self.steps + 1
        self.lines.append(f'  = {t if isinstance(t, str) else draw(t, ())} by {by}')

    def join(self, start):
        """the steps after the first `start` lines as one step: simp, with all of their rules, those that erase first"""
        used = [r for l in self.lines[start:] for r in re.sub(r'^simp\(\+nodefs, |\)$', '', l.rsplit(' by ', 1)[1]).split(', ')]
        self.steps -= len(self.lines) - start - 1
        self.lines[start:] = [self.lines[-1].rsplit(' by ', 1)[0] + ' by ' + simp(*sorted(used, key=lambda r: r.startswith('dup')))]

    def text(self):
        return '\n'.join(self.lines) + '\n'


ROUND = ('ite', ('lt', 'n_0', 'k'), ('rounds', 'm', ('sub', 'k', 'n_1'), ('mod', ('sub', ('mul', 's', 's'), 'n_2'), 'm')), 's')
TRY = ('ite', ('lt', 'n', ('mul', 'd', 'd')), 'n_1', ('ite', ('lt', 'n_0', ('mod', 'n', 'd')), ('tries', 'n', ('add', 'd', 'n_1')), 'n_0'))
LUCAS = ('rounds', ('mersenne', 'p'), ('ite', ('lt', 'p', 'n_2'), 'n_0', ('sub', 'p', 'n_2')), ('mod', 'n_4', ('mersenne', 'p')))
THEOREM = ('ite', ('lt', 'n_1', 'p'), ('ite', ('lt', ('lucas', 'p'), 'n_1'), ('is_prime', ('mersenne', 'p')), 'n_1'), 'n_1')


def granted():
    return (GRANTED + '# mersenne(p) = 2^p - 1, where pow(p) is 2^p\ndef mersenne = pow * n_1 ; sub\n'
            + rule('rule', 'round', ('m', 'k', 's'), ('rounds', 'm', 'k', 's'), ROUND, 'k rounds are one round and k - 1 more')
            + '# lucas(p), what is left after p - 2 rounds. For p < 2 there are none\n' + f'def lucas = {draw(LUCAS, ("p",))}\n'
            + '# if 1 < p and lucas(p) < 1 then is_prime(mersenne(p)) = 1\n'
            + f'rule lucas_lehmer : {draw(THEOREM, ("p",))}\n  = n_1 * del\n')



PRIMES = """# What it is to be prime, by trying: is_prime(n) is 1 if n > 1 and no d from 2 on with d d <= n divides n. mathlib proves that this is the same as having no divisor
# but 1 and n: Nat.prime_def_le_sqrt, Mathlib/Data/Nat/Prime/Defs.lean. Here it is a definition, and tests/test_mersenne.py compares the two for small n.
"""


def primes():
    return (PRIMES + BOXES + 'gen tries : 2 -> 1\n' + CHOICE + '\n'
            + rule('rule', 'prime_is', ('n',), ('is_prime', 'n'), ('ite', ('lt', 'n_1', 'n'), ('tries', 'n', 'n_2'), 'n_0'))
            + rule('rule', 'one_try', ('n', 'd'), ('tries', 'n', 'd'), TRY, 'd passes if d d > n, or if there is a rest and d + 1 passes')
            + drops(ite=3, lt=2, add=2, mod=2, mul=2, tries=2))


def drops(**boxes):
    out = '\n# results that nobody uses can be left out. Every box here ends\n'
    for b, k in boxes.items():
        out += f'rule drop.{b} : {b} ; del = {" * ".join(["del"] * k)}\n'
    return out


SMALL = """rewrite yes_0 : n_1 * id * n_0 ; ite
  = id * n_0 ; id * del by ite_yes
  = id by drop.n_0
rewrite yes_1 : n_1 * id * n_1 ; ite
  = id * n_1 ; id * del by ite_yes
  = id by drop.n_1
rewrite no_1 : n_0 * n_1 * id ; ite
  = n_1 * id ; del * id by ite_no
  = id by drop.n_1
"""
simp = lambda *rules: f'simp(+nodefs, {", ".join(dict.fromkeys(rules))})'


def once(name, box, N, short, var, unfold, by, folds):
    """the round of a box for one n, for all other inputs: so that n is not copied in each round"""
    rest = ' * '.join(['id'] * len(var))
    put = lambda t, new: N if t == new[0] else t if isinstance(t, str) else tuple([t[0], *(put(a, new) for a in t[1:])])
    closed = put(unfold, (folds, N))
    fold = lambda t: t if isinstance(t, str) else (short, *map(fold, t[2:])) if t[0] == box else (t[0], *map(fold, t[1:]))
    return (f'def {short} = {N} * {rest} ; {box}\nrewrite {short}_round : {short}\n  = {N} * {rest} ; {box} by {short}_def\n'
            f'  = {N} * {rest} ; {draw(unfold, (folds, *var))} by {by}\n  = {draw(closed, var)} by {simp("dup." + N)}\n'
            f'  = {draw(fold(closed), var)} by -{short}_def\n')


def trial(p):
    M, f = 2**p - 1, Facts()
    N = n(M)
    f('lt', 1, M)
    lines = [SMALL + once('try_round', 'tries', N, 'try', ('d',), TRY, 'one_try', 'n')]
    top = Chain(f'prime_{M}', ('is_prime', N))
    d, c = 2, top
    T = ('ite', ('lt', N, ('mul', 'd', 'd')), 'n_1', ('ite', ('lt', 'n_0', ('mod', N, 'd')), ('try', ('add', 'd', 'n_1')), 'n_0'))
    c.to(('ite', ('lt', 'n_1', N), ('tries', N, 'n_2'), 'n_0'), simp('prime_is', 'dup.' + N))
    c.to(('ite', 'n_1', ('tries', N, 'n_2'), 'n_0'), f.name('lt', 1, M))
    c.to(('tries', N, 'n_2'), 'yes_0')
    c.to(('try', 'n_2'), '-try_def')
    # a proof of its own for every 50 divisors, so that Chyp can judge many side by side
    parts, start = [], 2
    while True:
        end = d
        q = Chain(f'from_{start}', ('try', n(start)))
        done = False
        while not done and end < start + 50:
            D, more = n(end), ('try', ('add', n(end), 'n_1'))
            rest = lambda m: ('ite', ('lt', 'n_0', m), more, 'n_0')
            square = f('mul', end, end)
            q.to(f'{D} ; {draw(T, ("d",))}', 'try_round')
            begun = len(q.lines)
            q.to(('ite', ('lt', N, ('mul', D, D)), 'n_1', rest(('mod', N, D))), simp('dup.' + D))
            q.to(('ite', ('lt', N, n(square)), 'n_1', rest(('mod', N, D))), f.name('mul', end, end))
            past = f('lt', M, square)
            q.to(('ite', n(past), 'n_1', rest(('mod', N, D))), f.name('lt', M, square))
            if past:
                q.to('n_1', simp('ite_yes', 'try_def', 'drop.ite', 'drop.lt', 'drop.mod', 'drop.tries', 'drop.add', 'drop.n_0', 'drop.n_1', 'drop.' + N, 'drop.' + D))
                done = True
                break
            q.to(rest(('mod', N, D)), 'no_1')
            r = f('mod', M, end)
            assert r, f'{end} divides {M}'
            q.to(rest(n(r)), f.name('mod', M, end))
            f('lt', 0, r)
            q.to(('ite', 'n_1', more, 'n_0'), f.name('lt', 0, r))
            q.to(more, 'yes_0')
            f('add', end, 1)
            q.to(('try', n(end + 1)), f.name('add', end, 1))
            q.join(begun)
            end += 1
        parts.append((q, start, None if done else end))
        if done:
            break
        start = d = end
    for q, start, end in parts:
        lines.append(q.text())
    for q, start, end in parts:
        top.to(('try', n(end)) if end else 'n_1', f'from_{start}')
    lines.append(top.text())
    given = (f'# {M} = 2^{p} - 1 is prime, by trying: what is assumed is what prime means, choices, and arithmetic on constants\nimport mersenne.primes\n\n'
             f'# ------------------------------------------------------------ arithmetic, worked out by machine: {len(f.rules):,} facts\n' + f.text())
    return given, says(f'trial_{p}', M), f'import mersenne.trial_{p}.given\n\n' + '\n'.join(lines), len(f.rules)


def pieces(p, many):
    """trial_P for a larger P: the same proof in theories of their own, trial_P/part_K, each with some of the divisors"""
    M, N = 2**p - 1, n(2**p - 1)
    whole = f'mersenne.trial_{p}'
    write_all = {}
    shared = f'# {M} = 2^{p} - 1, held fixed: try(d) is tries({M}, d)\nimport mersenne.primes\n\ngen {N} : 0 -> 1\ndef try = {N} * id ; tries\n'
    write_all[f'mersenne/at_{p}.chyp'] = shared
    given, _, proof, facts = trial(p)
    head, body = proof.split('\nrewrite from_2 :')[0], []
    chunks = [c for c in ('\nrewrite from_2 :' + proof.split('\nrewrite from_2 :', 1)[1]).split('\nrewrite ') if c.strip()]
    rounds, top = [c for c in chunks if c.startswith('from_')], next(c for c in chunks if c.startswith('prime_'))
    head = head.split('\n\n', 1)[1].replace(f'def try = {N} * id ; tries\n', '')
    f = {l.split()[1]: l for l in given.splitlines() if l.startswith('rule ') and not l.startswith(('rule dup', 'rule drop'))}
    consts = lambda text: [k for k in dict.fromkeys(re.findall(r'\bn_\d+\b', text))]
    old = ('n_0', 'n_1', 'n_2', 'n_4', N)

    def given_for(text, note):
        used = [f[u] for u in dict.fromkeys(re.findall(r'\b(?:add|mul|lt|mod)\.[\d.]+\d', text))]
        all_ = consts(text + '\n'.join(used) + ' n_0 n_1 n_2 n_4 ')
        return (f'# {note}\nimport mersenne.at_{p}\n\n# ------------------------------------------------------------ arithmetic, worked out by machine: {len(used):,} facts\n'
                + '\n'.join([f'gen {k} : 0 -> 1' for k in all_ if k not in old] + [x for k in all_ for x in (f'rule dup.{k} : {k} ; copy = {k} * {k}', f'rule drop.{k} : {k} ; del = id0')] + used) + '\n')
    size, tops, imports = -(-len(rounds) // many), [], []
    for i in range(0, len(rounds), size):
        mine, name = rounds[i:i + size], f'part_{i // size + 1}'
        a = int(mine[0].split()[0][5:])
        end = re.findall(r'^  = (.*) by ', mine[-1], re.M)[-1].strip('()')
        text = head + '\n' + '\n'.join('rewrite ' + m for m in mine) + f'\nrewrite tried_{a} : {n(a)} ; try\n'
        for m in mine:
            text += f'  = {re.findall(r"^  = (.*) by ", m, re.M)[-1]} by {m.split()[0]}\n'
        write_all[f'mersenne/trial_{p}/{name}/given.chyp'] = given_for(text, f'{M}: some of the divisors, from {a} on')
        write_all[f'mersenne/trial_{p}/{name}/says.chyp'] = f'import {whole}.{name}.given\n\nrule tried_{a} : {n(a)} ; try = {end}\n'
        write_all[f'mersenne/trial_{p}/{name}/proof.chyp'] = f'import {whole}.{name}.given\n\n{text}'
        tops.append(f'  = {end} by tried_{a}\n')
        imports.append(f'import {whole}.{name}.says\n')
    lines = [l for l in ('rewrite ' + top).splitlines() if l.strip() and ' by from_' not in l]
    last = SMALL + '\n'.join(lines) + '\n' + ''.join(tops)
    # the last theory names every number where one part ends and the next starts
    write_all[f'mersenne/trial_{p}/whole/given.chyp'] = given_for(last, f'{M} = 2^{p} - 1 is prime, by trying')
    write_all[f'mersenne/trial_{p}/whole/says.chyp'] = says(f'trial_{p}.whole', M)
    write_all[f'mersenne/trial_{p}/whole/proof.chyp'] = f'import {whole}.whole.given\n' + ''.join(imports) + '\n' + last
    return write_all, facts


def says(theory, M):
    return f'import mersenne.{theory}.given\n\n# is_prime({M}) = 1\nrule prime_{M} : {n(M)} ; is_prime = n_1\n'


def lucas(p):
    M, f = 2**p - 1, Facts()
    N, P = n(M), n(p)
    f('pow', p), f('sub', 2**p, 1), f('lt', p, 2), f('sub', p, 2), f('lt', 1, p), f('lt', 0, 1)
    lines = [SMALL + once('do_round', 'rounds', N, 'do', ('k', 's'), ROUND, 'round', 'm'),
             f'rewrite mersenne_{p} : {P} ; mersenne\n  = {P} * n_1 ; pow * id ; sub by mersenne_def\n  = {n(2**p)} * n_1 ; sub by {f.name("pow", p)}\n  = {N} by {f.name("sub", 2**p, 1)}\n']
    c = Chain(f'lucas_{p}', ('lucas', P))
    start = ('sub', P, 'n_2')
    D = ('ite', ('lt', 'n_0', 'k'), ('do', ('sub', 'k', 'n_1'), ('mod', ('sub', ('mul', 's', 's'), 'n_2'), N)), 's')
    c.to(('rounds', ('mersenne', P), ('ite', ('lt', P, 'n_2'), 'n_0', start), ('mod', 'n_4', ('mersenne', P))), simp('lucas_def', 'dup.' + P))
    c.to(('rounds', N, ('ite', ('lt', P, 'n_2'), 'n_0', start), ('mod', 'n_4', N)), simp(f'mersenne_{p}'))
    c.to(('do', ('ite', ('lt', P, 'n_2'), 'n_0', start), ('mod', 'n_4', N)), '-do_def')
    c.to(('do', ('ite', 'n_0', 'n_0', start), ('mod', 'n_4', N)), f.name('lt', p, 2))
    c.to(('do', start, ('mod', 'n_4', N)), simp('ite_no', 'drop.n_0'))
    k = f('sub', p, 2)
    c.to(('do', n(k), ('mod', 'n_4', N)), f.name('sub', p, 2))
    s = f('mod', 4, M)
    c.to(('do', n(k), n(s)), f.name('mod', 4, M))
    while True:
        K, S = n(k), n(s)
        after = lambda x: ('do', ('sub', K, 'n_1'), x)
        step = ('mod', ('sub', ('mul', S, S), 'n_2'), N)
        c.to(f'{K} * {S} ; {draw(D, ("k", "s"))}', 'do_round')
        begun = len(c.lines)
        c.to(('ite', ('lt', 'n_0', K), after(step), S), simp('dup.' + S, 'dup.' + K))
        go = f('lt', 0, k)
        c.to(('ite', n(go), after(step), S), f.name('lt', 0, k))
        if not go:
            c.to(S, simp('ite_no', 'do_def', 'drop.rounds', 'drop.mod', 'drop.sub', 'drop.mul', 'drop.n_1', 'drop.n_2', 'drop.' + N, 'drop.' + S, 'drop.' + K))
            break
        c.to(after(step), simp('ite_yes', 'drop.' + S))
        k2, sq = f('sub', k, 1), f('mul', s, s)
        c.to(('do', n(k2), step), f.name('sub', k, 1))
        c.to(('do', n(k2), ('mod', ('sub', n(sq), 'n_2'), N)), f.name('mul', s, s))
        less = f('sub', sq, 2)
        c.to(('do', n(k2), ('mod', n(less), N)), f.name('sub', sq, 2))
        k, s = k2, f('mod', less, M)
        c.to(('do', n(k), n(s)), f.name('mod', less, M))
        c.join(begun)
    assert s == 0, f'the test says nothing about 2^{p} - 1'
    lines.append(c.text())
    c = Chain(f'prime_{M}', ('is_prime', N))
    mine = ('is_prime', N)
    c.to(('ite', 'n_1', mine, 'n_1'), '-yes_1')
    c.to(('ite', 'n_1', ('ite', 'n_1', mine, 'n_1'), 'n_1'), '-yes_1')
    c.to(('ite', 'n_1', ('ite', ('lt', 'n_0', 'n_1'), mine, 'n_1'), 'n_1'), f'-{f.name("lt", 0, 1)}')
    c.to(('ite', 'n_1', ('ite', ('lt', ('lucas', P), 'n_1'), mine, 'n_1'), 'n_1'), f'-lucas_{p}')
    c.to(('ite', ('lt', 'n_1', P), ('ite', ('lt', ('lucas', P), 'n_1'), mine, 'n_1'), 'n_1'), f'-{f.name("lt", 1, p)}')
    c.to(('ite', ('lt', 'n_1', P), ('ite', ('lt', ('lucas', P), 'n_1'), ('is_prime', ('mersenne', P)), 'n_1'), 'n_1'), f'-mersenne_{p}')
    c.to(f'{P} ; {draw(THEOREM, ("p",))}', simp('dup.' + P))
    c.to(f'{P} * n_1 ; del * id', 'lucas_lehmer')
    c.to('n_1', 'drop.' + P)
    lines.append(c.text())
    given = (f'# {M} = 2^{p} - 1 is prime, from the Lucas-Lehmer test: what is assumed is that theorem, choices, and arithmetic on constants\nimport granted.lucas_lehmer\n'
             + CHOICE + drops(lt=2, sub=2, mul=2, mod=2, rounds=3)
             + f'\n# ------------------------------------------------------------ arithmetic, worked out by machine: {len(f.rules):,} facts\n' + f.text())
    return given, says(f'lucas_{p}', M), f'import mersenne.lucas_{p}.given\n\n' + '\n'.join(lines), len(f.rules)


def write(root, path, text):
    path = os.path.join(root, path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)


def wrong():
    """the granted theorem copied without "1 < p", and what follows for p = 1. In a library of its own, so that nothing can import it"""
    bad = granted().split('# if 1 < p and lucas(p) < 1')[0].replace('# Theorem: the Lucas-Lehmer test', '# Theorem: WRONG COPY of the Lucas-Lehmer test')
    without = THEOREM[2]
    bad += '# WRONG: "1 < p" is missing\n' + f'rule lucas_lehmer : {draw(without, ("p",))}\n  = n_1 * del\n'
    f = Facts()
    f('pow', 1), f('sub', 2, 1), f('lt', 1, 2), f('mod', 4, 1), f('lt', 0, 0), f('lt', 0, 1), f('lt', 1, 1)
    given = ('# From a wrong copy of a true theorem: 0 = 1. The arithmetic and the definition of prime are the same as in the right proofs\nimport granted.lucas_lehmer\nimport mersenne.primes\n'
             + drops(sub=2, rounds=3).replace('results', 'more results') + '\n# arithmetic\n' + f.text())
    P = 'n_1'
    c = Chain('no_rounds', ('lucas', P))
    start, one = ('sub', P, 'n_2'), ('mersenne', P)
    c.to(('rounds', one, ('ite', ('lt', P, 'n_2'), 'n_0', start), ('mod', 'n_4', one)), simp('lucas_def', 'dup.n_1'))
    c.to(('rounds', 'n_1', ('ite', ('lt', P, 'n_2'), 'n_0', start), ('mod', 'n_4', 'n_1')), simp('mersenne_1'))
    c.to(('rounds', 'n_1', ('ite', 'n_1', 'n_0', start), ('mod', 'n_4', 'n_1')), f.name('lt', 1, 2))
    c.to(('rounds', 'n_1', 'n_0', ('mod', 'n_4', 'n_1')), simp('ite_yes', 'drop.sub', 'drop.n_1', 'drop.n_2'))
    c.to(('rounds', 'n_1', 'n_0', 'n_0'), f.name('mod', 4, 1))
    c.to(f'n_1 * n_0 * n_0 ; {draw(ROUND, ("m", "k", "s"))}', 'round')
    step = lambda k, s: ('rounds', 'n_1', ('sub', k, 'n_1'), ('mod', ('sub', ('mul', s, s), 'n_2'), 'n_1'))
    c.to(('ite', ('lt', 'n_0', 'n_0'), step('n_0', 'n_0'), 'n_0'), simp('dup.n_0', 'dup.n_1'))
    c.to(('ite', 'n_0', step('n_0', 'n_0'), 'n_0'), f.name('lt', 0, 0))
    c.to('n_0', simp('ite_no', 'drop.rounds', 'drop.sub', 'drop.mod', 'drop.mul', 'drop.n_0', 'drop.n_1', 'drop.n_2'))
    q = Chain('not_prime', ('is_prime', 'n_1'))
    q.to(('ite', ('lt', 'n_1', 'n_1'), ('tries', 'n_1', 'n_2'), 'n_0'), simp('prime_is', 'dup.n_1'))
    q.to(('ite', 'n_0', ('tries', 'n_1', 'n_2'), 'n_0'), f.name('lt', 1, 1))
    q.to('n_0', simp('ite_no', 'drop.tries', 'drop.n_1', 'drop.n_2'))
    z, mine = Chain('zero_is_one', 'n_0'), ('is_prime', 'n_1')
    z.to(mine, '-not_prime')
    z.to(('ite', 'n_1', mine, 'n_1'), '-yes_1')
    z.to(('ite', ('lt', 'n_0', 'n_1'), mine, 'n_1'), f'-{f.name("lt", 0, 1)}')
    z.to(('ite', ('lt', ('lucas', P), 'n_1'), mine, 'n_1'), '-no_rounds')
    z.to(('ite', ('lt', ('lucas', P), 'n_1'), ('is_prime', one), 'n_1'), '-mersenne_1')
    z.to(f'n_1 ; {draw(without, ("p",))}', simp('dup.n_1'))
    z.to('n_1 * n_1 ; id * del', 'lucas_lehmer')
    z.to('n_1', 'drop.n_1')
    first = 'rewrite mersenne_1 : n_1 ; mersenne\n  = n_1 * n_1 ; pow * id ; sub by mersenne_def\n  = n_2 * n_1 ; sub by pow.1\n  = n_1 by sub.2.1\n'
    return {'granted/lucas_lehmer.chyp': bad, 'mersenne/primes.chyp': primes(), 'mersenne/zero/given.chyp': given,
            'mersenne/zero/says.chyp': 'import mersenne.zero.given\n\n# 0 = 1\nrule zero_is_one : n_0 = n_1\n',
            'mersenne/zero/proof.chyp': 'import mersenne.zero.given\n\n' + '\n'.join([SMALL, first, c.text(), q.text(), z.text()])}


def main():
    args = argparse.ArgumentParser(description='Write theories that say that 2^P - 1 is prime.')
    args.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    args.add_argument('which', nargs='+', help='trial_P, lucas_P, pieces_P or wrong')
    args = args.parse_args()
    root, which = args.root, args.which
    if 'wrong' in which:
        if os.path.exists(os.path.join(root, 'tools')):
            raise SystemExit('the wrong copy needs a --root of its own, not the library')
        for path, text in wrong().items():
            write(root, path, text)
        return
    write(root, 'granted/lucas_lehmer.chyp', granted())
    write(root, 'mersenne/primes.chyp', primes())
    for w in which:
        kind, p = w.split('_')
        if kind == 'pieces':
            files, facts = pieces(int(p), 16)
            for path, text in files.items():
                write(root, path, text)
            steps = sum(t.count(' by ') for k, t in files.items() if k.endswith('proof.chyp'))
            print(w, f'{facts:,} facts, {steps:,} steps, {sum(map(len, files.values())):,} characters')
            continue
        given, said, proof, facts = dict(trial=trial, lucas=lucas)[kind](int(p))
        for file, text in dict(given=given, says=said, proof=proof).items():
            write(root, f'mersenne/{w}/{file}.chyp', text)
        print(w, f'{facts:,} facts, {proof.count(" by "):,} steps, {len(given) + len(proof):,} characters')


if __name__ == '__main__':
    main()
