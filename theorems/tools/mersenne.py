"""Writes the theories in mersenne/: that 2^P - 1 is prime, with and without a granted theorem.

    python tools/mersenne.py trial_19 lucas_31 lucas_521     # into the library: more exponents than it comes with
    python tools/mersenne.py --root DIR pieces_31            # 2^31 - 1 by trying its 46,339 divisors: 73 MB, in 17 theories. Judging it takes 43 minutes of one processor
    python tools/mersenne.py --root DIR wrong                # a library of its own, with a wrong copy of the granted theorem and a proof of 0 = 1 from it

    granted/lucas_lehmer        the known theorem, and the boxes it speaks of
    mersenne/trial_P            2^P - 1 is prime, by trying every divisor up to its root. Nothing granted
    mersenne/lucas_P            the same statement, from the granted theorem

The facts of arithmetic (n_3 * n_4 ; mul = n_12) are worked out here with Python's integers and stand in each given.chyp. tests/test_mersenne.py works them out again.
Both kinds of proof are written the same way: one `simp` does about 20 rounds. It unfolds a round only when the question before it has its answer, and stops at a name for the next round."""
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


ROUNDS = 20     # rounds in one simp: at most 12 rewrites each, and Chyp stops at 255


def trial(p):
    M, f = 2**p - 1, Facts()
    N = n(M)
    f('lt', 1, M)
    # try(d) asks whether d d > n; past answers that question, and if not asks for the rest; left answers that one
    lines = [SMALL + f"""def try = {N} * id ; tries
def left = id * id * n_0 ; id * (id * n_1 ; add ; try) * id ; ite
def past = id * copy ; id * (n_0 * ({N} * id ; mod) ; lt) * id ; id * left ; id * n_1 * id ; ite
rewrite try_asks : try
  = {N} * id ; tries by try_def
  = {N} * id ; {draw(TRY, ('n', 'd'))} by one_try
  = copy ; id * copy ; ({N} * (id * id ; mul) ; lt) * id ; past by simp(+nodefs, try_def, left_def, past_def, dup.{N})
rewrite past_no : n_0 * id ; past
  = copy ; (n_0 * ({N} * id ; mod) ; lt) * id ; left by simp(+nodefs, past_def, ite_no, drop.n_1)
rewrite past_yes : n_1 * id ; past
  = copy ; n_1 * del * del by simp(+nodefs, past_def, left_def, try_def, ite_yes, drop.ite, drop.lt, drop.mod, drop.tries, drop.add, drop.n_0, drop.n_1, drop.{N})
rewrite left_yes : n_1 * id ; left
  = (id * n_1 ; add) ; try by simp(+nodefs, left_def, ite_yes, drop.n_0)
"""]
    # a proof of its own for every ROUNDS divisors, so that Chyp can judge many side by side
    d, starts = 2, [2]
    while True:
        rules = []
        for d in range(starts[-1], starts[-1] + ROUNDS):
            done = f('lt', M, f('mul', d, d))
            rules += ['dup.' + n(d), f.name('mul', d, d), f.name('lt', M, d * d)]
            if done:
                rules += ['past_yes', 'drop.' + n(d)]
                break
            rest = f('mod', M, d)
            assert rest, f'{d} divides {M}'
            f('lt', 0, rest), f('add', d, 1)
            rules += ['past_no', f.name('mod', M, d), f.name('lt', 0, rest), 'left_yes', f.name('add', d, 1)]
        here = starts[-1]
        if done:
            lines.append(f'rewrite from_{here} : ({n(here)} ; try)\n  = n_1 by {simp("try_asks", *rules)}\n')
            break
        starts.append(d + 1)
        lines.append(f'def at_{d + 1} = {n(d + 1)} ; try\nrewrite from_{here} : ({n(here)} ; try)\n  = ({n(d + 1)} ; try) by {simp(f"-at_{d + 1}_def", "try_asks", *rules)}\n')
    c = Chain(f'prime_{M}', ('is_prime', N))
    c.to(('tries', N, 'n_2'), simp('prime_is', 'dup.' + N, f.name('lt', 1, M), 'yes_0'))
    c.to(('try', 'n_2'), '-try_def')
    c.to('n_1', simp(*(f'from_{a}' for a in starts)))
    lines.append(c.text())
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
    rounds = re.findall(r'(?m)^((?:def at_\d+ = .*\n)?rewrite from_\d+ :.*\n  = .*\n)', proof)
    head = proof[:proof.index(rounds[0])].split('\n\n', 1)[1].replace(f'def try = {N} * id ; tries\n', '')
    top = proof[proof.index(f'rewrite prime_{M} '):]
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
        a = int(re.search(r'rewrite from_(\d+)', mine[0])[1])
        end = re.findall(r'^  = (.*) by ', mine[-1], re.M)[-1].strip('()')
        froms = [re.search(r'rewrite (from_\d+)', m)[1] for m in mine]
        text = head + '\n' + '\n'.join(mine) + f'\nrewrite tried_{a} : {n(a)} ; try\n'
        for b in range(0, len(mine), 200):
            last = mine[b:b + 200][-1]
            text += f'  = {re.findall(r"^  = (.*) by ", last, re.M)[-1]} by {simp(*froms[b:b + 200])}\n'
        write_all[f'mersenne/trial_{p}/{name}/given.chyp'] = given_for(text, f'{M}: some of the divisors, from {a} on')
        write_all[f'mersenne/trial_{p}/{name}/says.chyp'] = f'import {whole}.{name}.given\n\nrule tried_{a} : {n(a)} ; try = {end}\n'
        write_all[f'mersenne/trial_{p}/{name}/proof.chyp'] = f'import {whole}.{name}.given\n\n{text}'
        tops.append(f'  = {end} by tried_{a}\n')
        imports.append(f'import {whole}.{name}.says\n')
    lines = [l for l in top.splitlines() if l.strip() and 'from_' not in l]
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
    step = f'(id * n_1 ; sub) * (((id * id ; mul) * n_2 ; sub) * {N} ; mod) * id'
    # do(k, s) asks whether 0 < k; then answers it: one more round, or s
    lines = [SMALL + f"""def do = {N} * id * id ; rounds
def then = id * id * (copy ; id * copy) ; id * {step} ; id * do * id ; ite
rewrite do_asks : do
  = {N} * id * id ; rounds by do_def
  = {N} * id * id ; {draw(ROUND, ('m', 'k', 's'))} by round
  = copy * id ; (n_0 * id ; lt) * id * id ; then by simp(+nodefs, do_def, then_def, dup.{N})
rewrite then_yes : n_1 * id * id ; then
  = id * (copy ; id * copy) ; {step} ; do * del by simp(+nodefs, then_def, ite_yes)
rewrite then_no : n_0 * id * id ; then
  = id * (copy ; id * copy) ; del * del * del * id by simp(+nodefs, then_def, ite_no, do_def, drop.rounds, drop.mod, drop.sub, drop.mul, drop.n_1, drop.n_2, drop.{N})
""", f'rewrite mersenne_{p} : {P} ; mersenne\n  = {N} by {simp("mersenne_def", f.name("pow", p), f.name("sub", 2**p, 1))}\n']
    f('sub', p, 2), f('mod', 4, M)
    k, s, todo = p - 2, 4 % M, []
    while True:
        rules = ['dup.' + n(k), f.name('lt', 0, k)]
        todo.append((k, s, rules))
        if not f('lt', 0, k):
            rules += ['then_no', 'dup.' + n(s), 'drop.' + n(s), 'drop.' + n(k)]
            break
        square = f('mul', s, s)
        less = f('sub', square, 2)
        after = f('mod', less, M)
        f('sub', k, 1)
        rules += ['then_yes', f.name('sub', k, 1), 'dup.' + n(s), 'drop.' + n(s), f.name('mul', s, s), f.name('sub', square, 2), f.name('mod', less, M)]
        k, s = k - 1, after
    assert s == 0, f'the test says nothing about 2^{p} - 1'
    # from the last rounds to the first: each simp stops where the one before it began
    before = []
    for i in range((len(todo) - 1) // ROUNDS * ROUNDS, -1, -ROUNDS):
        part = todo[i:i + ROUNDS]
        k, s, _ = part[0]
        lines.append(f'rewrite rounds_{k} : ({n(k)} * {n(s)} ; do)\n  = n_0 by {simp(*before, "do_asks", *(r for _, _, rules in part for r in rules))}\n')
        before = [f'rounds_{k}']
    c = Chain(f'lucas_{p}', ('lucas', P))
    c.to(('rounds', N, n(p - 2), n(4 % M)), simp('lucas_def', 'dup.' + P, f'mersenne_{p}', f.name('lt', p, 2), 'ite_no', 'drop.n_0', f.name('sub', p, 2), f.name('mod', 4, M)))
    c.to(('do', n(p - 2), n(4 % M)), '-do_def')
    c.to('n_0', before[0])
    lines.append(c.text())
    c = Chain(f'prime_{M}', ('is_prime', N))
    c.to(f'{P} ; {draw(THEOREM, ("p",))}', simp('dup.' + P, f.name('lt', 1, p), f'lucas_{p}', f.name('lt', 0, 1), f'mersenne_{p}', 'yes_1'))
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
