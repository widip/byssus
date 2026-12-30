"""Writes the proof that a list of products computes the matrix product: theories algebra/multiples, algebra/vectors and matrices/NAME.

    python tools/bilinear.py strassen

Nothing here is trusted: tools/check.py gives every step to Chyp. The way of the proof:

1. bilinear/products: what a list of products computes depends only on its sum in the tensor product. That is for any size and any matrices.
2. For each entry of C, entryNN proves that the sum of the algorithm in the tensor product is the sum of the plain product. No matrix occurs in it.
   A product (l e)(r f) there is a matrix of numbers, l^T r: the row l goes to the other side. So all that is left is to add matrices of whole numbers.
3. The first applied to the second is the matrix product."""
import json
import os
import re
import sys
from fractions import Fraction as F

os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# ---------------------------------------------------------------- drawing
def par(xs): return ' * '.join(x if ';' not in x else f'({x})' for x in xs if x) or 'id0'
def rep(b, n): return par([b] * n)
def ids(n): return rep('id', n)
def sw(p): return f'sw[{", ".join(map(str, p))}]' if list(p) != list(range(len(p))) else ''
def seq(*xs): return ' ; '.join(x for x in xs if x)
def zip_(n, k=2): return sw([j * n + i for i in range(n) for j in range(k)])          # k bundles of n wires: the first of each, the second ...
def x(n): return f'x.{n}' if n >= 0 else f'x.m{-n}'

class File:
    def __init__(s): s.lines, s.done = [], set()
    def add(s, *l): s.lines += l
    def rewrite(s, name, first, *steps):
        assert name not in s.done, name
        s.done.add(name)
        s.lines.append(f'rewrite {name} : {first}\n' + '\n'.join(f'  = {t} by {why}' for t, why in steps))
        s.sides = getattr(s, 'sides', {}); s.sides[name] = first, steps[-1][0]
    def rule(s, name): return f'rule {name} : {s.sides[name][0]} = {s.sides[name][1]}'
def simp(*r): return f'simp({", ".join(["+nodefs", *dict.fromkeys(r)])})'

def write(theory, given, says, proof):
    os.makedirs(theory, exist_ok=True)
    mod = theory.replace('/', '.')
    for f, l in (('given', given), ('says', [f'import {mod}.given', *says]), ('proof', proof)):
        open(f'{theory}/{f}.chyp', 'w').write('\n'.join(l) + '\n')

BASE = 'algebra.group', 'algebra.halving', 'bilinear.tensor', 'bilinear.products', 'algebra.multiples', 'algebra.vectors'
COPIES = ('copy_assoc', 'copy_del_l', 'copy_del_r')

# ---------------------------------------------------------------- algebra/multiples
def multiples(top):
    given = ['# x.3 is three times a value, x.m3 is minus three times.', 'import bilinear.tensor.given', '', 'def x.0 = del ; zero']
    given += [f'def x.{n} = copy ; x.{n-1} * id ; add' for n in range(1, top + 1)] + [f'def x.m{n} = x.{n} ; neg' for n in range(1, top + 1)]
    p = File(); R = range(-top, top + 1)
    p.rewrite('copy_four', 'copy ; copy * copy ; id * sw * id', ('copy ; id * copy ; id * copy * id ; id * sw * id', simp('copy_assoc')),
              ('copy ; id * copy ; id * copy * id', 'copy_comm'), ('copy ; copy * copy', simp('copy_assoc')))
    p.rewrite('x_one', 'x.1', ('id', simp('x.1_def', 'x.0_def', 'copy_del_l', 'zero_add')))
    for n in R:                                                     # opposite
        if n > 0: p.rewrite(f'opp.{x(n)}', f'{x(n)} ; neg', (x(-n), f'-{x(-n)}_def'))
        elif n == 0: p.rewrite(f'opp.{x(n)}', 'x.0 ; neg', ('del ; zero ; neg', 'x.0_def'), ('del ; zero', 'neg_zero'), ('x.0', '-x.0_def'))
        else: p.rewrite(f'opp.{x(n)}', f'{x(n)} ; neg', (f'{x(-n)} ; neg ; neg', f'{x(n)}_def'), (x(-n), 'neg_neg'))
    p.rewrite('neg_add_self', 'copy ; neg * id ; add', ('copy ; sw ; neg * id ; add', '-copy_comm'), ('copy ; id * neg ; add', '-add_turn'), ('zero * del', 'add_neg'))
    for n in range(-top, top):                                      # one more
        if n >= 0: p.rewrite(f'next.{x(n)}', f'copy ; {x(n)} * id ; add', (x(n + 1), f'-{x(n+1)}_def'))
        else:
            m = -n
            p.rewrite(f'next.{x(n)}', f'copy ; {x(n)} * id ; add',
                      (f'copy ; (copy ; {x(m-1)} * id ; add ; neg) * id ; add', simp(f'{x(n)}_def', f'{x(m)}_def')),
                      (f'copy ; (copy ; ({x(m-1)} ; neg) * neg ; add) * id ; add', 'neg_add'),
                      (f'copy ; ({x(m-1)} ; neg) * (copy ; neg * id ; add) ; add', simp('copy_assoc', 'add_assoc')),
                      (f'copy ; ({x(m-1)} ; neg) * (zero * del) ; add', 'neg_add_self'),
                      (f'{x(m-1)} ; neg', simp('copy_del_r', 'add_zero')), (x(1 - m), f'opp.{x(m-1)}'))
    S = lambda m, n: f'sum.{x(m)}.{x(n)}'
    lhs = lambda m, n: f'copy ; {x(m)} * {x(n)} ; add'
    for m in R: p.rewrite(S(m, 0), lhs(m, 0), (x(m), simp('x.0_def', 'copy_del_r', 'add_zero')))
    for n in range(1, top + 1):
        for m in range(-top, top + 1 - n):
            p.rewrite(S(m, n), lhs(m, n), (f'copy ; {x(m)} * (copy ; {x(n-1)} * id ; add) ; add', f'{x(n)}_def'),
                      (f'copy ; (copy ; {x(m)} * {x(n-1)} ; add) * id ; add', simp('copy_assoc', 'add_assoc')),
                      (f'copy ; {x(m+n-1)} * id ; add', S(m, n - 1)), (x(m + n), f'next.{x(m+n-1)}'))
    for n in range(1, top + 1):
        for m in range(n - top, top + 1):
            p.rewrite(S(m, -n), lhs(m, -n), (f'copy ; ({x(-m)} ; neg) * {x(-n)} ; add', f'-opp.{x(-m)}'), (f'copy ; ({x(-m)} ; neg) * ({x(n)} ; neg) ; add', f'-opp.{x(n)}'),
                      (f'copy ; {x(-m)} * {x(n)} ; add ; neg', '-neg_add'), (f'{x(n-m)} ; neg', S(-m, n)), (x(m - n), f'opp.{x(n-m)}'))
    def both(name, l, r, zero, step, neg):
        """a law for all multiples: zero, one more, and the opposite"""
        for n in range(0, top + 1):
            if n == 0: p.rewrite(f'{name}.x.0', l('x.0'), (r('x.0'), zero))
            else: p.rewrite(f'{name}.x.{n}', l(x(n)), *step(n), (r(x(n)), f'-{x(n)}_def'))
        for n in range(1, top + 1):
            p.rewrite(f'{name}.x.m{n}', l(x(-n)), (l(f'({x(n)} ; neg)'), f'{x(-n)}_def'), *neg(n), (r(x(-n)), simp(f'{x(-n)}_def')))
    both('add', lambda c: f'add ; {c}', lambda c: f'{c} * {c} ; add', simp('x.0_def', 'drop.add', 'zero_add'),
         lambda n: [(f'add ; copy ; {x(n-1)} * id ; add', f'{x(n)}_def'), (f'copy * copy ; id * sw * id ; add * add ; {x(n-1)} * id ; add', 'dup.add'),
                    (f'copy * copy ; id * sw * id ; ({x(n-1)} * {x(n-1)} ; add) * add ; add', f'add.{x(n-1)}'),
                    (f'(copy ; {x(n-1)} * id ; add) * (copy ; {x(n-1)} * id ; add) ; add', 'add_four'),
                    (f'{x(n)} * (copy ; {x(n-1)} * id ; add) ; add', f'-{x(n)}_def')],
         lambda n: [(f'{x(n)} * {x(n)} ; add ; neg', f'add.{x(n)}'), (f'({x(n)} ; neg) * ({x(n)} ; neg) ; add', 'neg_add')])
    both('mul_right', lambda c: f'id * {c} ; outer', lambda c: f'outer ; {c}', simp('x.0_def', 'drop.outer', 'outer_zero'),
         lambda n: [(f'id * (copy ; {x(n-1)} * id ; add) ; outer', f'{x(n)}_def'),
                    (f'copy * copy ; id * sw * id ; (id * {x(n-1)} ; outer) * outer ; add', 'outer_add'),
                    (f'copy * copy ; id * sw * id ; (outer ; {x(n-1)}) * outer ; add', f'mul_right.{x(n-1)}'),
                    (f'outer ; copy ; {x(n-1)} * id ; add', '-dup.outer')],
         lambda n: [(f'id * {x(n)} ; outer ; neg', 'outer_neg'), (f'outer ; {x(n)} ; neg', f'mul_right.{x(n)}')])
    both('mul_left', lambda c: f'{c} * id ; outer', lambda c: f'outer ; {c}', simp('x.0_def', 'drop.outer', 'zero_outer'),
         lambda n: [(f'(copy ; {x(n-1)} * id ; add) * id ; outer', f'{x(n)}_def'),
                    (f'copy * copy ; id * sw * id ; ({x(n-1)} * id ; outer) * outer ; add', 'add_outer'),
                    (f'copy * copy ; id * sw * id ; (outer ; {x(n-1)}) * outer ; add', f'mul_left.{x(n-1)}'),
                    (f'outer ; copy ; {x(n-1)} * id ; add', '-dup.outer')],
         lambda n: [(f'{x(n)} * id ; outer ; neg', 'neg_outer'), (f'outer ; {x(n)} ; neg', f'mul_left.{x(n)}')])
    for n in R: p.rewrite(f'swap.{x(n)}', f'{x(n)} * id ; outer', (f'outer ; {x(n)}', f'mul_left.{x(n)}'), (f'id * {x(n)} ; outer', f'-mul_right.{x(n)}'))
    for n in range(0, top + 1):
        p.rewrite(f'dup.{x(n)}', f'{x(n)} ; copy', *([(f'copy ; {x(n)} * {x(n)}', simp('x.0_def', 'dup.zero', 'copy_del_l'))] if n == 0 else [
            (f'copy ; {x(n-1)} * id ; add ; copy', f'{x(n)}_def'), (f'copy ; ({x(n-1)} ; copy) * copy ; id * sw * id ; add * add', 'dup.add'),
            (f'copy ; copy * copy ; id * sw * id ; ({x(n-1)} * id ; add) * ({x(n-1)} * id ; add)', f'dup.{x(n-1)}'),
            (f'copy ; (copy ; {x(n-1)} * id ; add) * (copy ; {x(n-1)} * id ; add)', 'copy_four'),
            (f'copy ; {x(n)} * (copy ; {x(n-1)} * id ; add)', f'-{x(n)}_def'), (f'copy ; {x(n)} * {x(n)}', f'-{x(n)}_def')]))
    for n in range(1, top // 2 + 1):
        p.rewrite(f'half.{x(2*n)}', f'{x(2*n)} ; halve', (f'copy ; {x(n)} * {x(n)} ; add ; halve', f'-{S(n, n)}'), (f'copy ; ({x(n)} ; halve) * ({x(n)} ; halve) ; add', 'halve_add'),
                  (f'{x(n)} ; copy ; halve * halve ; add', f'-dup.{x(n)}'), (x(n), 'halve_twice'))
        p.rewrite(f'half.{x(-2*n)}', f'{x(-2*n)} ; halve', (f'{x(2*n)} ; neg ; halve', f'{x(-2*n)}_def'), (f'{x(2*n)} ; halve ; neg', 'halve_neg'),
                  (f'{x(n)} ; neg', f'half.{x(2*n)}'), (x(-n), f'opp.{x(n)}'))
    for n in R:                                                     # a multiple of 0, 1 or -1 times
        p.rewrite(f'times.x.0.{x(n)}', f'x.0 ; {x(n)}', *([('x.0', simp('x.0_def', 'drop.zero'))] if n == 0 else
            [(f'x.0 ; copy ; {x(n-1)} * id ; add', f'{x(n)}_def'), (f'copy ; (x.0 ; {x(n-1)}) * x.0 ; add', 'dup.x.0'), ('copy ; x.0 * x.0 ; add', f'times.x.0.{x(n-1)}'), ('x.0', 'sum.x.0.x.0')] if n > 0 else
            None or [(f'x.0 ; {x(-n)} ; neg', f'{x(n)}_def')] + [('del ; zero ; ' + f'{x(-n)} ; neg', 'x.0_def')] + [('x.0', simp('x.0_def', f'zero.{x(-n)}', 'neg_zero'))])) if n >= 0 else None
        if n >= 0: p.rewrite(f'zero.{x(n)}', f'zero ; {x(n)}', ('zero', simp('x.0_def', 'drop.zero') if n == 0 else simp(f'{x(n)}_def', 'dup.zero', f'zero.{x(n-1)}', 'add_zero')))
    for n in range(1, top + 1):
        p.rewrite(f'zero.{x(-n)}', f'zero ; {x(-n)}', ('zero', simp(f'{x(-n)}_def', f'zero.{x(n)}', 'neg_zero')))
        p.rewrite(f'times.x.0.{x(-n)}', f'x.0 ; {x(-n)}', ('x.0', simp('x.0_def', f'zero.{x(-n)}')))
    for n in range(0, top + 1):                                     # neg goes past a multiple
        p.rewrite(f'neg.{x(n)}', f'neg ; {x(n)}', *([('x.0', simp('x.0_def', 'drop.neg'))] if n == 0 else [
            (f'neg ; copy ; {x(n-1)} * id ; add', f'{x(n)}_def'), (f'copy ; (neg ; {x(n-1)}) * neg ; add', 'dup.neg'), (f'copy ; {x(1-n)} * neg ; add', f'neg.{x(n-1)}'),
            (f'copy ; ({x(n-1)} ; neg) * neg ; add', f'-opp.{x(n-1)}'), (f'copy ; {x(n-1)} * id ; add ; neg', '-neg_add'), (f'{x(n)} ; neg', f'-{x(n)}_def'), (x(-n), f'opp.{x(n)}')]))
    for n in R:
        p.rewrite(f'times.x.1.{x(n)}', f'x.1 ; {x(n)}', (x(n), 'x_one'))
        p.rewrite(f'times.x.m1.{x(n)}', f'x.m1 ; {x(n)}', (f'neg ; {x(n)}', simp('x.m1_def', 'x_one')), *([(x(-n), f'neg.{x(n)}')] if n >= 0 else [
            (f'neg ; {x(-n)} ; neg', f'{x(n)}_def'), (f'{x(n)} ; neg', f'neg.{x(-n)}'), (x(-n), f'opp.{x(n)}')]))
    says = [p.rule(n) for n in p.sides]
    write('algebra/multiples', given, says, ['import algebra.multiples.given', 'import algebra.group.says', 'import algebra.halving.says', 'import bilinear.tensor.says', '', *p.lines])

# ---------------------------------------------------------------- algebra/vectors
def T(n): return f'copies.{n}'
def Z(n): return f'total.{n}'
def vectors(sizes, top, most):
    big = max(sizes)
    given = ['# copies.n: one value, n times. total.n: the sum of n values. dot.n: outer(x1, y1) + ... + outer(xn, yn), from the wires x1 ... xn y1 ... yn.', 'import algebra.multiples.given', '',
             'def copies.1 = id', 'def total.1 = id']
    for n in range(2, most + 1): given += [f'def {T(n)} = copy ; id * {T(n-1)}', f'def {Z(n)} = id * {Z(n-1)} ; add']
    given += [f'def dot.{n} = {seq(zip_(n), rep("outer", n), Z(n))}' for n in sizes]
    p = File(); D1 = 'copies.1_def', 'total.1_def'
    for n in range(1, most + 1):
        l, r = f'copy ; {T(n)} * {T(n)} ; {zip_(n)}' if n > 1 else 'copy ; copies.1 * copies.1', f'{T(n)} ; {rep("copy", n)}'
        if n == 1: p.rewrite('copies_twice.1', l, (r, simp('copies.1_def')))
        else:
            inner = f'copy ; {T(n-1)} * {T(n-1)}' + (f' ; {zip_(n-1)}' if n > 2 else '')
            p.rewrite(f'copies_twice.{n}', l, (f'copy ; (copy ; id * {T(n-1)}) * (copy ; id * {T(n-1)}) ; {zip_(n)}', simp(f'{T(n)}_def')),
                      (f'copy ; copy * copy ; id * id * {T(n-1)} * {T(n-1)}' + (f' ; id * id * ({zip_(n-1)})' if n > 2 else ''), 'copy_four'),
                      (f'copy ; copy * ({T(n-1)} ; {rep("copy", n-1)})', f'copies_twice.{n-1}'), (r, f'-{T(n)}_def'))
        if n > big: continue
        # sums
        l, r = f'{Z(n)} * {Z(n)} ; add', seq(zip_(n), rep('add', n), Z(n))
        if n == 1: p.rewrite('total_add.1', l, (r, simp('total.1_def')))
        else: p.rewrite(f'total_add.{n}', l, (f'(id * {Z(n-1)} ; add) * (id * {Z(n-1)} ; add) ; add', simp(f'{Z(n)}_def')),
                        (seq(sw([0, n, *range(1, n), *range(n + 1, 2 * n)]), f'add * ({Z(n-1)} * {Z(n-1)} ; add) ; add'), 'add_four'),
                        (seq(zip_(n), f'{rep("add", n)} ; id * {Z(n-1)} ; add'), f'total_add.{n-1}'), (r, f'-{Z(n)}_def'))
        # a sum times a value
        l, r = f'{Z(n)} * id ; outer', seq(f'{ids(n)} * {T(n)}', zip_(n), rep('outer', n), Z(n))
        if n == 1: p.rewrite('total_mul.1', l, (r, simp(*D1)))
        else: p.rewrite(f'total_mul.{n}', l, (f'(id * {Z(n-1)} ; add) * id ; outer', f'{Z(n)}_def'),
                        (seq(f'{ids(n)} * copy', sw([0, n, *range(1, n), n + 1]), f'outer * ({Z(n-1)} * id ; outer) ; add'), 'add_outer'),
                        (seq(f'{ids(n)} * (copy ; id * {T(n-1)})', zip_(n), rep('outer', n), f'id * {Z(n-1)} ; add'), f'total_mul.{n-1}'),
                        (seq(f'{ids(n)} * {T(n)}', zip_(n), rep('outer', n), f'id * {Z(n-1)} ; add'), f'-{T(n)}_def'), (r, f'-{Z(n)}_def'))
        for c in range(-top, top + 1):
            l, r = f'{Z(n)} ; {x(c)}', f'{rep(x(c), n)} ; {Z(n)}'
            if n == 1: p.rewrite(f'total.1.{x(c)}', l, (r, simp('total.1_def')))
            else: p.rewrite(f'total.{n}.{x(c)}', l, (f'id * {Z(n-1)} ; add ; {x(c)}', f'{Z(n)}_def'), (f'{x(c)} * ({Z(n-1)} ; {x(c)}) ; add', f'add.{x(c)}'),
                            (f'{x(c)} * ({rep(x(c), n-1)} ; {Z(n-1)}) ; add', f'total.{n-1}.{x(c)}'), (r, f'-{Z(n)}_def'))
    for n in sizes:
        cp = seq(f'{rep("copy", n)} * {ids(2*n)}', sw([2*i for i in range(n)] + [2*n + i for i in range(n)] + [2*i + 1 for i in range(n)] + [3*n + i for i in range(n)]))
        one = seq(zip_(n), rep('outer', n), Z(n))
        four = sw([w for i in range(n) for w in (2*i, 2*n + i, 2*i + 1, 3*n + i)])
        three = sw([w for i in range(n) for w in (i, n + i, 2*n + i)])
        p.rewrite(f'dot_add.{n}', f'{cp} ; dot.{n} * dot.{n} ; add', (f'{cp} ; ({one}) * ({one}) ; add', simp(f'dot.{n}_def')),
                  (f'{rep("copy", n)} * {ids(2*n)} ; {four} ; {rep("(outer * outer ; add)", n)} ; {Z(n)}', f'total_add.{n}'),
                  (f'{three} ; {rep("(id * add ; outer)", n)} ; {Z(n)}', simp('outer_add') if 0 else 'dist'),
                  (seq(f'{ids(n)} * ({seq(zip_(n), rep("add", n))})', f'dot.{n}'), f'-dot.{n}_def'))
        # one use of -outer_add for each place
        i = len(p.lines) - 1; t = p.lines[i].split('\n'); j = next(j for j, a in enumerate(t) if a.endswith(' by dist'))
        steps = []
        for d in range(1, n + 1):                                   # the first d places are done
            q, pre = [], []
            for a in range(n): pre += ['id'] if a < d else ['copy']
            pos, at = [], 0
            for a in range(n): pos.append(at); at += 1 if a < d else 2
            for a in range(n): q += [pos[a], at + a, at + n + a] if a < d else [pos[a], at + a, pos[a] + 1, at + n + a]
            steps.append(f'  = {par(pre)} * {ids(2*n)} ; {sw(q)} ; {par(["id * add ; outer" if a < d else "outer * outer ; add" for a in range(n)])} ; {Z(n)} by -outer_add')
        t[j:j+1] = steps; p.lines[i] = '\n'.join(t)
        for c in range(-top, top + 1):
            p.rewrite(f'dot.{n}.{x(c)}', f'dot.{n} ; {x(c)}', (seq(zip_(n), rep('outer', n), Z(n), x(c)), f'dot.{n}_def'), (seq(zip_(n), rep(f'(outer ; {x(c)})', n), Z(n)), f'total.{n}.{x(c)}'),
                      (seq(zip_(n), rep(f'(id * {x(c)} ; outer)', n), Z(n)), simp(f'mul_right.{x(c)}')), (f'{ids(n)} * {par([x(c)]*n)} ; dot.{n}', f'-dot.{n}_def'))
    write('algebra/vectors', given, [p.rule(n) for n in p.sides], ['import algebra.vectors.given', *(f'import {t}.says' for t in ('algebra.group', 'algebra.halving', 'bilinear.tensor', 'algebra.multiples')), '', *p.lines])

# ---------------------------------------------------------------- algebra/gaussian
def g(c): c = complex(c); return f'g.{x(int(c.real))[2:]}.{x(int(c.imag))[2:]}'
def value(name): a, b = (int(t.replace('m', '-')) for t in name.split('.')); return complex(a, b)
def gaussian(folder, m, n):
    """the laws for multiples by whole complex numbers that the proofs in the folder name"""
    text = ''.join(open(os.path.join(d, f)).read() for d, _, fs in os.walk(folder) for f in fs)
    find = lambda pat: sorted({tuple(map(value, t)) if isinstance(t, tuple) else value(t) for t in re.findall(pat, text)}, key=str)
    N = r'(m?\d+\.m?\d+)(?![\d])'
    sums, times = find(rf'\bsum\.g\.{N}\.g\.{N}'), find(rf'\btimes\.g\.{N}\.g\.{N}')
    p = File(); done = set(); I = 1j
    parts = lambda c: (x(int(c.real)), x(int(c.imag)))
    def body(c): a, b = parts(c); return f'copy ; {a} * ({b} ; turn) ; add'
    names = {0j, 1 + 0j, 8 + 0j} | set(find(rf'\bg\.{N}')) | {c for s in sums for c in s} | {c for s in times for c in s}
    for t in list(times): names |= {t[0] * t[1], -t[1], I * t[1], -I * t[1], t[0].real * t[1], I * t[0].imag * t[1]}
    names = {complex(c.real + 0, c.imag + 0) for c in names}; names |= {a + b for a, b in sums}
    given = ['# g.2.m3 is 2 - 3i times a value.', 'import algebra.vectors.given', 'import bilinear.turned.given', ''] + [f'def {g(c)} = {body(c)}' for c in sorted(names, key=str)]
    top = 12
    for a in range(-top, top + 1):
        A = x(a)
        if a == 0: way = [('del ; zero', simp('x.0_def', 'drop.turn')), ('x.0 ; turn', simp('x.0_def', 'turn_zero'))]
        elif a > 0: way = [(f'turn ; copy ; {x(a-1)} * id ; add', f'{A}_def'), (f'copy ; (turn ; {x(a-1)}) * turn ; add', 'dup.turn'), (f'copy ; ({x(a-1)} ; turn) * turn ; add', f'turn_past.{x(a-1)}'),
                           (f'copy ; {x(a-1)} * id ; add ; turn', '-turn_add'), (f'{A} ; turn', f'-{A}_def')]
        else: continue
        p.rewrite(f'turn_past.{A}', f'turn ; {A}', *way)
    for a in range(1, top + 1):
        p.rewrite(f'turn_past.{x(-a)}', f'turn ; {x(-a)}', (f'turn ; {x(a)} ; neg', f'{x(-a)}_def'), (f'{x(a)} ; turn ; neg', f'turn_past.{x(a)}'), (f'{x(a)} ; neg ; turn', '-turn_neg'), (f'{x(-a)} ; turn', f'-{x(-a)}_def'))
        p.rewrite(f'neg.{x(-a)}', f'neg ; {x(-a)}', (f'neg ; {x(a)} ; neg', f'{x(-a)}_def'), (f'{x(-a)} ; neg', f'neg.{x(a)}'), (x(a), f'opp.{x(-a)}'))
    p.rewrite('g_zero', 'g.0.0', ('del ; zero', simp('g.0.0_def', 'x.0_def', 'copy_del_l', 'turn_zero', 'add_zero')))
    p.rewrite('g_one', 'g.1.0', ('id', simp('g.1.0_def', 'x_one', 'x.0_def', 'copy_del_r', 'turn_zero', 'add_zero')))
    p.rewrite('g_eight', 'g.8.0', ('x.8', simp('g.8.0_def', 'x.0_def', 'copy_del_r', 'turn_zero', 'add_zero')))
    def once(name):
        if name in done: return False
        done.add(name); return True
    def total(s, c):                                                # s + c
        n = f'sum.{g(s)}.{g(c)}'
        if once(n):
            (a, b), (d, e), (u, v) = parts(s), parts(c), parts(s + c)
            p.rewrite(n, f'copy ; {g(s)} * {g(c)} ; add', (f'copy ; ({body(s)}) * ({body(c)}) ; add', simp(f'{g(s)}_def', f'{g(c)}_def')),
                      (f'copy ; copy * copy ; id * sw * id ; ({a} * {d} ; add) * (({b} ; turn) * ({e} ; turn) ; add) ; add', 'add_four'),
                      (f'copy ; (copy ; {a} * {d} ; add) * (copy ; ({b} ; turn) * ({e} ; turn) ; add) ; add', 'copy_four'),
                      (f'copy ; (copy ; {a} * {d} ; add) * (copy ; {b} * {e} ; add ; turn) ; add', '-turn_add'), (body(s + c), simp(f'sum.{a}.{d}', f'sum.{b}.{e}')), (g(s + c), f'-{g(s+c)}_def'))
        return n
    def plus(c):                                                    # over a sum
        n = f'add.{g(c)}'
        if once(n):
            a, b = parts(c)
            p.rewrite(n, f'add ; {g(c)}', (f'add ; {body(c)}', f'{g(c)}_def'), (f'copy * copy ; id * sw * id ; (add ; {a}) * (add ; {b} ; turn) ; add', 'dup.add'),
                      (f'copy * copy ; id * sw * id ; ({a} * {a} ; add) * (({b} ; turn) * ({b} ; turn) ; add) ; add', simp(f'add.{a}', f'add.{b}', 'turn_add')),
                      (f'({body(c)}) * ({body(c)}) ; add', 'add_four'), (f'{g(c)} * {g(c)} ; add', simp(f'{g(c)}_def')))
        return n
    def easy(which, c):
        """0, -1, i and -i times c"""
        n = f'{which}.{g(c)}'; a, b = parts(c); ma, mb = parts(-c)
        if once(n):
            if which == 'neg': p.rewrite(n, f'neg ; {g(c)}', (f'neg ; {body(c)}', f'{g(c)}_def'), (f'copy ; (neg ; {a}) * (neg ; {b} ; turn) ; add', 'dup.neg'), (body(-c), simp(f'neg.{a}', f'neg.{b}')), (g(-c), f'-{g(-c)}_def'))
            if which == 'turn':
                w = I * c
                p.rewrite(n, f'turn ; {g(c)}', (f'turn ; {body(c)}', f'{g(c)}_def'), (f'copy ; (turn ; {a}) * (turn ; {b} ; turn) ; add', 'dup.turn'), (f'copy ; ({a} ; turn) * ({b} ; turn ; turn) ; add', simp(f'turn_past.{a}', *([f'turn_past.{b}'] if a != b else []))),
                          (f'copy ; ({a} ; turn) * ({b} ; neg) ; add', 'turn_turn'), (f'copy ; ({a} ; turn) * {mb} ; add', f'opp.{b}'), (f'copy ; sw ; {mb} * ({a} ; turn) ; add', 'add_turn'), (body(w), 'copy_comm'), (g(w), f'-{g(w)}_def'))
            if which == 'zero': p.rewrite(n, f'zero ; {g(c)}', ('zero', simp(f'{g(c)}_def', 'dup.zero', f'zero.{a}', f'zero.{b}', 'turn_zero', 'add_zero')))
        return n
    for s, c in times:
        a, b = int(s.real), int(s.imag); A, B = parts(s); u, w = a * c, I * b * c; u, w = complex(u.real + 0, u.imag + 0), complex(w.real + 0, w.imag + 0)
        assert abs(a) < 2 and abs(b) < 2
        one = ['x_one', 'x.m1_def', 'x.0_def', 'g_zero', easy('zero', c), 'turn_zero']
        if a < 0: one.append(easy('neg', c))
        if b: one.append(easy('turn', c))
        if b < 0:                                                    # x.m1 ; turn is neg ; turn
            one.append(easy('neg', I * c))
        p.rewrite(f'times.{g(s)}.{g(c)}', f'{g(s)} ; {g(c)}', (f'{body(s)} ; {g(c)}', f'{g(s)}_def'), (f'copy ; ({A} ; {g(c)}) * ({B} ; turn ; {g(c)}) ; add', plus(c)),
                  (f'copy ; {g(u)} * {g(w)} ; add', simp(*one)), (g(s * c), total(u, w)))
    for s, c in sums: total(s, c)
    for c in find(rf'\bat\.g\.{N}'):
        a, b = parts(c); small = ['x.m1_def', 'x_one', 'x.0_def', 'copy_del_l', 'copy_del_r', 'turn_zero', 'zero_add', 'add_zero']
        assert abs(c.real) < 2 and abs(c.imag) < 2
        p.rewrite(f'at.{g(c)}', f'id * {g(c)} ; at', (f'at ; {g(c)}', simp(f'{g(c)}_def', *small, 'at_add', 'at_turn', 'at_neg', 'at_zero', 'dup.at', 'drop.at')))
    for c in find(rf'\buse\.g\.{N}'):
        a, b = parts(c)
        p.rewrite(f'use.{g(c)}', f'{g(c)} * id * id ; use', (f'use ; {g(c)}', simp(f'{g(c)}_def', *small, 'use_add', 'use_turn', 'use_neg', 'none', 'dup.use', 'drop.use')))
    for c in find(rf'\b(?:swap|mul_right|mul_left)\.g\.{N}'):
        a, b = parts(c); t = 'copy * copy ; id * sw * id'
        for w, l, r in (('right', lambda c: f'id * ({c})', 'outer_add'), ('left', lambda c: f'({c}) * id', 'add_outer')):
            dup = 'outer_turn' if w == 'right' else 'turn_outer'; law = {f'mul_{w}.{a}', f'mul_{w}.{b}'}
            p.rewrite(f'mul_{w}.{g(c)}', f'{l(g(c))} ; outer', (f'{l(body(c))} ; outer', f'{g(c)}_def'), (f'{t} ; ({l(a)} ; outer) * ({l(b + " ; turn")} ; outer) ; add', r),
                      (f'{t} ; (outer ; {a}) * (outer ; {b} ; turn) ; add', simp(dup, *sorted(law))), (f'outer ; {body(c)}', '-dup.outer'), (f'outer ; {g(c)}', f'-{g(c)}_def'))
        p.rewrite(f'swap.{g(c)}', f'{g(c)} * id ; outer', (f'outer ; {g(c)}', f'mul_left.{g(c)}'), (f'id * {g(c)} ; outer', f'-mul_right.{g(c)}'))
    for c in find(rf'\bdot\.{m}\.g\.{N}'):
        if g(c) != 'g.8.0' and f'mul_right.{g(c)}' not in p.done:
            a, b = parts(c); t = 'copy * copy ; id * sw * id'
            p.rewrite(f'mul_right.{g(c)}', f'id * {g(c)} ; outer', (f'id * ({body(c)}) ; outer', f'{g(c)}_def'), (f'{t} ; (id * {a} ; outer) * (id * ({b} ; turn) ; outer) ; add', 'outer_add'),
                      (f'{t} ; (outer ; {a}) * (outer ; {b} ; turn) ; add', simp('outer_turn', *sorted({f'mul_right.{a}', f'mul_right.{b}'}))), (f'outer ; {body(c)}', '-dup.outer'), (f'outer ; {g(c)}', f'-{g(c)}_def'))
    for q in (m, n):
        for c in sorted(set(find(rf'\btotal\.{q}\.g\.{N}')) | (set(find(rf'\bdot\.{m}\.g\.{N}')) if q == m else set()), key=str):
            p.rewrite(f'total.{q}.{g(c)}', f'{Z(q)} ; {g(c)}', (f'{rep(g(c), q)} ; {Z(q)}', simp(*(f'total.{i}_def' for i in range(q, 0, -1)), plus(c))))
    for c in find(rf'\bdot\.{m}\.g\.{N}'):
        p.rewrite(f'dot.{m}.{g(c)}', f'dot.{m} ; {g(c)}', (seq(zip_(m), rep('outer', m), Z(m), g(c)), f'dot.{m}_def'), (seq(zip_(m), rep(f'(outer ; {g(c)})', m), Z(m)), f'total.{m}.{g(c)}'),
                  (seq(zip_(m), rep(f'(id * {g(c)} ; outer)', m), Z(m)), simp(f'mul_right.{g(c)}')), (f'{ids(m)} * {par([g(c)] * m)} ; dot.{m}', f'-dot.{m}_def'))
    for c in find(rf'\b(?:dup|drop)\.g\.{N}'):
        a, b = parts(c)
        p.rewrite(f'drop.{g(c)}', f'{g(c)} ; del', ('del', simp(f'{g(c)}_def', 'x.m1_def', 'x_one', 'x.0_def', 'drop.add', 'drop.turn', 'drop.neg', 'drop.zero', 'copy_del_l')))
        d = lambda v: f'(copy ; {v} * {v})'
        p.rewrite(f'dup.{g(c)}', f'{g(c)} ; copy', (f'{body(c)} ; copy', f'{g(c)}_def'),
                  (f'copy ; ({a} ; copy) * ({b} ; turn ; copy) ; id * sw * id ; add * add', 'dup.add'),
                  (f'copy ; copy * copy ; id * sw * id ; ({a} * ({b} ; turn) ; add) * ({a} * ({b} ; turn) ; add)', simp('x.m1_def', 'x_one', 'x.0_def', 'dup.zero', 'dup.turn', 'dup.neg', 'copy_del_l')),
                  (f'copy ; ({body(c)}) * ({body(c)})', 'copy_four'), (f'copy ; {g(c)} * {g(c)}', simp(f'{g(c)}_def')))
    write('algebra/gaussian', given, [p.rule(q) for q in p.sides if q.split('.')[0] in ('sum', 'times', 'swap', 'mul_right', 'mul_left', 'at', 'use', 'dot', 'total', 'dup', 'drop', 'g_zero', 'g_one', 'g_eight')],
          ['import algebra.gaussian.given', *(f'import {t}.says' for t in (*BASE, 'algebra.turning', 'bilinear.turned')), '', *p.lines])

# ---------------------------------------------------------------- bilinear/lists
def lists(most):
    """the general theorem of bilinear/products for lists of 1, 2, ... products"""
    given = ['# The general theorem for a list of n products, written out: from the wires A, B, X1 ... Xn, Y1 ... Yn,',
             '#   mul(at(A, X1), at(B, Y1)) + ... + mul(at(A, Xn), at(B, Yn)) = use(outer(X1, Y1) + ... + outer(Xn, Yn), A, B).', '# Each is the one before and `more`, once.',
             'import bilinear.products.given', 'import algebra.vectors.given']
    p = File()
    for n in range(1, most + 1):
        fourth = lambda n, o=0: sw([w for r in range(n) for w in (r, 2*n + r, n + r, 3*n + r)])
        l = seq(f'{T(n)} * {T(n)} * {ids(2*n)}', fourth(n), par(['at * at ; mul'] * n), Z(n))
        r = seq(sw([w for q in range(n) for w in (2 + q, 2 + n + q)] + [0, 1]), f'({seq(rep("outer", n), Z(n))}) * id * id', 'use')
        if n == 1: p.rewrite('any.1', l, (r, simp('copies.1_def', 'total.1_def', 'use_outer'))); continue
        a = n - 1
        first = f'copy * copy * {ids(2*n)}'                         # A A' B B' X1..Xn Y1..Yn -> A X1 B Y1, then A' B' X2.. Y2..
        order = [0, 4, 2, 4 + n, 1, 3, *range(5, 4 + n), *range(5 + n, 4 + 2*n)]
        before = seq(f'{T(a)} * {T(a)} * {ids(2*a)}', fourth(a), par(['at * at ; mul'] * a), Z(a))
        after = seq(sw([w for q in range(a) for w in (2 + q, 2 + a + q)] + [0, 1]), f'({seq(rep("outer", a), Z(a))}) * id * id', 'use')
        p.rewrite(f'any.{n}', l, (seq(first, sw(order), f'(at * at ; mul) * ({before})', 'add'), simp('+nobound', f'{T(n)}_def', f'{Z(n)}_def')), (seq(first, sw(order), f'(at * at ; mul) * ({after})', 'add'), f'any.{a}'),
                  (seq(sw([w for q in range(n) for w in (2 + q, 2 + n + q)] + [0, 1]), f'(outer * ({seq(rep("outer", a), Z(a))}) ; add) * id * id', 'use'), 'more'), (r, f'-{Z(n)}_def'))
    write('bilinear/lists', given, [p.rule(q) for q in p.sides], ['import bilinear.lists.given', *(f'import {t}.says' for t in BASE), '', *p.lines])

# ---------------------------------------------------------------- matrices/NAME
def num(q): return g(q)[2:] if isinstance(q, complex) else ('m' if q < 0 else '') + (f'{abs(q.numerator)}' if q.denominator == 1 else f'{abs(q.numerator)}_{q.denominator}')
def matrices(theory, about, n, L, R, P, gauss=False):
    """gauss: the numbers are whole complex ones, and those of P are over 8"""
    m, prod = n * n, len(L)
    X, cv = (g, lambda z: complex(int(complex(z).real), int(complex(z).imag))) if gauss else (x, int)
    leaf = (lambda c: '' if c == 1 else f' ; {g(c)}') if gauss else (lambda c: ' ; neg' if c < 0 else '')
    used = sorted({X(c) for M in (L, R) for v in M for c in v if c and c != 1}) if gauss else ['neg']
    units = sorted({cv(c / 1) for M in (L, R) for v in M for c in v}, key=lambda c: (abs(c), str(c))) if gauss else (0, 1, -1)
    nothing, unit = (['g_zero'], ['g_one']) if gauss else (['x.0_def'], ['x_one', 'x.m1_def', 'x.1_def'])
    cell = [f'{i+1}{j+1}' for i in range(n) for j in range(n)]
    size = [F(1)] * prod if gauss else [max(map(abs, l)) for l in L]          # 1 or 1/2
    assert gauss or all(abs(y) in (0, s) for l, s in zip(L, size) for y in l) and all(y in (0, 1, -1) for r in R for y in r)
    log = lambda q: q.denominator.bit_length() - 1
    E = 3 if gauss else max(log(P[k][r] * size[r]) for k in range(m) for r in range(prod))
    sx = ['halve'] * E
    supp = [[r for r in range(prod) if P[k][r]] for k in range(m)]
    coefs = sorted({P[k][r] for k in range(m) for r in supp[k]}, key=num if gauss else None)
    zipped = lambda: 'copy * copy ; id * sw * id'
    def comb(letter, v, h=0):
        js = [j for j in range(m) if v[j]]
        return seq(T(len(js)), par([f'{letter}.{cell[j]}' + leaf(v[j]) for j in js]), Z(len(js)), *['halve'] * h)
    given = [*('# ' + a for a in about.split('\n')), 'import bilinear.products.given', *(['import algebra.gaussian.given'] if gauss else ['import algebra.vectors.given']), '',
             '# e.12 is the place row 1, column 2 of the first matrix, f.12 of the second. A matrix A is a linear map from places to values: a.12 = at(A, e.12).']
    for l, e in ('a', 'e'), ('b', 'f'):
        for c in cell: given += [f'gen {e}.{c} : 0 -> 1', f'rule dup.{e}.{c} : {e}.{c} ; copy = {e}.{c} * {e}.{c}', f'rule drop.{e}.{c} : {e}.{c} ; del = id0', f'def {l}.{c} = id * {e}.{c} ; at']
    given += ['', '# the plain product: row i of the first matrix times column j of the second']
    for i in range(n):
        for j in range(n): given.append(f'def plain.{i+1}{j+1} = ({T(n)} ; {par([f"a.{i+1}{q+1}" for q in range(n)])}) * ({T(n)} ; {par([f"b.{q+1}{j+1}" for q in range(n)])}) ; {zip_(n)} ; {rep("mul", n)} ; {Z(n)}')
    given.append(f'def plain_from.{m} = plain.{cell[-1]}')
    given += [f'def plain_from.{k} = {zipped()} ; plain.{cell[k-1]} * plain_from.{k+1}' for k in range(m - 1, 0, -1)] + ['def plain = plain_from.1']
    given += ['', f'# the {prod} products: l.r is a sum of entries of the first matrix, r.r of the second']
    given += [f'def l.{r+1} = {comb("a", L[r], log(size[r]))}' for r in range(prod)] + [f'def r.{r+1} = {comb("b", R[r])}' for r in range(prod)]
    given.append(f'def products = {T(prod)} * {T(prod)} ; {zip_(prod)} ; {par([f"l.{r+1} * r.{r+1} ; mul" for r in range(prod)])}')
    given += ['', '# each entry of the result, from the products']
    given += [f'def c.{num(q)} = {seq(X(q), *sx) if gauss else seq("neg" if q < 0 else "", *["halve"] * log(q)) or "id"}' for q in coefs]
    given += [f'def out.{cell[k]} = {par([f"c.{num(P[k][r])}" if P[k][r] else "del" for r in range(prod)])} ; {Z(len(supp[k]))}' for k in range(m)]
    given.append(f'def out_from.{m} = out.{cell[-1]}')
    given += [f'def out_from.{k} = {rep("copy", prod)} ; {zip_(2, prod)} ; out.{cell[k-1]} * out_from.{k+1}' for k in range(m - 1, 0, -1)] + ['def fast = products ; out_from.1']

    def closed(e, v, h=0):
        js = [j for j in range(m) if v[j]]
        return seq(par([f'{e}.{cell[j]}' + leaf(v[j]) for j in js]), Z(len(js)), *['halve'] * h)
    given += ['', '# the same without the matrices: product r is outer(p.r, q.r) in the tensor product']
    given += [f'def p.{r+1} = {closed("e", L[r], log(size[r]))}' for r in range(prod)] + [f'def q.{r+1} = {closed("f", R[r])}' for r in range(prod)]
    given += ['# sum.12: what the algorithm adds up for entry 12. whole.12: what it should be']
    piece = lambda k, r: f'(p.{r+1} ; c.{num(P[k][r])}) * q.{r+1} ; outer'
    given += [f'def sum.{cell[k]} = {par([piece(k, r) for r in supp[k]])} ; {Z(len(supp[k]))}' for k in range(m)]
    given += [f'def whole.{i+1}{j+1} = {par([f"e.{i+1}{q+1} * f.{q+1}{j+1} ; outer" for q in range(n)])} ; {Z(n)}' for i in range(n) for j in range(n)]

    Zm = Z(m)
    Ts = lambda k: [f'copies.{i}_def' for i in range(k, 0, -1)]
    Zs = lambda k: [f'total.{i}_def' for i in range(k, 0, -1)]
    totals = [0, 0, 0]
    def lemmas(k):
        """the proof of entry k, or without k what is needed for all of them together"""
        p = File()
        for l, e in ('a', 'e'), ('b', 'f'):
            for c in cell:
                p.rewrite(f'drop.{l}.{c}', f'{l}.{c} ; del', ('del', simp(f'{l}.{c}_def', 'drop.at', f'drop.{e}.{c}')))
                if k is None: p.rewrite(f'dup.{l}.{c}', f'{l}.{c} ; copy', (f'copy ; {l}.{c} * {l}.{c}', simp(f'{l}.{c}_def', 'dup.at', f'dup.{e}.{c}')))
        for r in range(prod):
            for l, M, letter in (('l', L[r], 'a'), ('r', R[r], 'b')):
                js = [j for j in range(m) if M[j]]
                p.rewrite(f'drop.{l}.{r+1}', f'{l}.{r+1} ; del', ('del', simp(f'{l}.{r+1}_def', 'drop.halve', *Zs(len(js)), 'drop.add', *(f'drop.{u}' for u in used), *(f'drop.{letter}.{cell[j]}' for j in js), *Ts(len(js)), 'copy_del_l')))
        if k is None: return p
        S = supp[k]; s = len(S); K = cell[k]
        # ------------------------------------------------ filling in the numbers: sum.K = whole.K, where no matrix occurs
        for e in 'ef':
            p.add(f'def {e}.all = {par([f"{e}.{c}" for c in cell])}')
            p.rewrite(f'copy_{e}', f'{e}.all * {e}.all ; {zip_(m)}', (f'{e}.all ; {rep("copy", m)}', simp(f'{e}.all_def', *(f'dup.{e}.{c}' for c in cell))))
        rows, forms = {}, {}
        def row(v):
            """the places of B, times the numbers v, added"""
            v = tuple(cv(q) for q in v)
            if v not in rows:
                rows[v] = f'row.{len(rows)}'
                p.add(f'def {rows[v]} = f.all ; {par(map(X, v))} ; {Zm}')
            return rows[v]
        def form(M):
            M = tuple(map(tuple, M))
            if M not in forms:
                rs = [row(v) for v in M]; forms[M] = f'form.{len(forms)}'
                p.add(f'def {forms[M]} = e.all * {par(rs)} ; dot.{m}')
            return forms[M]
        signs = {r: [cv(y if gauss else y / size[r]) for y in L[r]] for r in S}
        clean = lambda e: [*(f'drop.{e}.{c}' for c in cell), 'zero_add', 'add_zero']
        for r in S:
            h = ' ; halve' * log(size[r]); R1 = row(R[r])
            p.rewrite(f'p_row.{r+1}', f'p.{r+1}', (closed('e', signs[r]) + h, f'p.{r+1}_def'), (f'e.all ; {par(map(X, signs[r]))} ; {Zm}{h}', simp('e.all_def', *unit, *nothing, *clean('e'), *Zs(m))))
            p.rewrite(f'q_row.{r+1}', f'q.{r+1}', (closed('f', R[r]), f'q.{r+1}_def'), (R1, simp(f'{R1}_def', 'f.all_def', *unit, *nothing, *clean('f'), *Zs(m))))
            js = [j for j in range(m) if R[r][j]]
            p.rewrite(f'drop.q.{r+1}', f'q.{r+1} ; del', ('id0', simp(f'q.{r+1}_def', *Zs(len(js)), 'drop.add', *(f'drop.{u}' for u in used), *(f'drop.f.{cell[j]}' for j in js))))
            p.rewrite(f'one_dup.q.{r+1}', f'q.{r+1} ; copy', (f'q.{r+1} * q.{r+1}', simp(f'q.{r+1}_def', *Zs(len(js)), 'dup.add', *(f'dup.{u}' for u in used), *(f'dup.f.{cell[j]}' for j in js))))
            p.rewrite(f'share.{r+1}', f'q.{r+1} ; {T(m)}', (rep(f'q.{r+1}', m), simp(*Ts(m), f'one_dup.q.{r+1}')))
        coef = {}
        def number(r, q):
            """2^E times what stands before product r"""
            c = q * (1 if gauss else size[r] * 2 ** E); assert gauss or c.denominator == 1; c = cv(c); h = log(size[r])
            if (h, q) not in coef:
                coef[h, q] = f'number.{h}.{num(q)}'
                p.rewrite(coef[h, q], seq(*['halve'] * h, f'c.{num(q)}'), (seq(X(c), *sx), simp(f'c.{num(q)}_def') if gauss else simp(f'c.{num(q)}_def', *(f'half.{X(s * 2 ** f)}' for f in range(3, 0, -1) for s in (1, -1)), 'x.m1_def', 'x_one', 'halve_neg')))
            return c, coef[h, q]
        scaled, added = {}, {}
        def term(r):
            q = P[k][r]; c, why = number(r, q); v = [c * s for s in signs[r]]; h = ['halve'] * log(size[r]); box = f'c.{num(q)}'; qs = rep(f'q.{r+1}', m)
            right = f'e.all * {par([f"q.{r+1} ; {X(c)}" for c in v])} ; dot.{m}'; name = f'term.{r+1}'; mine = par(map(X, signs[r])); left = f'e.all ; {mine} ; {Zm}'
            mixed = lambda f: f'e.all * {par([f(s) for s in signs[r]])}'
            steps = [(f'p.{r+1} * q.{r+1} ; outer ; {box}', simp(f'{box}_def', 'halve_outer', *([f'mul_left.{X(q)}'] if gauss else ['neg_outer']))),
                     (seq(f'({seq(left, *h)}) * q.{r+1} ; outer', box), f'p_row.{r+1}')]
            if h: steps.append((seq(f'({left}) * q.{r+1} ; outer', *h, box), 'halve_outer'))
            steps += [(seq(f'(e.all ; {mine}) * (q.{r+1} ; {T(m)})', zip_(m), rep('outer', m), Zm, *h, box), f'total_mul.{m}'),
                      (seq(f'e.all * (q.{r+1} ; {T(m)})', zip_(m), par([f'id * {X(s)} ; outer' for s in signs[r]]), Zm, *h, box), simp(*(f'swap.{X(s)}' for s in units))),
                      (seq(f'e.all * (q.{r+1} ; {T(m)} ; {mine})', f'dot.{m}', *h, box), f'-dot.{m}_def'),
                      (seq(mixed(lambda s: f'q.{r+1} ; {X(s)}'), f'dot.{m}', *h, box), f'share.{r+1}'),
                      (seq(mixed(lambda s: f'q.{r+1} ; {X(s)}'), f'dot.{m}', X(c), *sx), why),
                      (seq(mixed(lambda s: f'q.{r+1} ; {X(s)} ; {X(c)}'), f'dot.{m}', *sx), f'dot.{m}.{X(c)}'),
                      (seq(right, *sx), simp(*(f'times.{X(s)}.{X(c)}' for s in units)))]
            p.rewrite(name, piece(k, r), *steps)
            return name, v, right
        def scale(r, c):
            if (r, c) not in scaled:
                v = [cv(c * y) for y in R[r]]; one, many = row(R[r]), row(v); scaled[r, c] = f'scaled.{r+1}.{X(c)}'
                p.rewrite(scaled[r, c], f'q.{r+1} ; {X(c)}', (f'{one} ; {X(c)}', f'q_row.{r+1}'), (f'f.all ; {par(map(X, map(cv, R[r])))} ; {Zm} ; {X(c)}', f'{one}_def'),
                          (f'f.all ; {par([f"{X(cv(y))} ; {X(c)}" for y in R[r]])} ; {Zm}', f'total.{m}.{X(c)}'),
                          (f'f.all ; {par(map(X, v))} ; {Zm}', simp(*(f'times.{X(s)}.{X(c)}' for s in units))), (many, f'-{many}_def'))
            return scaled[r, c]
        def plus(r, c, u):
            """c times q.r and row u"""
            v = [cv(c * y) for y in R[r]]; new = tuple(a + b for a, b in zip(u, v)); key = r, c, tuple(u)
            if key not in added:
                why = scale(r, c); V, U, W = row(v), row(u), row(new); added[key] = f'plus.{r+1}.{X(c)}.{U}'
                p.rewrite(added[key], f'(q.{r+1} ; {X(c)}) * {U} ; add', (f'{V} * {U} ; add', why),
                          (f'(f.all ; {par(map(X, v))} ; {Zm}) * (f.all ; {par(map(X, u))} ; {Zm}) ; add', simp(f'{V}_def', f'{U}_def')),
                          (f'f.all * f.all ; {zip_(m)} ; {par([f"{X(a)} * {X(b)} ; add" for a, b in zip(v, u)])} ; {Zm}', f'total_add.{m}'),
                          (f'f.all ; {par([f"copy ; {X(a)} * {X(b)} ; add" for a, b in zip(v, u)])} ; {Zm}', 'copy_f'),
                          (f'f.all ; {par(map(X, new))} ; {Zm}', simp(*(f'sum.{X(a)}.{X(b)}' for a, b in zip(v, u)))), (W, f'-{W}_def'))
            return added[key], new
        def nest(t, inner):                                             # the terms before t, then inner
            for r in reversed(S[:t]): inner = f'({piece(k, r)}) * ({inner}) ; add'
            return inner
        r = S[-1]; name, v, right = term(r)
        steps = [(nest(s - 1, piece(k, r)), simp(f'sum.{K}_def', *Zs(s))), (nest(s - 1, seq(right, *sx)), name)]
        M = [tuple(cv(c * y) for y in R[r]) for c in v]; whys = {scale(r, c) for c in v}; f = form(M)
        steps += [(nest(s - 1, seq(f'e.all * {par([row(u) for u in M])} ; dot.{m}', *sx)), simp('+nobound', *sorted(whys))), (nest(s - 1, seq(f, *sx)), f'-{f}_def')]
        for t in range(s - 2, -1, -1):
            r = S[t]; name, v, right = term(r); old = f; before = M; whys = set(); M = []
            for c, u in zip(v, before):
                if c: w, u = plus(r, c, u); whys.add(w)
                M.append(u)
            f = form(M); acc = f'add_form.{t+1}'; rs = par([row(u) for u in before]); qs = par([f'q.{r+1} ; {X(c)}' for c in v])
            st = [(f'({seq(right, *sx)}) * ({seq(old, *sx)}) ; add', name)]
            for e in range(1, E + 1): st.append((seq(f'({seq(right, *sx[e:])}) * ({seq(old, *sx[e:])}) ; add', *sx[:e]), '-halve_add'))
            st += [(seq(f'({right}) * (e.all * {rs} ; dot.{m}) ; add', *sx), f'{old}_def'),
                   (seq(f'(e.all ; {rep("copy", m)}) * {qs} * {rs}', sw([2*i for i in range(m)] + [2*m + i for i in range(m)] + [2*i + 1 for i in range(m)] + [3*m + i for i in range(m)]), f'dot.{m} * dot.{m} ; add', *sx), 'copy_e'),
                   (seq(f'e.all * ({qs} * {rs} ; {zip_(m)} ; {rep("add", m)}) ; dot.{m}', *sx), f'dot_add.{m}'),
                   (seq(f'e.all * {par([row(u) for u in M])} ; dot.{m}', *sx), simp('+nobound', *sorted(whys), *nothing, f'drop.q.{r+1}', 'zero_add')),
                   (seq(f, *sx), f'-{f}_def')]
            p.rewrite(acc, f'({piece(k, r)}) * ({seq(old, *sx)}) ; add', *st)
            steps.append((nest(t, seq(f, *sx)), acc))
        i, j = divmod(k, n)
        want = [tuple((2 ** E if a // n == i and b == (a % n) * n + j else 0) for b in range(m)) for a in range(m)]
        assert M == want, f'the products do not give entry {K}'
        top = X(2 ** E); four = f'{par([f"e.{i+1}{q+1} * f.{q+1}{j+1}" for q in range(n)])}'
        what = lambda u: next((f'f.{cell[q]} ; {top}' for q in range(m) if u[q]), 'zero')
        for u in dict.fromkeys(M):                                      # a row with nothing in it, or with one entry
            p.rewrite(f'only.{row(u)}', row(u), (what(u), simp(f'{row(u)}_def', 'f.all_def', *nothing, *Zs(m), *clean('f'))))
        steps += [(seq(f'e.all * {par([row(u) for u in M])} ; dot.{m}', *sx), f'{f}_def'),
                  (seq(f'e.all * {par([what(u) for u in M])} ; dot.{m}', *sx), simp('+nobound', *(f'only.{row(u)}' for u in dict.fromkeys(M)))),
                  (seq(four, rep(f'(outer ; {top})', n), Z(n), *sx), simp(f'dot.{m}_def', 'e.all_def', 'outer_zero', *Zs(m), *clean('e'), f'mul_right.{top}')),
                  (seq(four, rep('outer', n), Z(n), top, *sx), f'-total.{n}.{top}'),
                  (f'whole.{K}', simp(f'whole.{K}_def', *(['g_eight'] if gauss else []), *(f'half.{x(2 ** e)}' for e in range(E, 0, -1)), 'x_one'))]
        p.rewrite(f'tensor.{K}', f'sum.{K}', *steps)
        # ------------------------------------------------ the general theorem gives the matrix product
        kept = ['at_halve', *(f'at.{u}' for u in used)] if gauss else ['at_halve', 'at_neg']
        for r in S:
            for l, M, e, letter, o in (('l', L[r], 'e', 'a', 'p'), ('r', R[r], 'f', 'b', 'q')):
                js = [j for j in range(m) if M[j]]
                p.rewrite(f'at.{l}.{r+1}', f'{l}.{r+1}', (f'id * {o}.{r+1} ; at', simp(f'{l}.{r+1}_def', f'{o}.{r+1}_def', *(f'{letter}.{cell[j]}_def' for j in js), *Ts(len(js)), *Zs(len(js)), 'at_add', *kept)))
        for q in sorted({P[k][r] for r in S}, key=num):                 # the number after a product can go into the first factor
            c = f'c.{num(q)}'; turn = 'sw[1, 3, 0, 2]'
            p.rewrite(f'inside.{num(q)}', f'at * at ; mul ; {c}', (f'{turn} ; outer * id * id ; use ; {c}', '-use_outer'), (f'{turn} ; (outer ; {c}) * id * id ; use', simp(f'{c}_def', 'use_halve', *([f'use.{X(q)}'] if gauss else ['use_neg']))),
                      (f'{turn} ; ({c} * id ; outer) * id * id ; use', simp(f'{c}_def', 'halve_outer', *([f'mul_left.{X(q)}'] if gauss else ['neg_outer']))), (f'(id * {c} ; at) * at ; mul', 'use_outer'))
        box = lambda r: f'l.{r+1} * r.{r+1} ; mul ; c.{num(P[k][r])}'
        full = f'{T(prod)} * {T(prod)} ; {zip_(prod)}'; short = f'{T(s)} * {T(s)} ; {zip_(s)}'; ends = lambda f: f'{short} ; {par([f(r) for r in S])} ; {Z(s)}'
        ps, qs = par([f'p.{r+1} ; c.{num(P[k][r])}' for r in S]), rep('', 0) if 0 else par([f'q.{r+1}' for r in S])
        p.rewrite(f'entry.{K}', f'products ; out.{K}',
                  (f'{full} ; {par([box(r) if r in S else f"l.{r+1} * r.{r+1} ; mul ; del" for r in range(prod)])} ; {Z(s)}', simp('+nobound', 'products_def', f'out.{K}_def')),
                  (f'{full} ; {par([box(r) if r in S else "del * del" for r in range(prod)])} ; {Z(s)}', simp('+nobound', 'drop.mul', *(f'drop.{l}.{r+1}' for r in range(prod) if r not in S for l in 'lr'))),
                  (ends(box), simp('+nobound', *Ts(prod), 'copy_del_l', 'copy_del_r')),
                  (ends(lambda r: f'(id * p.{r+1} ; at) * (id * q.{r+1} ; at) ; mul ; c.{num(P[k][r])}'), simp('+nobound', *(f'at.{l}.{r+1}' for r in S for l in 'lr'))),
                  (ends(lambda r: f'(id * (p.{r+1} ; c.{num(P[k][r])}) ; at) * (id * q.{r+1} ; at) ; mul'), simp('+nobound', *(f'inside.{num(q)}' for q in sorted({P[k][r] for r in S}, key=num)))),
                  (f'sum.{K} * id * id ; use', simp('+nobound', f'any.{s}', f'sum.{K}_def')), (f'whole.{K} * id * id ; use', f'tensor.{K}'),
                  (f'plain.{K}', simp(f'whole.{K}_def', f'plain.{K}_def', *Zs(n), *Ts(n), 'use_add', 'use_outer', *(f'a.{i+1}{q+1}_def' for q in range(n)), *(f'b.{q+1}{j+1}_def' for q in range(n)))))
        for i, t in enumerate((rows, forms, added)): totals[i] += len(t)
        return p
    mod = theory.replace('/', '.'); alg = [f'import {t}.says' for t in (*BASE, 'bilinear.lists', *(['algebra.gaussian'] if gauss else []))]
    for k in range(m):
        e = lemmas(k)
        write(f'{theory}/entry{cell[k]}', [f'# Entry {cell[k]} of the product.', f'import {mod}.given'],
              ['', '# the numbers of the algorithm, filled in', e.rule(f'tensor.{cell[k]}'), '', '# so it computes this entry, by the general theorem', e.rule(f'entry.{cell[k]}')], [f'import {mod}.entry{cell[k]}.given', *alg, '', *e.lines])
    p = lemmas(None)
    # all entries, with every product used in all of them made once
    LR = par([f'l.{r+1} * r.{r+1} ; mul' for r in range(prod)])
    for r in range(prod):
        for l, M, letter, h in (('l', L[r], 'a', ['halve'] * log(size[r])), ('r', R[r], 'b', [])):
            js = [j for j in range(m) if M[j]]; k = len(js); bx = par([f'{letter}.{cell[j]}' + leaf(M[j]) for j in js])
            p.rewrite(f'one_dup.{l}.{r+1}', f'{l}.{r+1} ; copy', (comb(letter, M, len(h)) + ' ; copy', f'{l}.{r+1}_def'),
                      *([(seq(comb(letter, M), 'copy ; halve * halve'), 'dup.halve')] if h else []),
                      (seq(T(k), bx, rep('copy', k), zip_(2, k), f'({seq(Z(k), *h)}) * ({seq(Z(k), *h)})'), simp(*Zs(k), 'dup.add')),
                      (seq(T(k), rep('copy', k), zip_(2, k), f'({seq(bx, Z(k), *h)}) * ({seq(bx, Z(k), *h)})'), simp(*(f'dup.{u}' for u in used), *(f'dup.{letter}.{cell[j]}' for j in js))),
                      (f'copy ; ({seq(T(k), bx, Z(k), *h)}) * ({seq(T(k), bx, Z(k), *h)})', f'-copies_twice.{k}'), (f'copy ; {l}.{r+1} * {l}.{r+1}', simp(f'{l}.{r+1}_def')))
    pp = f'{T(prod)} * {T(prod)} ; {zip_(prod)} ; {LR}'
    twice = f'{zipped()} ; products * products'
    mid = f'({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) * ({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) ; ' + sw([w for h in (0, 1) for r in range(prod) for w in (h*prod + r, (2+h)*prod + r)]) + f' ; ({LR}) * ({LR})'
    p.rewrite('copy_products', f'products ; {rep("copy", prod)} ; {zip_(2, prod)}', (f'{pp} ; {rep("copy", prod)} ; {zip_(2, prod)}', 'products_def'),
              (mid, simp('+nobound', 'dup.mul', *(f'one_dup.{l}.{r+1}' for r in range(prod) for l in 'lr'))),
              (f'(copy ; {T(prod)} * {T(prod)}) * ({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) ; ' + mid.split(' ; ', 0)[0][len(f'({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) * ({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) ; '):], f'-copies_twice.{prod}'),
              (f'(copy ; {T(prod)} * {T(prod)}) * (copy ; {T(prod)} * {T(prod)}) ; ' + mid[len(f'({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) * ({T(prod)} ; {rep("copy", prod)} ; {zip_(2, prod)}) ; '):], f'-copies_twice.{prod}'),
              (f'{zipped()} ; ({pp}) * products', '-products_def'), (twice, '-products_def'))
    p.rewrite(f'from.{m}', f'products ; out_from.{m}', (f'products ; out.{cell[-1]}', f'out_from.{m}_def'), (f'plain.{cell[-1]}', f'entry.{cell[-1]}'), (f'plain_from.{m}', f'-plain_from.{m}_def'))
    for k in range(m - 1, 0, -1):
        K = cell[k - 1]
        p.rewrite(f'from.{k}', f'products ; out_from.{k}', (f'products ; {rep("copy", prod)} ; {zip_(2, prod)} ; out.{K} * out_from.{k+1}', f'out_from.{k}_def'),
                  (f'{zipped()} ; (products ; out.{K}) * (products ; out_from.{k+1})', 'copy_products'), (f'{zipped()} ; plain.{K} * (products ; out_from.{k+1})', f'entry.{K}'),
                  (f'{zipped()} ; plain.{K} * plain_from.{k+1}', f'from.{k+1}'), (f'plain_from.{k}', f'-plain_from.{k}_def'))
    p.rewrite('fast_is_plain', 'fast', ('products ; out_from.1', 'fast_def'), ('plain_from.1', 'from.1'), ('plain', '-plain_def'))
    says = ['', f'# {prod} products give all {m} entries of the matrix product, for all linear maps at(A, _) and at(B, _) and every product that is linear on both sides', p.rule('fast_is_plain')]
    write(theory, given, says, [f'import {mod}.given', *alg, *(f'import {mod}.entry{c}.says' for c in cell), '', *p.lines])
    print(theory, totals[0], 'rows,', totals[1], 'forms,', totals[2], 'sums of rows')

STRASSEN = [([1,0,0,1],[1,0,0,1],[1,0,0,1]), ([0,0,1,1],[1,0,0,0],[0,0,1,-1]), ([1,0,0,0],[0,1,0,-1],[0,1,0,1]), ([0,0,0,1],[-1,0,1,0],[1,0,1,0]),
            ([1,1,0,0],[0,0,0,1],[-1,1,0,0]), ([-1,0,1,0],[1,1,0,0],[0,0,0,1]), ([0,1,0,-1],[0,0,1,1],[1,0,0,0])]
def sms(path):
    rows = [l.split() for l in open(path) if l.strip() and l[0] != '#']
    M = [[F(0)] * int(rows[0][1]) for _ in range(int(rows[0][0]))]
    for i, j, v in rows[1:]:
        if i == '0': break
        M[int(i) - 1][int(j) - 1] = F(v)
    return M

if __name__ == '__main__':
    multiples(12); vectors([4, 16, 2], 12, 48); lists(48)
    f = lambda M: [[F(y) for y in r] for r in M]
    if 'strassen' in sys.argv:
        matrices('matrices/strassen', "Strassen's product of two 2x2 matrices (1969), with 7 products.", 2, f(a for a, _, _ in STRASSEN), f(b for _, b, _ in STRASSEN), f(zip(*(c for _, _, c in STRASSEN))))
