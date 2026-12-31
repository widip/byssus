"""The algorithms as they are written in given.chyp, run on matrices whose entries are 2x2 matrices, and wrong versions that Chyp must refuse.

    PYTHONPATH=FOLDER_OF_CHYP python -m pytest tests/test_products.py"""
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
import chyp.parser as CP

mm = lambda a, b: tuple(tuple(sum(a[i][k] * b[k][j] for k in (0, 1)) for j in (0, 1)) for i in (0, 1))
ad = lambda a, b: tuple(tuple(x + y for x, y in zip(p, q)) for p, q in zip(a, b))
sc = lambda c, a: tuple(tuple(c * x for x in p) for p in a)

def run(theory, box, A, B, N=F):
    """the outputs of a box of given.chyp, and how many products it makes"""
    st = CP.parse(f'import {theory}.given\n', os.path.join(ROOT, 'x.chyp')); assert all(e[2].endswith('already defined.') for e in st.errors)          # a theory reached in two ways
    count = [0]
    def go(name, args):
        if re.fullmatch(r'[ab]\.\d\d', name): return [args[0][int(name[2]) - 1][int(name[3]) - 1]]
        rule = st.rules.get(name + '_def')
        if rule:
            g = rule.rhs; val = dict(zip(g.inputs(), args)); todo = list(g.edges())
            while todo:
                later = []
                for e in todo:
                    d = g.edge_data(e)
                    if all(v in val for v in d.s): val.update(zip(d.t, go(d.value, [val[v] for v in d.s])))
                    else: later.append(e)
                assert len(later) < len(todo); todo = later
            return [val[v] for v in g.outputs()]
        if name == 'mul': count[0] += 1
        return {'some_numbers': lambda: [None], 'ring': lambda r: [r], 'sum.of': lambda r: ['add'], 'product.of': lambda r: ['mul'], 'inverse': lambda k, x: [sc(-1, x)], 'unit': lambda k: [sc(0, ONE)],
                'with': lambda k, x, y: [{'add': ad, 'mul': mm}[k](x, y)], 'copy': lambda x: [x, x], 'del': lambda x: [], 'add': lambda x, y: [ad(x, y)], 'neg': lambda x: [sc(-1, x)], 'halve': lambda x: [sc(N(1) / 2, x)], 'turn': lambda x: [sc(1j, x)], 'zero': lambda: [sc(0, ONE)],
                'one': lambda: [ONE], 'i': lambda: [sc(1j, ONE)], 'half': lambda: [sc(N(1) / 2, ONE)], 'mul': lambda x, y: [mm(x, y)]}[name](*args)
    return go(box, [A, B]), count[0]
ONE = ((F(1), F(0)), (F(0), F(1)))


def test_right_on_matrices():
    for theory, n, products in (('matrices.strassen', 2, 7),):
        # small numbers over 8 are exact in floating point
        N = complex if 'complex' in theory else F
        entry = lambda: tuple(tuple(F(random.randint(-9, 9)) if N is F else complex(random.randint(-9, 9), random.randint(-9, 9)) for _ in (0, 1)) for _ in (0, 1))
        A, B = ([[entry() for _ in range(n)] for _ in range(n)] for _ in (0, 1))
        want = []
        for i in range(n):
            for j in range(n):
                t = sc(0, ONE)
                for k in range(n): t = ad(t, mm(A[i][k], B[k][j]))
                want.append(t)
        fast, c = run(theory, 'fast', A, B, N); plain, d = run(theory, 'plain', A, B, N)
        st = CP.parse(f'import {theory}.given\n', os.path.join(ROOT, 'x.chyp')); g = st.rules['products_def'].rhs
        boxes = sum(g.edge_data(e).value == 'mul' for e in g.edges())
        assert fast == want and plain == want and boxes == products and d == n ** 3
        assert not any(g_ == 'mul' for k in ('out_from.1',) for g_ in [st.rules[k + '_def'].rhs.edge_data(e).value for e in st.rules[k + '_def'].rhs.edges()])
        print(f'ok   {theory}: right on matrices of 2x2 matrices, {boxes} products, and {d} in the plain one')


def verdict(change):
    with tempfile.TemporaryDirectory() as d:
        for x in ('core', 'algebra', 'bilinear', 'logic', 'relations', 'order', 'matrices/strassen'): shutil.copytree(os.path.join(ROOT, x), os.path.join(d, x))
        p = os.path.join(d, 'matrices/strassen/given.chyp'); t = open(p).read(); new = change(t); assert new != t; open(p, 'w').write(new)
        return subprocess.run([sys.executable, os.path.join(ROOT, 'tools/check.py'), '--root', d, 'matrices.strassen'], capture_output=True, text=True).returncode


def test_wrong_products_are_refused():
    assert verdict(lambda t: t + '# nothing changed\n') == 0
    for what, change in (('a sign of a product', lambda t: t.replace('b.12 * (b.22 ; neg)', 'b.12 * b.22')), ('the order of a product', lambda t: t.replace('l.3 * r.3 ; mul', 'l.3 * r.3 ; sw ; mul')),
                         ('the plain product', lambda t: t.replace('(copies.2 ; a.11 * a.12)', '(copies.2 ; a.12 * a.11)', 1))):
        assert verdict(change) == 1, what; print('ok   refused: Strassen with a change in', what)
