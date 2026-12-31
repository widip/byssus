"""mersenne/ and granted/lucas_lehmer: what is on trust there, tried on numbers. This reads the files themselves. Needs Chyp in PYTHONPATH."""
import glob
import itertools
import os
import re
import subprocess
import sys

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
parser = pytest.importorskip('chyp.parser')
sys.setrecursionlimit(100_000)
KNOWN = {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607}      # exponents of Mersenne primes up to 1,000: https://oeis.org/A000043
def textbook(n):
    if n.bit_length() > 32 and (n & (n + 1)) == 0:
        return int(n.bit_length() in KNOWN)
    if n < 2:
        return 0
    if n < 3000:
        return int(all(n % d for d in range(2, n)))
    return int(all(n % d for d in range(2, int(n**.5) + 2)))


def tries(n, d):
    while d * d <= n:
        if n % d == 0:
            return 0
        d += 1
    return 1


def rounds(m, k, s):
    while k > 0:
        k, s = k - 1, (s * s - 2) % m
    return s


BOX = dict(add=lambda a, b: a + b, sub=lambda a, b: a - b, mul=lambda a, b: a * b, mod=lambda a, b: a % b if b else 0, lt=lambda a, b: int(a < b),
           pow=lambda a: 2**a, ite=lambda c, x, y: x if c else y, is_prime=textbook, tries=tries, rounds=rounds)


def value(g, given, known):
    val, todo = dict(zip(g.inputs(), given)), list(g.edges())
    while todo:
        e = next(e for e in todo if all(v in val for v in g.edge_data(e).s))
        todo.remove(e)
        d = g.edge_data(e)
        if d.value == 'copy':
            val.update(dict.fromkeys(d.t, val[d.s[0]]))
        elif d.value != 'del':
            args = [val[v] for v in d.s]
            v = BOX[d.value](*args) if d.value in BOX else int(d.value[2:]) if d.value.startswith('n_') else value(known[d.value + '_def'].rhs, args, known)[0]
            val[d.t[0]] = v
    return [val[v] for v in g.outputs()]


def rules(root, *modules):
    state = parser.parse(''.join(f'import {m}\n' for m in modules), os.path.join(root, 'x.chyp'))
    assert not [e for e in state.errors if not e[2].endswith('already defined.')], state.errors[:3]
    return state.rules


def fails(known, name, inputs):
    r = known[name]
    return [i for i in inputs if value(r.lhs, i, known) != value(r.rhs, i, known)]


def right():
    return rules(HERE, 'mersenne.primes', 'granted.lucas_lehmer')


def test_the_arithmetic_is_right():
    """every rule without inputs, worked out again; and nothing else is assumed beside it but choices, copies and what can be left out"""
    count = 0
    for path in glob.glob(os.path.join(HERE, 'mersenne', '**', 'given.chyp'), recursive=True):
        for line in open(path):
            if not line.startswith('rule') or re.match(r'rule (dup|drop)\.', line):
                continue
            if line in ('rule ite_yes : n_1 * id * id ; ite = id * del\n', 'rule ite_no : n_0 * id * id ; ite = del * id\n'):
                continue
            m = re.fullmatch(r'rule (\w+)((?:\.\d+)+) : ((?:n_\d+ \* )*n_\d+) ; (\w+) = n_(\d+)\n', line)
            assert m, line
            args = [int(x) for x in re.findall(r'\d+', m[3])]
            assert BOX[m[4]](*args) == int(m[5]) and m[1] == m[4] and [int(x) for x in m[2][1:].split('.')] == args, line
            count += 1
    assert count > 1000


def test_the_granted_theorem_on_numbers():
    known = right()
    assert not fails(known, 'lucas_lehmer', [(p,) for p in [*range(41), *(p for p in KNOWN if p > 40), 67, 257, 997]])
    # more than is granted: up to p = 1,000 the rest is 0 for exactly the known exponents above 2
    assert {p for p in range(2, 1000) if value(known['lucas_def'].rhs, (p,), known) == [0]} == KNOWN - {2}


def test_the_definitions_on_numbers():
    known = right()
    assert not fails(known, 'round', itertools.product(range(1, 12), range(-2, 6), range(-3, 9)))
    assert not fails(known, 'prime_is', [(n,) for n in range(-3, 2000)])
    assert not fails(known, 'one_try', itertools.product(range(60), range(1, 12)))
    for r in ('ite_yes', 'ite_no'):
        assert not fails(known, r, itertools.product(range(-3, 7), range(-3, 7)))


def test_a_wrong_copy_proves_zero_is_one(tmp_path):
    """without "1 < p" the theorem is false for p = 1. Chyp can't know that, and accepts 0 = 1; the numbers show it"""
    run = lambda *args: subprocess.run([sys.executable, *args], capture_output=True, text=True)
    tools = os.path.join(HERE, 'tools')
    assert run(os.path.join(tools, 'mersenne.py'), '--root', str(tmp_path), 'wrong').returncode == 0
    said = run(os.path.join(tools, 'check.py'), '--root', str(tmp_path), 'mersenne.zero')
    assert said.returncode == 0 and 'WRONG COPY' in said.stdout, said.stdout + said.stderr
    assert fails(rules(str(tmp_path), 'mersenne.primes', 'granted.lucas_lehmer'), 'lucas_lehmer', [(p,) for p in range(30)]) == [(0,), (1,)]


def test_the_theories_are_what_the_tool_writes(tmp_path):
    names = [d for d in os.listdir(os.path.join(HERE, 'mersenne')) if re.fullmatch(r'(trial|lucas)_\d+', d)]
    out = subprocess.run([sys.executable, os.path.join(HERE, 'tools', 'mersenne.py'), '--root', str(tmp_path), *names], capture_output=True, text=True)
    assert out.returncode == 0 and len(names) == 7, out.stderr
    for path in tmp_path.rglob('*.chyp'):
        assert path.read_text() == open(os.path.join(HERE, path.relative_to(tmp_path))).read(), path
