"""Does a theory contradict itself? Asks Twee, a program that looks for proofs of equations, whether any two values are equal by what a theory assumes.

    PYTHONPATH=FOLDER_OF_CHYP python tools/collapse.py TWEE SECONDS [THEORY...]

TWEE is the program (github.com/nick8325/twee), and SECONDS is for each theory. Without names it takes every theory but mirror/ and mersenne/, four at a time.
It reads what the theory assumes and defines, with all the theories below it and the granted theorems they name. There are three answers, and only the first two are proofs:

    COLLAPSES         any two values are equal, so every theorem here says nothing. The laws that Twee used are named. Write the proof in Chyp before you believe it
    no, complete      Twee came to an end without it, so it doesn't follow
    none found        the time was over. This says little: more seconds may find it

A law that erases a wire whose box may never end (a run of a program) is read here as if all runs end, so in programs/, computability/, computer/ and complexity/ a
contradiction can be one of this reading only (the halting argument). Laws that are no equations between terms aren't read, but their
number is printed."""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
import chyp.parser
from theories import CASES, NoTerm, copies, terms

LONG = 2000
names = {}


def plain(name):
    out = re.sub(r'\W', '_', name)
    out = out if out[0].islower() else 'b_' + out
    while names.setdefault(out, name) != name:
        out += '_'
    return out


def show(t):
    return f'X{t[1]}' if t[0] == 'v' else plain(t[0]) + ('(' + ','.join(map(show, t[1:])) + ')' if len(t) > 1 else '')


def size(g):
    """how long the terms of a diagram are. What is copied is written out each time, so a small diagram can be a very long term"""
    made, known = {v: e for e in g.edges() for v in g.edge_data(e).t}, {}

    def of(v):
        if v not in known:
            known[v] = 1 + sum(map(of, g.edge_data(made[v]).s)) if v in made else 1
        return known[v]
    return sum(map(of, g.outputs()))


def assumed(theory):
    """the laws and definitions that given.chyp states or imports, and how many aren't equations between terms (nor about copying and erasing)"""
    state = chyp.parser.parse(f'import {theory.replace("/", ".")}.given\n', os.path.join(ROOT, 'all.chyp'))
    wrong = [e for e in state.errors if 'already defined' not in str(e)]
    if wrong:
        raise ValueError(str(wrong[0]))
    out, left = {}, 0
    for law, rule in sorted(state.rules.items()):
        if copies(rule.lhs):
            continue
        try:
            a, b = (terms(rule.lhs), terms(rule.rhs)) if size(rule.lhs) + size(rule.rhs) < LONG else ((), ())
        except NoTerm:
            a = b = ()
        if len(a) == len(b) == 1:
            out[law] = a[0], b[0]
        else:
            left += 1
    return out, left


def problem(laws):
    return '\n'.join([f'cnf({plain(name)},axiom,{show(a)}={show(b)}).' for name, (a, b) in laws.items()] + ['cnf(goal,negated_conjecture,one_value!=another_value).', ''])


def ask(twee, seconds, theory):
    try:
        laws, left = assumed(theory)
    except ValueError as e:
        return f'not read: {e}'
    with tempfile.NamedTemporaryFile('w', suffix='.p') as f:
        f.write(problem(laws))
        f.flush()
        size = f'{len(laws)} laws' + (f', {left} not read' if left else '')
        try:
            out = subprocess.run([twee, f.name, '--no-colour'], capture_output=True, text=True, timeout=seconds).stdout
        except subprocess.TimeoutExpired:
            return f'none found in {seconds} s ({size})'
    if 'RESULT: Unsatisfiable' in out:
        return 'COLLAPSES by ' + ', '.join(names.get(x, x) for x in dict.fromkeys(re.findall(r'by axiom \d+ \((\w+)\)', out)))
    return f'no, complete ({size})' if 'RESULT: Satisfiable' in out else 'Twee gave no answer: ' + out[-200:]


if __name__ == '__main__':
    twee, seconds, *theories = sys.argv[1:]
    theories = [t.replace('.', '/') for t in theories] or [n for n in CASES.names() if not n.startswith(('mersenne', 'mirror'))]
    bad = 0
    with ProcessPoolExecutor(4) as pool:
        for theory, answer in zip(theories, pool.map(ask, [twee] * len(theories), [int(seconds)] * len(theories), theories, chunksize=3 if len(theories) > 20 else 1)):
            bad += answer.startswith('COLLAPSES')
            print(f'{theory}: {answer}', flush=True)
    sys.exit(bad > 0)
