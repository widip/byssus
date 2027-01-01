"""The laws nearest the end of theories/zeros, written in Lean from the Chyp files and proved there, with the Lean proof of the Riemann hypothesis.

    python3 tools/zeros_in_lean.py write FILE       writes one Lean file
    python3 tools/zeros_in_lean.py check FILE       writes it, and lets Lean check it (4 minutes): `lean` in PATH, and LEAN_PATH as in lean/zeros/README.md
    python3 tools/zeros_in_lean.py note FILE        the same, and notes in lean/zeros/checked.txt what Lean has checked

What each law says is written by this program, so nobody can copy one wrongly. By hand are what each box means (lean/zeros/boxes.txt) and the proofs (lean/zeros/proofs.txt).
A definition of a given.chyp is written down as it stands there. Needs Chyp in PYTHONPATH."""
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
import chyp.parser          # noqa: E402
from theories import copies, terms          # noqa: E402

FILES = ['numbers/greater/given', 'numbers/compared/given', 'numbers/estimates/given', 'zeros/plane/given', 'granted/functional_equation', 'granted/zeta_zeros', 'zeros/comparison/given',
         'granted/bound_from_remainder', 'granted/one_sided_criterion', 'zeros/riemann/given']
SAYS = {'zeros/comparison/says': ['main_inequality'], 'zeros/riemann/says': ['generalized_riemann', 'riemann']}        # the theorems whose wording is checked too
box = lambda b: 'b_' + re.sub(r'\W', '_', b)
law = lambda n: 'law_' + re.sub(r'\W', '_', n)


def term(t):
    if t[0] == 'v':
        return f'x{t[1]}'
    return box(t[0]) if len(t) == 1 else f'({box(t[0])} {" ".join(map(term, t[1:]))})'


def read_once(files):
    """Chyp's state with these files and all that they import. Each is read once: Chyp itself reads a file again for each import of it, which takes minutes here"""
    seen, text = set(), []

    def add(m):
        if m in seen:
            return
        seen.add(m)
        with open(os.path.join(HERE, m + '.chyp'), encoding='utf-8') as f:
            lines = f.read().split('\n')
        for x in lines:
            if x.startswith('import '):
                add(x.split()[1].replace('.', '/'))
        text.append('\n'.join(x for x in lines if not x.startswith('import ')))
    for m in files:
        add(m)
    state = chyp.parser.parse('\n'.join(text), os.path.join(HERE, 'all.chyp'))
    wrong = [e for e in state.errors if not str(e[-1]).endswith('already defined.')]        # some laws stand in two files, with the same words
    if wrong:
        raise ValueError(str(wrong[0]))
    return state


def statements():
    """(definitions, laws): a name, how many wires go in, and two terms"""
    defs, laws, state = [], [], read_once([*FILES, *SAYS])
    for path in [*FILES, *SAYS]:
        where = os.path.join(HERE, path + '.chyp')
        with open(where) as f:
            text = f.read()
        for kind, name in re.findall(r'(?m)^(rule|def) (\S+)', text):
            rule = state.rules[name + '_def' * (kind == 'def')]
            if copies(rule.lhs) or name not in SAYS.get(path, [name]):
                continue
            (left,), (right,) = terms(rule.lhs), terms(rule.rhs)
            (defs if kind == 'def' else laws).append((name, len(rule.lhs.inputs()), left, right))
    return defs, laws


def part(name):
    with open(os.path.join(HERE, 'lean', 'zeros', name)) as f:
        return f.read()


def written():
    defs, laws = statements()
    args = lambda n: f' ({" ".join(f"x{i}" for i in range(n))} : ℝ)' if n else ''
    out = [part('boxes.txt'), '/-! ## The definitions, from the Chyp files -/\n']
    out += [f'def {box(name)}{args(n)} : ℝ := {term(right)}' for name, n, _, right in defs]
    out += ['\n/-! ## The laws, from the Chyp files -/\n']
    out += [f'def {law(name)} : Prop := ' + (f'∀ {" ".join(f"x{i}" for i in range(n))} : ℝ, ' if n else '') + f'{term(left)} = {term(right)}' for name, n, left, right in laws]
    proofs = part('proofs.txt')
    proved = re.findall(r'(?m)^theorem p_(\w+) : law_\1 ', proofs)
    missing = [name for name, *_ in laws if law(name)[4:] not in proved]
    if missing:
        raise ValueError(f'no proof in lean/zeros/proofs.txt: {", ".join(missing)}')
    out += ['', proofs, 'end Zeros', 'end\n', *(f'#print axioms Zeros.p_{p}' for p in proved), part('rests_on.txt')]
    return '\n'.join(out), proved


def line(text, proved):
    return f'{len(proved)} laws, {hashlib.sha256(text.encode()).hexdigest()[:16]}: {" ".join(proved)}\n'


def main():
    what, path = sys.argv[1:]
    text, proved = written()
    with open(path, 'w') as f:
        f.write(text)
    print(f'{len(proved)} laws written')
    if what in ('check', 'note'):
        p = subprocess.run(['lean', '--tstack=400000', path], capture_output=True, text=True)
        out = re.sub(r'\n +', ' ', p.stdout)
        good = re.findall(r"'Zeros\.p_(\w+)' (?:depends on axioms: \[([\w., ]*)\]|does not depend on any axioms)", out)
        fine = [n for n, a in good if set(a.replace(' ', '').split(',')) <= {'', 'propext', 'Classical.choice', 'Quot.sound'}]
        if p.returncode or 'the granted laws use none of' not in out or len(fine) != len(proved):
            sys.exit(f'{p.stdout[-6000:]}{p.stderr[-2000:]}\n{len(fine)} of {len(proved)} laws proved')
        print(f'Lean proves all {len(fine)}, with its usual axioms only')
        if what == 'note':
            with open(os.path.join(HERE, 'lean', 'zeros', 'checked.txt'), 'w') as f:
                f.write(line(text, proved))


if __name__ == '__main__':
    main()
