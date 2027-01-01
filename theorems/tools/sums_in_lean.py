"""One world in Lean where every law about folds, sums and matrices holds, and where not all things are the same. So x = y doesn't follow from these laws, unless Lean has
a contradiction. Once it did follow (tests/test_core.py, test_tables_have_no_one_after_another), and no search had found it.

    python3 tools/sums_in_lean.py check DIR [note]    writes the laws in DIR and lets Lean judge them, 10 s. `note` writes lean/sums/checked.txt. What Lean needs: lean/README.md

By hand: the world (lean/sums/world.txt, what each box does) and the proofs (lean/sums/proofs.txt). This program writes what the laws say. A box that has a definition in Chyp
keeps that definition. That a box can be copied and erased holds here because every box is a function. Needs Chyp in PYTHONPATH."""
import hashlib
import os
import re
import subprocess
import sys

from theories import CASES

HERE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lean', 'sums')
THEORIES = ['logic/when', 'core/operations', 'core/maps', 'core/rings', 'core/functions', 'core/recursion', 'algebra/folds', 'algebra/group', 'algebra/sums',
            'algebra/additive', 'matrices/products', 'matrices/three']
text = lambda name: open(os.path.join(HERE, name), encoding='utf-8').read()


def written(theories=THEORIES):
    """the definitions, and what each law says: (theory, name, statement)"""
    own, made = set(re.findall(r'^def (\S+)', text('world.txt'), re.M)), {box for name in theories for box in CASES[name].boxes if box in CASES[name].equations}
    def lean(box):
        plain = box.replace('.', '_')
        return 'b_' + plain if box in made else plain if plain in own else plain + "'" if plain + "'" in own else 'b_' + plain
    def show(t): return f'x{t[1]}' if t[0] == 'v' else lean(t[0]) if len(t) == 1 else f'({lean(t[0])} {" ".join(map(show, t[1:]))})'
    def wires(t): return {t[1]} if t[0] == 'v' else set().union(*map(wires, t[1:]))
    given = lambda xs: f' ({" ".join(f"x{x}" for x in xs)} : W)' if xs else ''
    definitions, laws, seen = [], [], {'copy', 'del'}
    for name in theories:
        case = CASES[name]
        for box in case.boxes:
            if box in seen: continue
            seen.add(box)
            if lean(box).startswith('b_'):
                if box not in case.equations: raise SystemExit(f'{name}: lean/sums/world.txt has to say what {box} does')
                left, right = case.equations[box]; definitions.append(f'def {lean(box)}{given([x[1] for x in left[1:]])} : W := {show(right)}')
        for law in re.findall(r'^([\w.]+) :', case['axioms'], re.M):
            if law in case.equations and law not in case.boxes:
                left, right = case.equations[law]; xs = sorted(wires(left) | wires(right)); laws.append((name, law, (f'∀{given(xs)}, ' if xs else '') + f'{show(left)} = {show(right)}'))
            elif not re.match(r'(dup|drop)\.|copy_(assoc|comm|del_l|del_r)$', law): raise SystemExit(f'{name}: {law} was not read')
    return definitions, laws


def noted(definitions, laws):
    lines = ['# What Lean has checked, written by tools/sums_in_lean.py: how many laws, and a sum of what they say, with the world and the proofs']
    for name in dict.fromkeys(x[0] for x in laws):
        here = [f'{law}: {says}' for n, law, says in laws if n == name]; lines.append(f'{name}: {len(here)} laws, {hashlib.sha256(chr(10).join(here).encode()).hexdigest()[:16]}')
    return '\n'.join(lines + [f'by hand: {hashlib.sha256((text("world.txt") + text("proofs.txt") + chr(10).join(definitions)).encode()).hexdigest()[:16]}']) + '\n'


def files(definitions, laws, proofs=None):
    """what Lean gets"""
    proof = dict(re.findall(r'^-- ([\w.]+)\n(.*?)(?=^-- |\Z)', text('proofs.txt') if proofs is None else proofs, re.S | re.M))
    out = 'import World\nopen Classical\nnoncomputable section\nnamespace Sums\n' + '\n'.join(definitions) + '\n' + proof['before']
    for name, law, says in laws: out += f'/-- {name} -/\ntheorem law_{law.replace(".", "_")} : {says} := by\n{proof.get(law, "  intros; rfl").rstrip()}\n'
    out += '/-- two different things -/\ntheorem two : none\' ≠ next none\' := by\n  intro h; have := congrFun h 0; simp [none\', next, num, val] at this\n'
    return {'World.lean': text('world.txt'), 'Laws.lean': out + 'end Sums\n'}


def check(out, **other):
    definitions, laws = written(); os.makedirs(out, exist_ok=True)
    env = {**os.environ, 'LEAN_PATH': os.environ.get('LEAN_PATH', '') + os.pathsep + os.path.abspath(out)}
    for name, code in files(definitions, laws, **other).items():
        open(os.path.join(out, name), 'w', encoding='utf-8').write(code)
        r = subprocess.run(['lean', '-o', name.replace('.lean', '.olean'), name], cwd=out, env=env, capture_output=True, text=True)
        if r.returncode or 'error' in r.stdout or 'sorry' in r.stdout: return r.stdout + r.stderr
    return ''


if __name__ == '__main__':
    if len(sys.argv) < 3 or sys.argv[1] != 'check': raise SystemExit(__doc__)
    wrong = check(sys.argv[2])
    if wrong: raise SystemExit(wrong[:4000])
    definitions, laws = written(); print(f'Lean accepts {len(laws)} laws of {len(THEORIES)} theories, all in one world')
    if 'note' in sys.argv: open(os.path.join(HERE, 'checked.txt'), 'w', encoding='utf-8').write(noted(definitions, laws))
