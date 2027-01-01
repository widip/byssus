"""One world in Lean where every law about folds, sums, matrices, lenses, arrays, modules, finite sets and steps holds, and where not all things are the same. So x = y doesn't follow from these laws, unless Lean has
a contradiction. Once it did follow (tests/test_core.py, test_tables_have_no_one_after_another), and no search had found it.

    python3 tools/sums_in_lean.py check DIR [note]    writes the laws in DIR and lets Lean judge them, 15 s. `note` writes lean/sums/checked.txt. What Lean needs: lean/README.md

By hand: the world (lean/sums/world.txt, what each box does) and the proofs (lean/sums/proofs.txt). This program writes what the laws say. A box that has a definition in Chyp
keeps that definition. That a box can be copied and erased holds here because every box is a function. Needs Chyp in PYTHONPATH."""
import hashlib
import os
import re
import subprocess
import sys

from theories import CASES

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.join(ROOT, 'lean', 'sums')
THEORIES = ['logic/when', 'core/operations', 'core/maps', 'core/rings', 'core/functions', 'core/recursion', 'algebra/folds', 'algebra/group', 'algebra/sums',
            'algebra/additive', 'matrices/products', 'matrices/three', 'core/pairs', 'polynomials/shapes', 'polynomials/operations', 'lenses/laws', 'lenses/fitted', 'lenses/apart', 'arrays/cells', 'arrays/ranks',
            'arrays/numbered', 'arrays/jagged', 'arrays/loops', 'arrays/tensors', 'core/modules', 'core/finite_sets', 'core/double_sums', 'core/module_sums',
            'lenses/pairs', 'lenses/inside', 'worlds/steps', 'worlds/looks', 'worlds/through', 'worlds/printing', 'worlds/imitates', 'worlds/inside', 'worlds/talk', 'worlds/files',
            'algebra/halving', 'algebra/pairings', 'algebra/scalars', 'bilinear/tensor', 'bilinear/products']
CHOICES = '\n'.join(open(os.path.join(ROOT, 'granted', x + '.chyp'), encoding='utf-8').read() for x in ('function_of_choice', 'function_of_choice_sets'))
CHOSEN = re.findall(r'^rule ([\w.]+)', CHOICES, re.M)
text = lambda name: open(os.path.join(HERE, name), encoding='utf-8').read()


def is_choice(left, right):
    """f(.., when(x, y, z, w), ..) = when(x, y, f(.., z, ..), f(.., w, ..)). Lean proves this once for any f (theorem of_choice in lean/sums/proofs.txt)"""
    return any(t[0] == 'when' and right == ('when', t[1], t[2], *(left[:i] + (t[j],) + left[i + 1:] for j in (3, 4))) for i, t in enumerate(left) if i)


def written(theories=THEORIES):
    """the definitions, and what each law says: (theory, name, statement)"""
    own, names, made = set(re.findall(r'^def (\S+)', text('world.txt'), re.M)), {}, {}
    known = lambda path: open(os.path.join(ROOT, path), encoding='utf-8').read()
    given = lambda name: known(name + '/given.chyp')
    def under(name):
        out = given(name); out += ''.join(known(x.replace('.', '/') + '.chyp') for x in re.findall(r'^import (granted\.\w+)', out, re.M))
        return {name}.union(*(under(x.replace('.', '/')) for x in re.findall(r'^import ([\w.]+)\.given', out, re.M)))
    def lean(box):
        """the Lean name of a box. Two theories may use one name for two things: what counts is the one that this theory is built on"""
        plain = box.replace('.', '_'); special = plain + '_' + name.split('/')[1]
        if box in mine and (name, box) not in names:
            if box in case.equations:
                left, right = case.equations[box]; names[name, box] = ''
                same = [x for x, says in made.get(box, {}).items() if says == (len(left), show(right))]                          # two theories may define it alike
                names[name, box] = same[0] if same else 'b_' + plain + str(len(made.get(box, {})) + 1).replace('1', '')
                made.setdefault(box, {})[names[name, box]] = len(left), show(right)
            else: names[name, box] = special if special in own else plain if plain in own and not ('.' in box and plain + "'" in own) else plain + "'" if plain + "'" in own else 'b_' + plain
        found = {names[x, box] for x in below if (x, box) in names}
        if len(found) != 1: raise SystemExit(f'{name}: {box} has {len(found)} meanings')
        return found.pop()
    def show(t): return f'x{t[1]}' if t[0] == 'v' else lean(t[0]) if len(t) == 1 else f'({lean(t[0])} {" ".join(map(show, t[1:]))})'
    def wires(t): return {t[1]} if t[0] == 'v' else set().union(*map(wires, t[1:]))
    wired = lambda xs: f' ({" ".join(f"x{x}" for x in xs)} : W)' if xs else ''
    definitions, laws, seen = [], [], set()
    for name in theories:
        case, below = CASES[name], under(name)
        mine = [box for box in case.boxes if not re.search(rf'^gen {re.escape(box)} :', CHOICES, re.M) or re.search(rf'^(gen|def) {re.escape(box)} ', given(name), re.M)
                or {box.replace('.', '_'), box.replace('.', '_') + "'"} & own]                   # the granted theorem on choices names many boxes that this theory doesn't use
        for box in mine:
            if box in ('copy', 'del') or lean(box) in seen: continue
            seen.add(lean(box))
            if lean(box).startswith('b_'):
                if box not in case.equations: raise SystemExit(f'{name}: lean/sums/world.txt has to say what {box} does')
                left, right = case.equations[box]; definitions.append(f'def {lean(box)}{wired([x[1] for x in left[1:]])} : W := {show(right)}')
        for law in re.findall(r'^([\w.]+) :', case['axioms'], re.M):
            if law in case.equations and law not in case.boxes:
                left, right = case.equations[law]
                if law in CHOSEN and is_choice(left, right): continue
                xs = sorted(wires(left) | wires(right)); laws.append((name, law, (f'∀{wired(xs)}, ' if xs else '') + f'{show(left)} = {show(right)}'))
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
    out += '/-- two different things -/\ntheorem two : none\' ≠ next none\' := by\n  intro h; have := congrArg num h; simp [none\', next] at this\n'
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
