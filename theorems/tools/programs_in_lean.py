"""Two worlds in Lean for the laws about programs. In lean/programs, programs are mathlib's codes of partial recursive functions. In lean/steps they are texts of a small
language, where each run has its steps. Every law that the theories below assume holds there. So x = y doesn't follow from them, unless Lean has a contradiction.

    python3 tools/programs_in_lean.py check DIR [programs] [steps] [note]
writes the laws in DIR and lets Lean judge them, 20 s. `note` writes lean/programs/checked.txt and lean/steps/checked.txt. What Lean needs: lean/README.md

By hand: the worlds (world.txt, what each box does) and the proofs (proofs.txt). This program writes what the laws say, from Chyp's own diagrams. A box
may give no answer, so a law says: these things come out on the left exactly when they come out on the right. Inner wires are values that there are. That a box can be copied or
erased is a law like any other here. Needs Chyp in PYTHONPATH."""
import hashlib
import os
import re
import subprocess
import sys

from theories import CASES, ROOT

# lean/programs: programs are mathlib's codes. lean/steps: a small language, where each run has its steps, and so its time
WORLDS = {
    'programs': ['computer/laws', 'computer/halting', 'computer/rice', 'core/texts', 'core/programs', 'computability/truths', 'computability/rice'],
    'steps': ['core/texts', 'core/programs', 'computability/truths', 'granted/sums', 'complexity/steps', 'granted/if_then_else', 'complexity/polynomials', 'complexity/quick', 'complexity/problems']}
# what Rice's theorem supposes of q, and shows to be impossible. So no world has it
SUPPOSED = re.compile(r'computer/rice: (supposed_\w+|by_cases)$')
text = lambda world, name: open(os.path.join(ROOT, 'lean', world, name), encoding='utf-8').read()
source = lambda name: open(os.path.join(ROOT, name + '.chyp' if name.startswith('granted/') else name + '/given.chyp'), encoding='utf-8').read()


def under(name): return {name}.union(*(under(x.replace('.', '/')) for x in re.findall(r'^import ([\w.]+?)(?:\.given)?$', source(name), re.M)))


def written(world):
    """the definitions, and what each law says: (theory, name, statement)"""
    own = {n: kind for n, kind in re.findall(r'^def (\w+)(?: \([\w ]+ : ℕ\))* : (?:ℕ → )*(Prop|ℕ)(?: :=|$)', text(world, 'world.txt'), re.M)}
    names, definitions, laws = {}, [], []

    def lean(name, box):
        """the Lean name of a box in a theory: of the theory where it is made, among those that this one is built on"""
        found = {names[x, box] for x in under(name) if (x, box) in names}
        if len(found) != 1: raise SystemExit(f'{name}: {box} has {len(found)} meanings. Say what it does in lean/{world}/world.txt')
        return found.pop()

    def wires(g, ends):
        """the boxes of a diagram as conditions on its wires. `ends` names the wires that come in and go out"""
        at, same = {}, []
        for v, x in zip(list(g.inputs()) + list(g.outputs()), ends):
            if v in at: same.append(f'{x} = {at[v]}')
            else: at[v] = x
        inner = []
        for e in g.edges():
            for v in [*g.edge_data(e).s, *g.edge_data(e).t]:
                if v not in at: at[v] = f'w{len(inner)}'; inner.append(at[v])
        for e in g.edges():
            d = g.edge_data(e); s, t = [at[v] for v in d.s], [at[v] for v in d.t]
            if d.value == 'copy': same += [f'{x} = {s[0]}' for x in t]
            elif d.value != 'del':
                box = lean(name, d.value); value = own.get(box) == 'ℕ'
                same.append(f'{t[0]} = {" ".join([box] + s)}' if value else ' '.join([box] + s + t))
        return (f'∃ {" ".join(inner)}, ' if inner else '') + (' ∧ '.join(same) or 'True')

    def ends(g): return [f'i{k}' for k in range(len(g.inputs()))] + [f'o{k}' for k in range(len(g.outputs()))]

    for name in WORLDS[world]:
        above = next(x for x in WORLDS[world] if name in under(x) and not x.startswith('granted/'))          # Chyp reads a granted theorem with a theory that is built on it
        rules, code = CASES[above].rules, source(name); made = {}
        for kind, box in re.findall(r'^(gen|def) ([^\s:]+)', code, re.M):
            plain = box.replace('.', '_')
            if box in ('copy', 'del'): continue
            if kind == 'def':
                g = rules[box + '_def'].rhs; says = ends(g), wires(g, ends(g))
                names[name, box] = n = 'b_' + plain if not any(d.startswith(f'def b_{plain} ') for d in definitions) else f'b_{plain}_{name.replace("/", "_")}'
                definitions.append(f'def {n}{" (" + " ".join(says[0]) + " : ℕ)" if says[0] else ""} : Prop := {says[1]}')
            else:
                n = next((x for x in (f'{plain}_{name.replace("/", "_")}', plain) if x in own), None)
                if not n: raise SystemExit(f'{name}: lean/{world}/world.txt has to say what {box} does')
                names[name, box] = n
        for law in re.findall(r'^rule (\S+)', code, re.M):
            if SUPPOSED.match(f'{name}: {law}'): continue
            r = rules[law]; xs = ends(r.lhs)
            laws.append((name, law, (f'∀ {" ".join(xs)} : ℕ, ' if xs else '') + f'({wires(r.lhs, xs)}) ↔ ({wires(r.rhs, xs)})'))
    return definitions, laws


def noted(world, definitions, laws):
    lines = ['# What Lean has checked, written by tools/programs_in_lean.py: how many laws, and a sum of what they say, with the world and the proofs']
    for name in dict.fromkeys(x[0] for x in laws):
        here = [f'{law}: {says}' for n, law, says in laws if n == name]; lines.append(f'{name}: {len(here)} laws, {hashlib.sha256(chr(10).join(here).encode()).hexdigest()[:16]}')
    return '\n'.join(lines + [f'by hand: {hashlib.sha256((text(world, "world.txt") + text(world, "proofs.txt") + chr(10).join(definitions)).encode()).hexdigest()[:16]}']) + '\n'


def files(world, definitions, laws):
    """what Lean gets"""
    proof = dict(re.findall(r'^-- (\S+)\n(.*?)(?=^-- |\Z)', text(world, 'proofs.txt'), re.S | re.M))
    boxes = ', '.join(re.match(r'def (\w+)', d)[1] for d in definitions)
    out = 'import World\nopen Classical\nnoncomputable section\nnamespace Programs\n' + proof['first'] + '\n'.join(definitions) + '\n'
    out += proof['before'].replace('BOXES', boxes)
    for name, law, says in laws:
        out += f'/-- {name} -/\ntheorem law_{name.replace("/", "_")}_{law.replace(".", "_")} : {says} := by\n{proof.get(name + ":" + law, proof.get(law, "  easy")).rstrip()}\n'
    out += '/-- two different values -/\ntheorem two : yes ≠ no := no_yes.symm\n'
    return {'World.lean': text(world, 'world.txt'), 'Laws.lean': out + 'end Programs\n'}


def check(world, out):
    definitions, laws = written(world); os.makedirs(out, exist_ok=True)
    env = {**os.environ, 'LEAN_PATH': os.environ.get('LEAN_PATH', '') + os.pathsep + os.path.abspath(out)}
    for name, code in files(world, definitions, laws).items():
        open(os.path.join(out, name), 'w', encoding='utf-8').write(code)
        r = subprocess.run(['lean', '-o', name.replace('.lean', '.olean'), name], cwd=out, env=env, capture_output=True, text=True)
        if r.returncode or 'error' in r.stdout or 'sorry' in r.stdout: return r.stdout + r.stderr
    return ''


if __name__ == '__main__':
    if len(sys.argv) < 3 or sys.argv[1] != 'check': raise SystemExit(__doc__)
    for world in [x for x in sys.argv[3:] if x in WORLDS] or WORLDS:
        wrong = check(world, os.path.join(sys.argv[2], world))
        if wrong: raise SystemExit(f'lean/{world}: {wrong[:200000]}')
        definitions, laws = written(world); print(f'lean/{world}: Lean accepts {len(laws)} laws of {len(WORLDS[world])} theories, all in one world')
        if 'note' in sys.argv: open(os.path.join(ROOT, 'lean', world, 'checked.txt'), 'w', encoding='utf-8').write(noted(world, definitions, laws))
