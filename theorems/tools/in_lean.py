"""The laws about numbers, written in Lean and proved there with mathlib, for the real 1, 2, 3, ... So these laws contradict nothing, unless Lean does.

    python3 tools/in_lean.py write DIR        write the files
    python3 tools/in_lean.py check DIR        write them, and let Lean check them. Needs `lean` in PATH and mathlib's folders in LEAN_PATH (lean/README.md); about 3 minutes
    python3 tools/in_lean.py check DIR note   the same, and write down in lean/checked.txt what was checked

This program writes what each law says, so nobody can copy one wrongly. By hand are: what each box means (lean/boxes.txt), facts on those boxes (lean/base.txt), and proofs
(lean/proofs.txt). A law with no proof there gets one of a few general tactics. Lean judges all of them, and a law that is false can't pass.

All is one kind of thing, the numbers 1, 2, 3, ..., as the laws have one kind. Whole numbers and functions are written down as such numbers, in an order that nobody has to know.
Needs Chyp in PYTHONPATH."""
import collections
import hashlib
import os
import re
import subprocess
import sys
import zlib
from concurrent.futures import ThreadPoolExecutor

import collapse_relations
import small_worlds

HERE = os.path.join(collapse_relations.ROOT, 'lean')
NOT_YET = {'primes/primitive_sets', 'numbers/complex', 'numbers/order'}     # tables of weights; complex numbers, which are no numbers 1, 2, 3, ...; places, which are any value that stands for one
ALONE = ['granted/bombieri_vinogradov', 'granted/bombieri_vinogradov_primes']     # granted theorems about numbers that no theory imports yet
BELIEVED = {'Goldbach': "Goldbach's conjecture", 'GoldbachChecked': 'the check of Goldbach up to 4 * 10^18', 'Ladder': 'the check of the gaps between primes up to 10^27',
            'TernaryLarge': 'the theorem on three primes above 10^27', 'Chen': "Chen's three sieves", 'BrunTitchmarsh': 'the theorem of Brun and Titchmarsh', 'FirstModuli': 'the bounds for primes in classes, for moduli up to 1200',
            'BombieriVinogradov': 'the theorem of Bombieri and Vinogradov', 'BombieriVinogradovPrimes': 'the theorem of Bombieri and Vinogradov for the number of primes'}
OPTIONS = ''.join(f'set_option linter.{x} false\n' for x in ('unusedVariables', 'style.nameCheck', 'all')) + 'set_option maxRecDepth 100000\n'
PARTS = 4


def theories(): return [t for t in collapse_relations.theories() if t.split('/')[0] in ('numbers', 'primes', 'mersenne') and t not in NOT_YET] + ALONE


# ------------------------------------------------------------ the laws, as Lean says them
plain = lambda box: re.sub(r'_([0-9a-f]{2})_', lambda m: chr(int(m[1], 16)), box)[2:]
lean_name = lambda law: re.sub(r"[^\w.']", '_', law).replace('.', '__')


class Writer:
    def __init__(self, arity): self.arity = arity               # box: how many wires go in. A second box of that name with another number gets the number too

    def box(self, box, n):
        name = 'b_' + re.sub(r'\W', '_', plain(box))
        return name if self.arity.setdefault(name, n) == n else f'{name}_{n}'

    def term(self, t, top=False):
        if isinstance(t, str): return t.lower()
        out = ' '.join([self.box(t[0], len(t[1]))] + [self.term(x) for x in t[1]])
        return out if top or not t[1] else f'({out})'

    def law(self, f):
        kind = f[0]
        if kind == 'and': return ' ∧ '.join(self.law(x) if x[0] in ('equal', 'holds') else f'({self.law(x)})' for x in f[1]) or 'True'
        if kind == 'iff': return f'(({self.law(f[1])}) ↔ ({self.law(f[2])}))'
        if kind == 'equal': return f'{self.term(f[1], True)} = {self.term(f[2], True)}'
        if kind == 'holds': *given, answer = f[2]; return f'{self.term((f[1], given), True)} = {self.term(answer)}'
        return f"{'∀' if kind == '!' else '∃'} {' '.join(f[1]).lower()} : ℕ+, {self.law(f[2])}"


def used_only(f):
    """without the variables that nobody uses"""
    kind = f[0]
    if kind in '!?':
        names = [v for v in f[1] if re.search(rf"'{v}'", repr(f[2]))]
        return (kind, names, used_only(f[2])) if names else used_only(f[2])
    return ('and', [used_only(x) for x in f[1]]) if kind == 'and' else (kind, *map(used_only, f[1:])) if kind == 'iff' else f


def laws(some):
    """the assumed laws and granted theorems of these theories, without those that Chyp proves: name to formula, name to module, and theory to names"""
    formulas, module, used = {}, {}, {}
    for theory in some:
        home = {n + '_def' * (k == 'def'): part for part, text in collapse_relations.files(theory).items() for k, n in re.findall(r'(?m)^(rule|def) (\S+)', text)}
        used[theory] = []
        for law, f in collapse_relations.problem(theory, one=True)[0].items():
            at = home.get(law, '?')
            if at.endswith('.says') and not law.endswith('_def'): continue
            name = law + "'" * ('<=>' in f)
            if formulas.get(name, f) != f: name += f"'{f.split(']')[0].count(',')}"
            assert formulas.setdefault(name, f) == f, name
            module.setdefault(name, at); used[theory].append(name)
    return formulas, module, {t: list(dict.fromkeys(ns)) for t, ns in used.items()}


# ------------------------------------------------------------ the files
def pieces(file): return [p.split('\n', 1) for p in re.split(r'(?m)^--- ', open(os.path.join(HERE, file), encoding='utf-8').read())[1:]]


def boxes(formulas, writer):
    """each box: by hand, or from its definition in Chyp, or a number written out, or one that the laws ask nothing of. In an order where each one comes after those it uses"""
    meaning = {name: text.rstrip() for name, text in pieces('boxes.txt')}
    for name, given in re.findall(r'(?m)^(?:noncomputable )?def (b_\w+)(.*?) :', '\n'.join(meaning.values())):
        writer.arity[name] = len(re.findall(r'\w+', re.sub(r':[^)]*', '', given)))
    said = {n: writer.law(f) for n, f in formulas.items()}
    for name in sorted({b for s in said.values() for b in re.findall(r'\bb_n_\d+', s)} - set(meaning)): meaning[name] = f'noncomputable def {name} : ℕ+ := int {name[4:]}'
    defined = []
    for n, f in formulas.items():
        inside = f[2] if f[0] == '!' else f
        if not re.search(r"_(def|is)('\d+)?$", n) or inside[0] != 'equal' or not all(isinstance(x, str) for x in inside[1][1]): continue
        name, given = writer.box(inside[1][0], len(inside[1][1])), ' '.join(inside[1][1]).lower()
        if name in meaning: continue
        meaning[name] = f"noncomputable def {name}{f' ({given} : ℕ+)' if given else ''} : ℕ+ := {writer.term(inside[2], True)}"; defined.append(n)
    for name in {b: 1 for s in said.values() for b in re.findall(r'\bb_\w+', s)}:
        if name not in meaning:
            meaning[name] = f"/-- the laws ask nothing more of it -/\nopaque {name} : {'ℕ+ → ' * writer.arity.get(name, writer.arity.get(name.rsplit('_', 1)[0], 0))}ℕ+"
    order, home = {}, {n: piece for piece, text in meaning.items() for n in re.findall(r'(?m)^(?:noncomputable )?(?:def|inductive|opaque) (\w+)', text)}

    def put(name, above=()):
        if name in order: return
        assert name not in above, (name, above)
        for other in sorted(set(re.findall(r'\b\w+\b', meaning[name])) & set(home)):
            if (other := home[other]) != name: put(other, above + (name,))
        order[name] = 1
    for name in ['Fn', *meaning]: put(name)
    return [meaning[n] for n in order], said, defined


def write(out, some):
    formulas, module, used = laws(some)
    formulas = {n: used_only(small_worlds.parse(f)) for n, f in formulas.items()}
    meaning, said, defined = boxes(formulas, Writer({}))
    by_hand, believed = {}, {}
    for names, proof in pieces('proofs.txt'):
        for n in (names := names.split()):
            if n not in BELIEVED: by_hand[n] = proof.rstrip(); believed[n] = next((x for x in names if x in BELIEVED), None)
    parts = collections.defaultdict(list)
    for law in said:
        n = lean_name(law); head = f'theorem {n} : Law.{n} := by\n  unfold Law.{n}'
        numbers = '(apply int.symm.injective; simp only [' + ''.join(c + ', ' for c in dict.fromkeys(re.findall(r'b_n_\d+', said[law]))) + '{}, int_symm]; norm_num [powZ]; done)'
        if law in defined: parts['Theories'].append(f'{head}; intros; rfl'); continue
        if n in by_hand:
            parts["Hand2" if "'" in n else 'Hand'].append(head.replace(' :', f' (h : {believed[n]}) :', 1) * bool(believed[n]) or head); parts["Hand2" if "'" in n else 'Hand'][-1] += '\n' + by_hand[n]; continue
        if re.search(r"_def('\d+)?$", law) and '↔' not in said[law] and module[law] != 'numbers.sizes.given': how = 'rfl'
        elif '↔' in said[law] and module[law] != 'granted.function_of_choice':
            how = f'try simp only [↓existsAndEq, and_true, true_and]\n  refine iff_of_eq (congrArg (· = _) ?_)\n  first | sums | (into_ints; ring1) | (simp only [gcd_eq, plus_eq, product_eq, power_eq, one_eq]; exact PNat.eq (by simp [PNat.gcd_coe])) | {numbers.format("b_pow")} | grind'
        elif module[law] == 'granted.real_numbers': how = 'reals'
        elif module[law] == 'granted.polynomials': how = 'sums'
        elif module[law] == 'granted.if_then_else': how = 'first | choices | (simp only [when_eq, choice_eq, alike_eq]; grind)'
        elif module[law].endswith('.copies') or module[law] == 'granted.function_of_choice': how = 'first | (simp only [when_eq]; grind) | choices | grind'
        elif module[law].startswith('mersenne') or module[law] == 'numbers.sizes.given':
            how = f'first | exact ⟨rfl, rfl⟩ | rfl | trivial | {numbers.format("b_add, b_mul, b_sub, b_mod, b_lt, b_pow")}'
        else: how = 'first | sums | (ints; done) | choices | (simp only [when_eq]; grind)'
        parts[f"Auto{zlib.crc32(n.split(chr(39))[0].encode()) % PARTS}"].append(f'{head}; intros; {how}')
    texts = {'Boxes': ''.join(f'import Mathlib.{m}\n' for m in ('Tactic', 'NumberTheory.Primorial', 'Data.Nat.Totient', 'Data.ZMod.Basic', 'NumberTheory.Divisors', 'NumberTheory.ArithmeticFunction.VonMangoldt', 'Data.Int.Bitwise', 'Analysis.SpecialFunctions.Log.Basic', 'Algebra.Order.Floor.Semiring', 'Topology.MetricSpace.Basic', 'Data.Finset.SymmDiff'))
             + OPTIONS + '/-! what each box means -/\nnamespace Numbers\n' + '\n'.join(meaning) + '\nend Numbers\n',
             'Laws': f'import Boxes\n{OPTIONS}/-! what each law says -/\nnamespace Numbers.Law\n' + '\n'.join(f'def {lean_name(n)} : Prop := {s}' for n, s in said.items()) + '\nend Numbers.Law\n',
             **{name.capitalize(): open(os.path.join(HERE, name + '.txt'), encoding='utf-8').read() for name in ('base', 'mertens')}}
    top = lambda *over: ''.join(f'import {m}\n' for m in over) + OPTIONS + 'namespace Numbers.Holds\nopen Nat Numbers\n'
    for name in ['Hand', 'Hand2'] + [f'Auto{k}' for k in range(PARTS)]:
        texts[name] = top(*{'Hand2': ['Hand']}.get(name, ['Base'])) + '\n'.join(parts[name]) + '\nend Numbers.Holds\n'
    last = [top('Hand2', *(f'Auto{k}' for k in range(PARTS))) + '\n'.join(parts['Theories']) + '\nend Numbers.Holds\nnamespace Numbers.Theory']
    rests = {}
    for theory, names in used.items():
        on = rests[theory] = [x for x in BELIEVED if x in {believed.get(lean_name(n)) for n in names}]
        name, ns = theory.replace('/', '_'), [lean_name(n) for n in names]
        last.append(f"theorem {name}{''.join(f' (h{x} : {x})' for x in on)} :\n    " + ' ∧\n    '.join(f'Law.{n}' for n in ns) + ' :=\n  ⟨'
                    + ', '.join(f'Holds.{n}' + (f' h{believed[n]}' if believed.get(n) else '') for n in ns) + f'⟩\n#print axioms {name}')
    texts['Theories'] = '\n'.join(last) + '\n/-- and "all are the same" is false -/\ntheorem not_all_same : ¬ ∀ x y : ℕ+, x = y := fun h => absurd (h 1 2) (by decide)\nend Numbers.Theory\n'
    for name, text in texts.items() if out else ():
        with open(os.path.join(out, name + '.lean'), 'w', encoding='utf-8') as file: file.write(text)
    names = {t: sorted(lean_name(n) + ' : ' + said[n] for n in ns) for t, ns in used.items()}
    return {t: (len(ns), hashlib.sha256('\n'.join(ns).encode()).hexdigest()[:16], rests[t]) for t, ns in names.items()}


def checked(): return dict(line.split(': ', 1) for line in open(os.path.join(HERE, 'checked.txt'), encoding='utf-8').read().splitlines() if not line.startswith('#'))


def line(n, mark, on): return f"{n} laws, {mark}" + f", if {' and '.join(BELIEVED[x] for x in on)} {'holds' if len(on) == 1 else 'hold'}" * bool(on)


# ------------------------------------------------------------ Lean
def check(out):
    """Lean's errors, and the axioms that each theory rests on"""
    def one(name):
        env = dict(os.environ, LEAN_PATH=os.path.abspath(out) + ':' + os.environ.get('LEAN_PATH', ''))
        r = subprocess.run(['lean', '-o', name + '.olean', name + '.lean'], cwd=out, env=env, capture_output=True, text=True)
        return r.stdout + r.stderr + f'{name}: error, Lean stopped with {r.returncode}' * (r.returncode != 0 and 'error' not in r.stdout + r.stderr)
    said = ''
    for stage in ['Boxes', 'Mertens'], ['Laws'], ['Base'], ['Hand'] + [f'Auto{k}' for k in range(PARTS)], ['Hand2'], ['Theories']:
        with ThreadPoolExecutor(PARTS) as pool: said = ''.join(pool.map(one, stage))
        errors = re.findall(r'(?m)^.*\berror\b.*(?:\n(?!\S+\.lean:).*){0,6}', said)
        if errors: return errors, {}
    return [], {t.replace('_', '/', 1): set(re.findall(r'[\w.]+', a)) for t, a in re.findall(r"'Numbers\.Theory\.(\w+)' depends on axioms: \[([^\]]*)\]", said)}


if __name__ == '__main__':
    what, out, *more = sys.argv[1:]
    os.makedirs(out, exist_ok=True)
    found = write(out, theories())
    if what == 'check':
        errors, axioms = check(out)
        for e in errors[:20]: print(e)
        strange = {t: a for t in found if (a := axioms.get(t, {'nothing was said'})) - {'propext', 'Classical.choice', 'Quot.sound'}}
        if errors or strange: sys.exit(f'{len(errors)} errors; {strange}')
        if more == ['note']:
            with open(os.path.join(HERE, 'checked.txt'), 'w', encoding='utf-8') as file:
                file.write('# what Lean has checked: theory, how many laws and granted theorems, and a hash of what they say. Written by tools/in_lean.py\n' + ''.join(f'{t}: {line(*found[t])}\n' for t in sorted(found)))
    for t in sorted(found): print(f'{t}: {line(*found[t])}')
