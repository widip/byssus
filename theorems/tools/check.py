"""Check the library: every theorem that says.chyp states is proved, from what given.chyp assumes and nothing else.

    pip install lark
    git clone https://github.com/akissinger/chyp /tmp/chyp
    PYTHONPATH=/tmp/chyp python tools/check.py               # everything
    PYTHONPATH=/tmp/chyp python tools/check.py sets.russell --rules   # one theory, and what it assumes

Chyp, which we didn't write, judges every step. A theory is a folder with three files:

    given.chyp   boxes, definitions, and rules: what is assumed. To be read by people.
    says.chyp    the theorems, written as rules, without proofs. To be read by people, and imported by other theories.
    proof.chyp   the proofs, as long as they need to be. Nobody has to read this file. It may import given.chyp and what other theories say.

A known theorem that is not proved here stands in granted/, with what it says, where it comes from, and its kind: proved elsewhere, or only believed.
A theory uses it through its given.chyp. The verdict names each one that a theorem rests on.

This script reads files and never trusts proof.chyp. It refuses a proof file that assumes something, that changes what a name means, that
proves something else than says.chyp states, or that goes round in a circle with other theories.
"""
import argparse
import hashlib
import multiprocessing
import os
import re
import subprocess
import sys
import time

try:
    import lark
    from chyp import parser, checker       # parser first: chyp's modules import each other
except ImportError as e:
    sys.exit(f'{e}. This needs `pip install lark`, and the folder of Chyp in PYTHONPATH')
from chyp.matcher import find_iso
from chyp.parts import Part, ProofStepPart, TheoremPart

sys.setrecursionlimit(100_000)
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROOFS = ('rewrite', 'theorem')
TACTICS = ('rule', 'simp', 'refl')
RULE_NAME = re.compile(r'-?\s*([a-zA-Z_][\.a-zA-Z0-9_]*)')               # in an input of a tactic, as Chyp reads it: what comes after the name doesn't count
KINDS = ('proved', 'believed')      # of a granted theorem: somebody has proved it, or most who know the field believe it
CHUNK = 60_000              # characters of proof that one process judges at a time


class Wrong(Exception):
    pass


def mark(tree):
    """a short mark of a parsed statement: equal for the same statement, whatever its spaces and comments. The tree itself needs 60 times the
    file's memory. And the names in the statement"""
    out, names, todo = [], set(), [tree]
    while todo:
        t = todo.pop()
        if isinstance(t, lark.Tree):
            out.append(f'({t.data!s} {len(t.children)}')
            todo += reversed(t.children)
        else:
            out.append(repr(None if t is None else str(t)))
            if t is not None:
                names.add(sys.intern(str(t)))
    return hashlib.sha256('\n'.join(out).encode()).digest(), names


class Statement:
    """One statement of a file: its kind, its name, its text, what stands on both sides, and the rules that its proof names."""

    def __init__(self, tree, text, path):
        proof = None
        if tree.data == 'theorem_statement':
            tree, proof = tree.children[0], tree
        self.kind = {'def_statement': 'def', 'import_statement': 'import'}.get(str(tree.data), str(tree.data))
        self.where = f'{path}:{tree.meta.line}'
        self.path = path
        whole = proof or tree
        self.text = text[whole.meta.start_pos:whole.meta.end_pos]
        self.name, self.sides, self.uses = '', (), set()
        self.same, self.names = mark(tree)
        for bad in whole.iter_subtrees():
            if bad.data == 'le' or bad.data == 'eq' and '<' in str(bad):
                raise Wrong(f'{self.where}: only equations are allowed here, not <=')
        cut = lambda t: text[t.meta.start_pos:t.meta.end_pos]
        if self.kind == 'import':
            if any(c is not None for c in tree.children[1:]):
                raise Wrong(f'{self.where}: only plain imports are allowed')
            self.name = str(tree.children[0].children[0])
        elif self.kind == 'rewrite':
            if tree.children[0] is not None:
                raise Wrong(f'{self.where}: a rewrite with - in front of its name is not allowed')
            self.name = str(tree.children[1].children[0])
            parts = tree.children[3:]
            holes = [p.children[1].children for p in parts]
            if not parts or any(not h or not hasattr(h[0], 'meta') or h[0].data in ('LHS', 'RHS') for h in holes):
                raise Wrong(f'{self.where}: every line of {self.name} has to be a diagram')
            self.sides = cut(tree.children[2]), cut(holes[-1][0])
        elif self.kind == 'theorem':
            self.name = str(tree.children[0].children[0])
            a, _, b = tree.children[1].children
            self.sides = cut(a), cut(b)
        elif self.kind == 'rule':
            self.name = str(tree.children[0].children[0])
            self.sides = cut(tree.children[1]), cut(tree.children[3])
        elif self.kind in ('gen', 'let', 'def'):
            self.name = str(tree.children[0].children[0])
        else:
            raise Wrong(f'{self.where}: `{self.kind}` is not allowed')
        if self.kind in PROOFS:
            for t in whole.find_data('tactic'):
                names = [str(c) for c in t.children if isinstance(c, lark.Token) and c.type in ('IDENT', 'TACTIC_ARG')]
                called = any(isinstance(c, lark.Token) and c.type == 'LPAREN' for c in t.children)
                if called and names[0] not in TACTICS:
                    raise Wrong(f'{self.where}: the tactic {names[0]} is not known here')
                self.uses |= {m[1] for n in (names[1:] if called else names) if (m := RULE_NAME.match(n))}

    def as_rule(self):
        return f'rule {self.name} : {self.sides[0]} = {self.sides[1]}'


class Library:
    def __init__(self, root):
        self.root, self.files, self.state = root, {}, {}

    def path(self, module):
        return os.path.join(self.root, *module.split('.')) + '.chyp'

    def read(self, module):
        if module not in self.files:
            path = self.path(module)
            shown = os.path.relpath(path, self.root)
            try:
                with open(path) as f:
                    text = f.read()
                self.files[module] = [Statement(s, text, shown) for s in parser.GRAMMAR.parse(text).children]
            except (OSError, lark.exceptions.LarkError) as e:
                raise Wrong(f'{shown}: {str(e).splitlines()[0]}')
        return self.files[module]

    def reached(self, module, seen=None):
        """the module and what it imports, what comes first in front"""
        seen = {} if seen is None else seen
        if module not in seen:
            seen[module] = None
            for s in self.read(module):
                if s.kind == 'import':
                    self.reached(s.name, seen)
            seen[module] = seen.pop(module)
        return list(seen)

    def granted(self, module):
        """what stands above the rules of a file in granted/: Theorem, Says, Here, Source, Formal (if there is a formal proof),
        Checked (where the statement was read, and what nobody has read), Kind"""
        self.read(module)
        out, last, path = {}, None, os.path.relpath(self.path(module), self.root)
        with open(self.path(module)) as f:
            for line in f:
                if not line.startswith('#'):
                    break
                if m := re.match(r'# ([A-Z][a-z]+): (\S.*)', line):
                    last = m[1]
                    if last in out:
                        raise Wrong(f'{path}: one theorem for each file, and {last} is there twice')
                    out[last] = m[2].strip()
                elif last:
                    out[last] += ' ' + line[1:].strip()
        for k in ('Theorem', 'Says', 'Here', 'Source', 'Checked', 'Kind'):
            if k not in out:
                raise Wrong(f'{path}: a granted theorem needs a line "# {k}: ..." at the top')
        if out['Kind'] not in KINDS:
            raise Wrong(f'{path}: the kind is {" or ".join(KINDS)}, not {out["Kind"]}')
        return out

    def theories(self):
        out = []
        for folder, inside, files in os.walk(self.root):
            inside.sort()
            if 'says.chyp' in files:
                out.append(os.path.relpath(folder, self.root).replace(os.sep, '.'))
        return sorted(out)


def one_meaning(statements):
    """A name has one meaning in all files that are read together. Chyp keeps the first and goes on; here a second one is an error."""
    seen = {}
    for s in statements:
        if s.kind == 'import':
            continue
        keys = {'gen': ['box'], 'let': ['term', 'box'], 'def': ['term', 'rule'], 'rule': ['rule']}.get(s.kind, ['rule'])
        for k in keys:
            key = k, s.name + ('_def' if k == 'rule' and s.kind == 'def' else '')
            before = seen.setdefault(key, s)
            if before.same != s.same:
                raise Wrong(f'{s.where}: {key[1]} is something else in {before.where}')
    # a definition of a box that was there before may be recursive, so it says something about that box
    boxes, recursive = set(), set()
    for s in statements:
        if s.kind == 'gen':
            boxes.add(s.name)
        elif s.kind == 'def' and s.name in boxes:
            recursive.add(s.name)
    lets = {s.name for s in statements if s.kind == 'let'}
    both = lets & (boxes | {s.name for s in statements if s.kind == 'def'})
    if both:
        raise Wrong(f'{min(both)} is a box and also an abbreviation')
    return recursive


class Around:
    """What stands before some statements. Chyp needs a second for every 40 rules that it reads, so a piece gets only what it names."""

    def __init__(self, statements):
        self.statements, self.terms, self.rules, self.boxes = [s for s in statements if s.kind != 'import'], {}, {}, set()
        for i, s in enumerate(self.statements):
            if s.kind == 'gen':
                self.boxes.add(s.name)
            if s.kind in ('gen', 'let', 'def'):
                self.terms.setdefault(s.name, []).append(i)
            if s.kind in ('def', 'rule'):
                self.rules.setdefault(s.name + '_def' * (s.kind == 'def'), i)

    def named(self, statements):
        """the statements that these name, and what those name, in the order of the files"""
        want, todo = set(), list(statements)

        def add(i):
            if i not in want:
                want.add(i)
                todo.append(self.statements[i])
        while todo:
            s = todo.pop()
            for n in s.names:
                for i in self.terms.get(n, ()):
                    if n not in self.boxes or self.statements[i].kind == 'gen':       # what a box is matters only to a step by its _def
                        add(i)
            for u in s.uses:
                if u in self.rules:
                    add(self.rules[u])
                    if u.endswith('_def'):
                        for i in self.terms[u[:-len('_def')]]:
                            add(i)
        return [self.statements[i].text for i in sorted(want)]


def look(library, name):
    """Everything about a theory that can be seen without judging steps. Gives the work for Chyp."""
    given, says, proof = f'{name}.given', f'{name}.says', f'{name}.proof'
    for m in library.reached(given):
        if m.split('.')[-1] in ('says', 'proof'):
            raise Wrong(f'{name}/given.chyp must not import {m}')
        if m.startswith('granted.'):
            library.granted(m)
        for s in library.read(m):
            if s.kind in PROOFS:
                raise Wrong(f'{s.where}: a proof does not belong in what is given')
            if s.kind == 'rule' and s.name.endswith('_def'):
                raise Wrong(f'{s.where}: names of rules must not end in _def, which is for definitions')
    for s in library.read(says):
        if s.kind not in ('import', 'rule') or s.kind == 'import' and s.name != given:
            raise Wrong(f'{s.where}: says.chyp may import {given} and state rules, nothing else')
    others = []
    for s in library.read(proof):
        if s.kind == 'rule':
            raise Wrong(f'{s.where}: {s.name} is assumed. A proof file must not assume anything')
        if s.kind == 'import' and s.name != given:
            if s.name.split('.')[-1] != 'says' or s.name == says:
                raise Wrong(f'{s.where}: a proof may import {given} and what other theories say, not {s.name}')
            others.append(s.name[:-len('.says')])
    known = [s for m in library.reached(given) for s in library.read(m)]
    around = [s for m in library.reached(proof)[:-1] for s in library.read(m)]
    mine = library.read(proof)
    one_meaning([*known, *library.read(says)])
    recursive = one_meaning([*around, *mine]) - one_meaning(around)
    if recursive:
        raise Wrong(f'{name}/proof.chyp: the definition of {min(recursive)} may be recursive, which is an assumption: it belongs in given.chyp')
    boxes = {s.name for s in around if s.kind == 'gen'}
    proved = {s.name: s for s in mine if s.kind in PROOFS}
    taken = {s.name for s in around if s.kind == 'rule'} & set(proved)
    if taken:
        raise Wrong(f'{proved[min(taken)].where}: {min(taken)} is already a rule')
    goals = [s for s in library.read(says) if s.kind == 'rule']
    if not goals:
        raise Wrong(f'{name}/says.chyp states nothing')
    for g in goals:
        if g.name not in proved:
            raise Wrong(f'{g.where}: {g.name} has no proof')
    # the work, in pieces: a piece proves some theorems, and takes the earlier ones that they name as rules
    before, front = Around(around), Around(known)
    pieces, size, now = [], 0, []
    for s in mine:
        if s.kind in PROOFS:
            now.append(s.name)
            size += len(s.text)
            if size > CHUNK:
                pieces.append(now)
                size, now = 0, []
    if now:
        pieces.append(now)
    work = []
    for names in pieces:
        inside = set(names)
        used = set().union(*(proved[n].uses for n in names))
        lines, here, last = [], [], names[-1]
        for s in mine:
            if s.kind not in PROOFS or s.name in inside:
                if s.kind != 'import':
                    lines.append(s.text)
                    here.append(s)
            elif s.name in used:
                lines.append(s.as_rule())
                here.append(s)
            if s.name == last and s.kind in PROOFS:
                break
        # simp without +nodefs tries every definition there is, so then all of them have to be there
        whole = any(s.name in inside and re.search(r'simp(?!\(\s*\+nodefs)', s.text) for s in here)
        asked = [g for g in goals if g.name in inside]
        lines = ([s.text for s in before.statements] if whole else before.named(here)) + lines
        work.append((name, library.root, '\n'.join(lines) + '\n', names, [g.as_rule() for g in asked], front.named(asked)))
    return dict(name=name, goals=goals, proved=proved, others=others, work=work, steps=sum(s.text.count(' by ') for s in proved.values()),
                size=os.path.getsize(library.path(proof)))


def judge(job):
    """Chyp's verdict on one piece, and whether it proves the statements of says.chyp"""
    name, root, text, names, goals, front = job
    started = time.time()
    try:
        state = parser.parse(text, os.path.join(root, 'piece.chyp'))
        wrong = [f'{name}: {m}' for _, _, m in state.errors if not m.endswith('already defined.')]
        checker.check(state)
        wrong += [f'{name}: {m}' for _, _, m in state.errors if not m.endswith('already defined.') and f'{name}: {m}' not in wrong]
        parts = [p for p in state.parts if isinstance(p, (ProofStepPart, TheoremPart))]
        for p in parts:
            if p.status != Part.VALID:
                wrong.append(f'{name}: a step of {getattr(p, "name", "a proof")} does not hold: {text.splitlines()[p.line - 1].strip()[:100]}')
        if not parts:
            wrong.append(f'{name}: nothing was judged')
        asked = parser.parse('\n'.join([*front, *goals]) + '\n', os.path.join(root, 'piece.chyp'))
        for g in goals:
            n = g.split()[1]
            a, b = asked.rules.get(n), state.rules.get(n)
            if not (a and b and find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs)):
                wrong.append(f'{name}: what is proved as {n} is not what says.chyp states')
        return wrong, len(parts), time.time() - started
    except Exception as e:                                         # Chyp stops on some wrong files
        return [f'{name}: Chyp stops: {type(e).__name__}: {e}'], 0, time.time() - started


def trusted(seen, library, name):
    """for each theorem of the theory, the rules that it rests on, also through other theories"""
    t = seen[name]
    if 'trust' not in t:
        rules = {s.name: s for m in library.reached(f'{name}.proof')[:-1] for s in library.read(m) if s.kind == 'rule'}
        told = {g.name: seen[o]['trust'][g.name] for o in t['others'] if trusted(seen, library, o) is not None for g in seen[o]['goals']}
        out = {}
        for n, s in t['proved'].items():                          # in order: a proof can only use earlier ones
            out[n] = set()
            for u in s.uses:
                out[n] |= out[u] if u in out else told[u] if u in told else {(rules[u].where, u)} if u in rules else set()
        t['trust'] = out
    return t['trust']


def outside(library, rests):
    """the granted theorems among these rules: file -> what it says about itself"""
    files = {where.rsplit(':', 1)[0] for where, _ in rests if where.startswith('granted' + os.sep)}
    return {f: library.granted(f.removesuffix('.chyp').replace(os.sep, '.')) for f in sorted(files)}


def main():
    args = argparse.ArgumentParser(description='Check that every theorem of the library is proved, with Chyp.')
    args.add_argument('theories', nargs='*')
    args.add_argument('--rules', action='store_true', help='print what each theory assumes')
    args.add_argument('--root', default=ROOT)
    args.add_argument('--jobs', type=int, default=os.cpu_count())
    args = args.parse_args()
    library = Library(os.path.abspath(args.root))
    source = os.path.dirname(os.path.dirname(os.path.abspath(parser.__file__)))
    commit = subprocess.run(['git', '-C', source, 'log', '-1', '--format=%H'], capture_output=True, text=True).stdout.strip()
    print(f'Chyp from {source}, commit {commit or "unknown"}', flush=True)
    seen, wrong, order = {}, {}, []

    def visit(name, path=()):
        if name in path:
            raise Wrong(f'theories that rest on each other: {" -> ".join([*path, name])}')
        if name in seen or name in wrong:
            return
        try:
            t = look(library, name)
            for o in t['others']:
                visit(o, (*path, name))
                if o in wrong:
                    raise Wrong(f'{name} uses {o}, which does not hold')
            seen[name] = t
            order.append(name)
        except Wrong as e:
            wrong[name] = [str(e)]
            order.append(name)
    for name in args.theories or library.theories():
        visit(name.strip('/').replace('/', '.'))
    jobs = sorted((w for t in seen.values() for w in t['work']), key=lambda w: -len(w[2]))
    started = time.time()
    with multiprocessing.Pool(args.jobs, maxtasksperchild=8) as pool:
        for job, (bad, _, _) in zip(jobs, pool.imap(judge, jobs)):
            if bad:
                wrong.setdefault(job[0], []).extend(bad)
    count = steps = size = 0
    used = {}
    for name in order:                                             # what comes first in front, so what rests on a wrong theory is wrong
        if name in seen and any(o in wrong for o in seen[name]['others']):
            wrong.setdefault(name, []).append(f'{name}: it uses a theory that does not hold')
        if name in wrong:
            print(f'FAIL {name}')
            for w in wrong[name][:10]:
                print(f'     {w}')
            continue
        t = seen[name]
        trust = trusted(seen, library, name)
        rests = set().union(*(trust[g.name] for g in t['goals']))
        count, steps, size = count + len(t['goals']), steps + t['steps'], size + t['size']
        uses = f', uses {", ".join(sorted(set(t["others"])))}' if t['others'] else ''
        print(f'ok   {name}: {len(t["goals"])} theorems, {t["steps"]:,} steps, {len(rests)} rules on trust{uses}')
        for f, x in outside(library, rests).items():
            used[f] = x
            who = [g.name for g in t['goals'] if any(w.startswith(f + ':') for w, _ in trust[g.name])]
            print(f'       {len(who)} rest on a theorem that is {"proved elsewhere" if x["Kind"] == "proved" else "ONLY BELIEVED"}: {x["Theorem"]} ({f})')
            if args.rules:
                print(f'         source: {x["Source"]}')
                print(f'         used by: {", ".join(who)}')
        if args.rules:
            for where, n in sorted(rests):
                print(f'       {where}: {n}')
    print(f'{len(order) - len(wrong)} of {len(order)} theories hold: {count} theorems, {steps:,} steps, {size / 1e6:.1f} MB of proofs that nobody '
          f'has to read, {time.time() - started:.0f} s')
    if used:
        believed = sum(x['Kind'] == 'believed' for x in used.values())
        print(f'{len(used)} granted theorems used, {believed or "none"} of them only believed')
    return 1 if wrong else 0


if __name__ == '__main__':
    sys.exit(main())
