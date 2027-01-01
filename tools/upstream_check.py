"""Check proofs with Chyp, by Aleks Kissinger, and not with byssus's checker, which is a copy of Chyp's.

    pip install lark
    git clone https://github.com/akissinger/chyp /tmp/chyp
    PYTHONPATH=/tmp/chyp python tools/upstream_check.py examples/basics/power5_proof.chyp

Nothing of byssus is imported or needs to be installed. Chyp judges every step. This script adds what Chyp
leaves to its reader, because Chyp only checks the file that it is given:

- the files that a proof imports have proofs too, and Chyp uses them without looking. They are checked as well;
- Chyp reads a file again for each import and says that its names are "already defined". That is harmless when it
  is the same statement again. Two different statements with one name are an error here. This script lets Chyp read
  each file once and hands the result to all that import it: a minute or two instead of half an hour for a large proof.
  `--every-import` leaves the reading to Chyp too;
- the proof about X.chyp has to be about the definitions that are in X.chyp;
- the rules that a proof takes on trust are counted, and `--rules` prints them. They are for you to judge.
"""
import argparse
import functools
import multiprocessing
import os
import re
import subprocess
import sys
import time

try:
    import lark
    from chyp import parser, checker      # parser first: chyp's modules import each other
except ImportError as e:
    sys.exit(f'{e}. This needs `pip install lark`, and the folder of Chyp in PYTHONPATH: see the first lines of {sys.argv[0]}')
from chyp.matcher import find_iso
from chyp.parts import ApplyTacticPart, Part, ProofStepPart, RewritePart, TheoremPart
from chyp.state import module_filename

sys.setrecursionlimit(100_000)
RULE_NAME = re.compile(r'-?\s*([a-zA-Z_][\.a-zA-Z0-9_]*)')                 # in an input of a tactic, as Chyp reads it: what comes after the name doesn't count
trees, results = {}, {}
chyp_parse = parser.parse


class Wrong(Exception):
    pass


def read(path):
    """The statements of a file, as Chyp's own grammar reads them."""
    if path not in trees:
        try:
            with open(path) as f:
                text = f.read()
            trees[path] = text, parser.GRAMMAR.parse(text).children
        except (OSError, lark.exceptions.LarkError) as e:
            raise Wrong(f'{path}: {str(e).splitlines()[0]}')
    return trees[path]


@functools.cache
def reached(path, root):
    """The file and all that it imports. Chyp looks for imports from the folder of the first file."""
    seen, todo = {}, [path]
    while todo:
        here = todo.pop()
        if os.path.realpath(here) in seen:
            continue
        seen[os.path.realpath(here)] = here
        for s in read(here)[1]:
            if s.data == 'import_statement':
                if any(c is not None for c in s.children[1:]):
                    raise Wrong(f'{here}:{s.meta.line}: only plain imports are understood here')
                todo.append(module_filename(str(s.children[0].children[0]), os.path.join(root, 'x')))
    return list(seen.values())


def result(path, root):
    """What Chyp knows after reading only this file and what it imports: a State. It is None while the file is being read."""
    key = os.path.realpath(path), tuple(sorted(map(os.path.realpath, reached(path, root))))
    if key not in results:
        results[key] = None
        try:
            results[key] = chyp_parse(read(path)[0], os.path.join(root, os.path.basename(path)))
        finally:
            if results[key] is None:
                del results[key]
    return results[key]


def parse_once(code='', file_name='', namespace='', parent=None):
    """Stands for Chyp's `parse`, which reads an imported file into `parent`. As there, the first of two things with one name stays."""
    if parent is None or namespace:
        return chyp_parse(code, file_name, namespace, parent)
    known = result(file_name, os.path.dirname(parent.file_name))
    if known is None:
        raise Wrong(f'{file_name}: the imports go in a circle')
    for name, graph in known.graphs.items():
        if not same(parent.graphs.setdefault(name, graph), graph):
            parent.errors.append((file_name, -1, f'{name} is something else in another import'))
    for name, rule in known.rules.items():
        if name not in parent.rules:
            parent.rules[name] = rule
            parent.rule_sequence[name] = parent.sequence + known.rule_sequence[name]
        elif parent.rules[name] is not rule and not (same(parent.rules[name].lhs, rule.lhs) and same(parent.rules[name].rhs, rule.rhs)):
            parent.errors.append((file_name, -1, f'{name} says something else in another import'))
    parent.sequence += known.sequence
    parent.errors += [e for e in known.errors if not e[2].endswith('already defined.') and e not in parent.errors]
    return parent


def same(a, b):
    return a is b or bool(find_iso(a, b))


def declared(path):
    """(kind, name, statement, proof) of each statement that gives a name."""
    for s in read(path)[1]:
        proof = None
        if s.data == 'theorem_statement':
            s, proof = s.children
        if s.data in ('gen', 'let', 'def_statement', 'rule', 'theorem'):
            yield str(s.data), str(s.children[0].children[0]), s, proof
        elif s.data == 'rewrite':
            yield 'rewrite', str(s.children[1].children[0]), s, s


def stated(s):
    """What a statement says, without how it is proved. Two theorems with one name may have two proofs, and each proof is checked."""
    if s.data in ('rule', 'theorem'):
        a, sign, b = s.children[1:] if s.data == 'rule' else s.children[1].children
        return a, sign.data, b
    if s.data == 'rewrite':
        converse, _, a, *parts = s.children
        if not converse and parts and all(p.children[0].data == 'eq' for p in parts):
            return a, 'eq', parts[-1].children[1].children[0]
    return s


def drawn_alike(one, other, paths, root):
    """The same diagrams, written in another way? Chyp reads both statements, after all that the files declare and define."""
    said = [stated(s) for s, _ in (one, other)]
    if any(x is s or x[1] != 'eq' for x, (s, _) in zip(said, (one, other))):
        return False

    def words(tree, path):
        return read(path)[0][tree.meta.start_pos:tree.meta.end_pos]
    lines, seen = [], set()

    def visit(path):            # what a file imports comes first
        if os.path.realpath(path) not in seen:
            seen.add(os.path.realpath(path))
            for s in read(path)[1]:
                if s.data == 'import_statement':
                    visit(module_filename(str(s.children[0].children[0]), os.path.join(root, 'x')))
                elif s.data in ('gen', 'let', 'def_statement'):
                    lines.append(words(s, path))
    for path in paths:
        visit(path)
    lines += [f'rule upstream.check.{i} : {words(a, path)} = {words(b, path)}' for i, ((a, _, b), (_, path)) in enumerate(zip(said, (one, other)))]
    rules = parser.parse('\n'.join(lines) + '\n', 'here.chyp').rules
    a, b = (rules.get(f'upstream.check.{i}') for i in (0, 1))
    return bool(a and b and find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs))


def conflicts(paths, root):
    """Chyp keeps the first of two statements with one name. So they have to say the same."""
    terms, rules = {}, {}
    for path in paths:
        for kind, name, s, _ in declared(path):
            places = [] if kind == 'gen' else [(terms, name)] if kind == 'let' else [(rules, name)]
            if kind == 'def_statement':
                places = [(terms, name), (rules, name + '_def')]
            for table, key in places:
                before = table.setdefault(key, (s, path))
                if stated(before[0]) != stated(s) and not drawn_alike(before, (s, path), paths, root):
                    yield f'{path}:{s.meta.line}: {key} is something else in {before[1]}:{before[0].meta.line}'


def judge(job):
    """Chyp's verdict on one file. `root` is the folder where its imports are looked for."""
    path, root, program, every = job
    started = time.time()
    try:
        state = parser.parse(read(path)[0], os.path.join(root, os.path.basename(path))) if every else result(path, root)
        checker.check(state)
        steps = [p for p in state.parts if isinstance(p, (ProofStepPart, TheoremPart))]
        wrong = [f'{path}:{line}: {message}' for _, line, message in state.errors if not message.endswith('already defined.')]
        wrong += [f'{path}:{p.line}: this step does not hold' for p in steps if p.status != Part.VALID]
        if not steps:
            wrong.append(f'{path}: there is no proof in it')
        if program:
            wrong += differences(state, program, root)
        used = {}
        for p in steps:
            if isinstance(p, (RewritePart, ApplyTacticPart)):
                names = [m[1] for a in p.tactic_args if (m := RULE_NAME.match(a))]
                if p.tactic == 'simp' and '+nodefs' not in p.tactic_args:
                    names += [r for r in state.rules if r.endswith('_def')]
                used.setdefault(p.sequence, set()).update(names)
        return len(steps), sorted(set().union(*used.values())) if used else [], wrong, time.time() - started
    except Exception as e:          # Chyp stops on some wrong files
        return 0, [], [f'{path}: Chyp stops: {type(e).__name__}: {e}'], time.time() - started


def differences(state, program, root):
    """The definitions in X.chyp that are not those of X_proof.chyp."""
    proved = {p.name: p.formula for p in state.parts if isinstance(p, TheoremPart)}
    other = parser.parse(read(program)[0], os.path.join(root, os.path.basename(program)))
    for kind, name, s, _ in declared(program):
        if kind == 'def_statement':
            a = other.rules.get(name + '_def')
            b = proved.get(name + '_def') or state.rules.get(name + '_def')
            if not (a and b and find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs)):
                yield f'{program}:{s.meta.line}: the proof is not about this definition of {name}'


def report(path, paths, uses, show):
    """What the file proves, and the rules that it rests on, also through what it imports."""
    at = {}
    for p in paths[1:] + paths[:1]:             # what the file imports is there before the file. A rule that one import proves and another assumes counts as assumed
        for kind, name, s, _ in declared(p):
            key = name + '_def' if kind == 'def_statement' else name
            if kind not in ('gen', 'let') and (key not in at or kind == 'rule' and p != path):
                at[key] = kind, s, p
    seen, todo = set(), list(uses[path])
    while todo:
        name = todo.pop()
        if name in seen or name not in at:
            continue
        seen.add(name)
        kind, s, p = at[name]
        if kind == 'rewrite' and p != path:
            todo += [str(t.children[1]) for t in s.find_data('tactic') if len(t.children) == 2]
            todo += [str(a).lstrip('-') for t in s.find_data('tactic') if len(t.children) > 2 for a in t.children[2:] if a]
    trusted = sorted((at[n][2], at[n][1].meta.start_pos) for n in seen if at[n][0] == 'rule')
    last = [s for kind, _, s, _ in declared(path) if kind in ('rewrite', 'theorem')][-1]
    text = read(path)[0]
    if last.data == 'theorem':
        a, _, b = last.children[1].children
    else:
        a, b = last.children[2], last.children[-1].children[1].children[0]
    said = ' = '.join(' '.join(text[t.meta.start_pos:t.meta.end_pos].split()) for t in (a, b) if hasattr(t, 'meta'))
    print(f'     proves, at the end: {said if len(said) < 300 else said[:300] + " ..."}')
    own = sum(p == path for p, _ in trusted)
    print(f'     takes {len(trusted)} rules on trust: {own} in this file, {len(trusted) - own} in what it imports')
    if show:
        by = {(p, s.meta.start_pos): s for _, s, p in at.values()}
        for p, start in trusted:
            print(f'       {p}:{by[p, start].meta.line}: ' + ' '.join(read(p)[0][start:by[p, start].meta.end_pos].split()))


def main():
    args = argparse.ArgumentParser(description='Check .chyp proofs with Chyp, without byssus.')
    args.add_argument('files', nargs='+')
    args.add_argument('--rules', action='store_true', help='print the rules that each proof takes on trust')
    args.add_argument('--every-import', action='store_true', help='let Chyp read a file again for each import. This can take half an hour for one proof')
    args.add_argument('--root', help='folder to look for imports from (default: the folder of each file)')
    args.add_argument('--jobs', type=int, default=os.cpu_count())
    args = args.parse_args()
    source = os.path.dirname(os.path.dirname(os.path.abspath(parser.__file__)))
    commit = subprocess.run(['git', '-C', source, 'log', '-1', '--format=%H'], capture_output=True, text=True).stdout.strip()
    print(f'Chyp from {source}, commit {commit or "unknown"}', flush=True)

    jobs, plan, wrong = {}, {}, {}
    for path in args.files:
        root = args.root or os.path.dirname(path)
        try:
            paths = reached(path, root)
            program = path.removesuffix('_proof.chyp').removesuffix('_run.chyp') + '.chyp'
            if program == path + '.chyp' or not os.path.exists(program) or program in paths:
                program = None
            wrong[path] = list(conflicts(paths + ([p for p in reached(program, root) if p != program] if program else []), root))
            inside = [p for p in paths if p != path and any(kind in ('rewrite', 'theorem') for kind, *_ in declared(p))]
            plan[path] = paths, program, inside
            jobs[path, root] = path, root, program, args.every_import
            for p in inside:        # the same file with the same imports is checked once
                jobs.setdefault((os.path.realpath(p), tuple(sorted(map(os.path.realpath, reached(p, root))))), (p, root, None, args.every_import))
        except Wrong as e:
            plan[path], wrong[path] = None, [str(e)]

    if not args.every_import:       # read before the processes start, so that all of them have the results
        parser.parse = parse_once
        for path, root, *_ in list(jobs.values()):
            try:
                for p in reached(path, root)[1:]:
                    result(p, root)
            except Exception:       # `judge` meets it again, and says for which file
                pass
    # a process for each file, because checking changes a State
    with multiprocessing.get_context('fork').Pool(args.jobs, maxtasksperchild=1) as pool:
        done = dict(zip(jobs, pool.map(judge, jobs.values(), chunksize=1)))
    failed = 0
    for path in args.files:
        steps = 0
        if plan[path]:
            paths, program, inside = plan[path]
            root = args.root or os.path.dirname(path)
            keys = [(path, root)] + [(os.path.realpath(p), tuple(sorted(map(os.path.realpath, reached(p, root))))) for p in inside]
            steps, names, _, seconds = done[keys[0]]
            for k in keys:
                wrong[path] += done[k][2]
        failed += bool(wrong[path])
        if wrong[path]:
            print(f'FAIL {path}')
            for w in wrong[path][:20]:
                print(f'     {w}')
            continue
        more = f', and {sum(done[k][0] for k in keys[1:])} in {len(inside)} imported files' if inside else ''
        print(f'ok   {path}: {steps} steps{more}, {seconds:.0f} s')
        report(path, paths, {path: names}, args.rules)
        if program:
            print(f'     is about the definitions in {program}')
    print(f'{len(args.files) - failed} of {len(args.files)} files hold')
    return failed > 0


if __name__ == '__main__':
    sys.exit(main())
