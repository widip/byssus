"""Does a theory contradict itself? As tools/collapse.py, but with every law, also those about relations. Asks Twee, in first-order logic.

    PYTHONPATH=FOLDER_OF_CHYP python tools/collapse_relations.py TWEE SECONDS [THEORY...]

TWEE is the program (github.com/nick8325/twee), and SECONDS is for each question. Without names it takes every theory, four at a time.
It reads all that a theory imports: what is assumed, defined, granted, and said by the theories below it. A box is read as what holds of the things on its wires:

    prove : 2 -> 0              prove(x, y)
    inst : 2 -> 1               inst(x, y, z), or z = inst(x, y) if the theory says that inst can be copied and erased
    copy, split, del, stop      the same thing on each wire, and nothing. join is "the same" too, and any "there is one", but only under granted/spiders
    LEFT = RIGHT                for all things on the outer wires: there are things on the inner wires of LEFT exactly if there are for RIGHT

So a box may have no answer or many, and no law is lost. Each law is a few Horn clauses, which Twee can read. The answers:

    COLLAPSES         any two things are equal. The laws that Twee used are named. Write the proof in Chyp before you believe it: a box for copying means here what it should, and Chyp only knows its laws
    SAME x            two constants are equal
    WRONG example     an example of tests/examples/ that is false in the world that we mean follows from the laws. So a law is wrong, even if the laws don't contradict each other
    ALWAYS box        what the box says holds of all things. That may be meant, and if not, a law says too much
    no, complete      Twee came to an end without it, so it doesn't follow
    none found        the time was over. This says little: more seconds may find it"""
import collections
import itertools
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
import chyp.parser

COPY, ERASE = {'copy', 'split'}, {'del', 'stop'}


def module(part): return os.path.join(ROOT, *part.split('.')) + '.chyp'


def files(theory):
    """what a theory stands on: each file once, with its text, the lowest first. A theory may be a folder with given.chyp, or one file"""
    texts, seen = {}, set()

    def add(part):                                                              # each file once, without its imports: Chyp reads a file again for each import
        if part in seen: return
        seen.add(part)
        with open(module(part)) as f: text = f.read()
        for x in re.findall(r'(?m)^import (\S+)', text): add(x)
        texts[part] = re.sub(r'(?m)^import .*', '', text)
    dotted = theory.replace('/', '.')
    if os.path.isdir(os.path.join(ROOT, theory)):
        for part in ('given', 'copies'):
            if os.path.exists(module(f'{dotted}.{part}')): add(f'{dotted}.{part}')
        for part in ('says', 'proof'):                                          # what it says itself is not assumed
            if os.path.exists(module(f'{dotted}.{part}')):
                with open(module(f'{dotted}.{part}')) as f:
                    for x in re.findall(r'(?m)^import (\S+)', f.read()): add(x)
    else:
        add(dotted)
    return texts


def modules(theory): return set(files(theory))


def rules(theory):
    """all rules that a theory stands on"""
    state = chyp.parser.parse('\n'.join(files(theory).values()), os.path.join(ROOT, 'all.chyp'))
    assert not [e for e in state.errors if 'already defined' not in e[2]], state.errors[:3]
    found = {n: r for n, r in state.rules.items() if n != 'refl'}
    if 'special' not in found:                                                  # without granted/spiders, a box that is called stop is another box
        for own in ('split', 'stop'):
            if own + '_def' in found: found[f'own.{own}_def'] = found.pop(own + '_def')
            for r in found.values():
                for e in boxes(r.lhs) + boxes(r.rhs):
                    if e.value == own: e.value = 'own.' + own
    return found


def name(box, kind='p'): return kind + '_' + ''.join(c if c.isalnum() else f'_{ord(c):x}_' for c in box)


def boxes(g): return [g.edge_data(e) for e in g.edges()]


def functions(all_rules, one=False):
    """the boxes that can be copied and erased, so they have one answer, always. And the laws that say it. With `one`, a box that always answers is taken to have one answer"""
    copied, erased, where = set(), set(), {}
    for law, r in all_rules.items():
        for a, b in ((r.lhs, r.rhs), (r.rhs, r.lhs)):
            left, right = boxes(a), boxes(b)
            f = [e for e in left if e.value not in COPY | ERASE]
            if len(f) != 1 or not f[0].t or list(a.inputs()) != list(f[0].s) or len(set(f[0].s)) != len(f[0].s): continue
            f, rest = f[0], [e for e in left if e.value in COPY | ERASE]
            if len(rest) != len(f.t) or sorted(v for e in rest for v in e.s) != sorted(f.t): continue
            if all(e.value in ERASE for e in rest) and all(e.value in ERASE for e in right) and len(right) == len(f.s):
                erased.add(f.value)
                where[law] = f.value
            of = {e.s[0]: e.t for e in rest}
            if all(e.value in COPY for e in rest) and list(a.outputs()) in ([of[v][k] for k in (0, 1) for v in f.t], [of[v][k] for v in f.t for k in (0, 1)]):
                two = [e for e in right if e.value == f.value]
                if len(two) == 2 and len(right) == 2 + len(f.s) and all(e.value in COPY for e in right if e.value != f.value):
                    copied.add(f.value)
                    where[law] = f.value
    total = erased if one else copied & erased
    while True:                                                                 # and what is defined from them alone
        more = {law[:-4] for law, r in all_rules.items() if law.endswith('_def') and [e.value for e in boxes(r.lhs)] == [law[:-4]] and {e.value for e in boxes(r.rhs)} <= total | COPY | ERASE
                and len(set(r.rhs.inputs()) | set(r.rhs.outputs())) == len(r.rhs.inputs()) + len(r.rhs.outputs())} - total
        if not more: break
        total |= more
    return total, [law for law, v in where.items() if v in total]            # these laws say that it is a function, which is how it is written


def unfolded(g, known, total):
    """the boxes of a diagram as (name, left, right), with the definitions of relations written out, and the outer wires"""
    out, count = [], itertools.count()

    def walk(g, at):
        for e in boxes(g):
            s, t = [at(v) for v in e.s], [at(v) for v in e.t]
            inner = known.get(e.value + '_def')
            if e.value in total or inner is None: out.append((e.value, s, t))
            else:
                n, d = next(count), inner.rhs
                for v, x in zip([*d.inputs(), *d.outputs()], s + t, strict=True): out.append(('copy', [(n, v)], [x]))
                walk(d, lambda v, n=n: (n, v))
    walk(g, lambda v: ('', v))
    return out, [('', v) for v in [*g.inputs(), *g.outputs()]]


def side(g, ends, known, total, same, fresh):
    """what a diagram says, for the names `ends` of its outer wires: names of inner things, and what holds"""
    (all_, outer), up, atoms = unfolded(g, known, total), {}, []

    def top(v):
        while up.get(v, v) != v: v = up[v]
        return v
    for box, s, t in all_:
        if box in same:
            for v in [*s, *t][1:]:
                if top(v) != top([*s, *t][0]): up[top(v)] = top([*s, *t][0])
        elif box not in ERASE | {'any'} or box == 'any' and 'join' not in same: atoms.append((box, s, t))
    term, said = {}, []
    for v, x in zip(outer, ends, strict=True):
        if top(v) in term: said.append((term[top(v)], x))
        else: term[top(v)] = x
    # an inner wire that a function gives is written as its value
    todo, inner = list(atoms), []
    while todo:
        e = next((e for e in todo if e[0] in total and all(top(v) in term for v in e[1])), None)
        if e is None:
            given = {top(v) for box, s, t in todo if box in total for v in t}
            v = next((top(v) for box, s, t in todo for v in [*s, *(t if box not in total else ())] if top(v) not in term and top(v) not in given), None)
            if v is None: v = next((top(v) for box, s, t in todo for v in [*s, *t] if top(v) not in term), None)
            if v is not None:
                term[v] = f'{fresh}{len(inner)}'
                inner.append(term[v])
                continue
            e = todo[0]
        todo.remove(e)
        box, s, t = e
        if box in total:
            args = ','.join(term[top(v)] for v in s)
            for k, v in enumerate(t):
                x = name(box, 'f') + (f'_{k}' if len(t) > 1 else '') + (f'({args})' if args else '')
                if top(v) in term: said.append((x, term[top(v)]))
                else: term[top(v)] = x
        else:
            args = ','.join(term[top(v)] for v in [*s, *t])
            said.append((name(box) + (f'({args})' if args else ''),))
    return inner, [x for x in dict.fromkeys(said) if len(x) == 1 or x[0] != x[1]]


def text(inner, said): return (f'?[{",".join(inner)}]: ' if inner else '') + '(' + (' & '.join(map('='.join, said)) or '$true') + ')'


def formula(rule, known, total, same):
    """a law in first-order logic, or None if it says nothing in this reading"""
    k, n = len(rule.lhs.inputs()), len(rule.lhs.inputs()) + len(rule.lhs.outputs())
    ends = [f'X{i}' for i in range(n)]
    a, b = (side(g, ends, known, total, same, x) for g, x in ((rule.lhs, 'Y'), (rule.rhs, 'Z')))
    every = f'![{",".join(ends)}]: ' if ends else ''
    # two functions of the wires on the left: an equation for each wire on the right
    values = [{x: t for t, x in said if x in ends[k:] and not set(re.findall(r'\b[XYZ]\d+\b', t)) & set(ends[k:])} if not inner and all(len(x) == 2 for x in said) else {} for inner, said in (a, b)]
    if all(len(v) == n - k == len(said) for v, (_, said) in zip(values, (a, b))) and n > k:
        pairs = [(values[0][x], values[1][x]) for x in ends[k:]]
        return every + '(' + ' & '.join(f'{s}={t}' for s, t in pairs if s != t) + ')' if any(s != t for s, t in pairs) else None
    return None if text(*a) == text(*b).replace('Z', 'Y') else every + f'(({text(*a)}) <=> ({text(*b)}))'


def problem(theory, one=False):
    """the laws as formulas, the boxes that are relations, and the constants"""
    found = rules(theory)
    related = 'special' in found and 'join_any' in found
    same, (total, plain) = COPY | ({'join'} if related else set()), functions(found, one)
    for law in plain: del found[law]
    laws = {law: f for law, r in found.items() if not (law.endswith('_def') and law[:-4] not in total) and (f := formula(r, found, total, same))}
    relations = {e.value: len(e.s) + len(e.t) for r in found.values() for g in (r.lhs, r.rhs) for e in boxes(g)
                 if e.value not in total | same | ERASE | ({'any'} if related else set()) and e.value + '_def' not in found}
    return laws, relations, {e.value for r in found.values() for g in (r.lhs, r.rhs) for e in boxes(g) if e.value in total and not e.s and len(e.t) == 1 and e.value + '_def' not in found}


def ask(twee, seconds, laws, goal):
    """True and the laws used, False if it doesn't follow, or None"""
    back = {name(law, 'r').replace('_', '__'): law for law in laws}
    with tempfile.NamedTemporaryFile('w', suffix='.p') as f:
        f.write(''.join(f'fof({n},axiom,{laws[law]}).\n' for n, law in back.items()) + f'fof(goal,conjecture,{goal}).\n')
        f.flush()
        try:
            out = subprocess.run([twee, f.name, '--no-colour'], capture_output=True, text=True, timeout=seconds)
        except subprocess.TimeoutExpired:
            return None, []
    assert out.stdout, out.stderr[-300:]
    out = out.stdout
    if 'RESULT: Theorem' in out: return True, sorted({back[n] for x in re.findall(r'by axiom \d+ \(([^)]*)\)', out) for n in (x, re.sub(r'_\d+$', '', x)) if n in back})
    assert 'RESULT: CounterSatisfiable' in out, out[-300:]
    return False, []


def examples(theory):
    """what tests/examples/ says about this theory, as formulas: the examples that are false, and those that are true, with the definitions they are written with"""
    here, no, yes = os.path.join(ROOT, 'tests', 'examples'), {}, {}
    under, known = modules(theory), rules(theory)
    for file in sorted(os.listdir(here)) if os.path.isdir(here) else ():
        part = f'tests.examples.{file[:-5]}'
        if not {m for m in modules(part) if not m.startswith('tests.')} <= under: continue
        found = {**rules(part), **known}
        total, same = functions(found)[0], COPY | {'join'}
        for law, r in found.items():
            if law.startswith('never.'):
                assert not r.lhs.inputs() + r.lhs.outputs() and not boxes(r.rhs), law
                no[law] = text(*side(r.lhs, [], found, total, same, 'Y'))
            elif law.startswith('always.') or law not in known and law[:-4] in total: yes[law] = formula(r, found, total, same)
    return no, yes


def near(goal, laws, steps):
    """the laws that are near a question: those with a box of it that is rare in them, and so on from these, `steps` times"""
    boxes_in = {law: set(re.findall(r'\b[fp]_\w+', f)) for law, f in laws.items()}
    often = collections.Counter(b for bs in boxes_in.values() for b in bs)
    rare = {law: {b for b in bs if often[b] <= 1.5 * min(often[x] for x in bs)} for law, bs in boxes_in.items()}
    here, seen = set(), set(re.findall(r'\b[fp]_\w+', goal))
    for _ in range(steps):
        new = {law for law in laws if law not in here and (rare[law] & seen or not boxes_in[law])}
        here |= new
        seen |= {b for law in new for b in boxes_in[law]}
    return {law: f for law, f in laws.items() if law in here}


def wrong(twee, seconds, theory, laws):
    """does a false example follow? All are asked at once, and then each from the laws that are near it. Gives the example and the laws used, or None"""
    no, yes = examples(theory)
    if not no: return None
    laws = laws | yes
    true, used = ask(twee, seconds, laws | {n: f'({x}) => p_wrong' for n, x in no.items()}, 'p_wrong')
    if true: return [x for x in used if x in no], [x for x in used if x not in no]
    groups = {}                                                                 # those with the same laws near are asked at once, and the last files first
    for n, x in reversed(no.items()):
        for steps in (2, 3): groups.setdefault(frozenset(near(x, laws, steps)), {})[n] = x
    for some, those in groups.items():
        true, used = ask(twee, max(1, seconds // 4), {law: laws[law] for law in some} | {n: f'({x}) => p_wrong' for n, x in those.items()}, 'p_wrong')
        if true: return [x for x in used if x in no], [x for x in used if x not in no]
    return None


def judge(twee, seconds, theory, more=True):
    laws, relations, constants = problem(theory)
    size = f'{len(laws)} laws'
    yes, used = ask(twee, seconds, laws, '![X,Y]: X=Y')
    if yes: return f'COLLAPSES by {", ".join(used)}'
    out = f'no, complete ({size})' if yes is False else f'none found in {seconds} s ({size})'
    if more and len(constants) > 1:
        pairs = {f'pair{k}': f'different({a},{b})' for k, (a, b) in enumerate(itertools.combinations(sorted(name(c, 'f') for c in constants), 2))}
        true, used = ask(twee, max(2, seconds // 2), laws | pairs, '?[X]: different(X,X)')
        if true: out += f'\n    SAME {"".join(pairs[x] for x in used if x in pairs)} by {", ".join(x for x in used if x not in pairs)}'
    found = wrong(twee, seconds, theory, laws)
    if found: out += f'\n    WRONG {", ".join(found[0])} by {", ".join(found[1])}'
    for box, n in sorted(relations.items()) if more else ():
        xs = ','.join(f'X{k}' for k in range(n))
        true, used = ask(twee, max(2, seconds // 5), laws, f'![{xs}]: {name(box)}({xs})' if n else name(box))
        if true: out += f'\n    ALWAYS {box} by {", ".join(used)}'
    return out


def theories():
    return sorted({os.path.relpath(d, ROOT) for d, _, files in os.walk(ROOT) if 'given.chyp' in files and 'tests' not in d})


if __name__ == '__main__':
    twee, seconds, *some = sys.argv[1:]
    some = [t.replace('.', '/') for t in some] or theories()
    bad = 0
    with ThreadPoolExecutor(4) as pool:
        for theory, answer in zip(some, pool.map(lambda t: judge(twee, int(seconds), t), some)):
            bad += answer.startswith('COLLAPSES')
            print(f'{theory}: {answer}', flush=True)
    sys.exit(bad > 0)
