"""Is there a small world in which all laws of a theory are true? If so the theory doesn't contradict itself, and this is a proof of it.

    PYTHONPATH=FOLDER_OF_CHYP python tools/small_worlds.py SECONDS SIZES [THEORY...]

It needs python-sat and numpy (pip install python-sat numpy). SIZES are the sizes to try, such as 3,4: at most that many things of each kind, and at least 2. SECONDS is for each size.
The laws are read as in tools/collapse_relations.py. Each box is a table, and a program for such questions (Glucose) fills the tables in. Only some cases of each law are given to it at
first. Then every law is tried for all things, the cases that fail are given too, and so on. So a world that is found has been tried in full.

Kinds. A law such as first(pair(X, Y)) = X doesn't ask that a pair and its parts are things of the same kind. So kinds are found first: two places are of the same kind if some law puts
the same wire there, or sets them equal. A world has things of each kind, and may have 2 parts and 4 pairs. This is enough, by an argument by hand:
    The laws say "for all things on the outer wires, there are ... exactly if there are ...", with "and" but without "or" and "not". Laws like that stay true in products of worlds. So
    they are true in the product of endlessly many copies of the small world, where each kind has as many things as there are real numbers, as each had 2 or more, and finitely many. So
    the things of all kinds can be given the same names, and that is a world of one kind, with more than one thing, where all laws are true. So x = y doesn't follow.

The answers:
    a world           with its sizes, one for each kind
    none              there is no world of these sizes. That says nothing bad: a theory can ask for endlessly many things (tools/endless.py)
    not known         the time was over, or there are too many cases"""
import collections
import itertools
import os
import random
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
from pysat.solvers import Glucose4

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import collapse_relations

TOKEN = re.compile(r'\w+|<=>|\$true|[()\[\],:&=!?]')


class TooLarge(Exception): pass


def parse(formula):
    """a formula of collapse_relations.py as tuples"""
    tokens, at = TOKEN.findall(formula), 0

    def eat():
        nonlocal at
        at += 1
        return tokens[at - 1]

    def see(): return tokens[at] if at < len(tokens) else None

    def whole():
        parts = [part()]
        while see() == '&': eat(), parts.append(part())
        left = ('and', parts) if len(parts) > 1 else parts[0]
        return ('iff', left, whole()) if see() == '<=>' and eat() else left

    def part():
        t = see()
        if t in ('!', '?'):
            eat(), eat()
            names = [eat()]
            while eat() == ',': names.append(eat())
            eat()
            return t, names, part()
        if t == '(':
            eat()
            f = whole()
            eat()
            return f
        if t == '$true': return eat() and ('and', [])
        if t.startswith('p_'): return 'holds', eat(), args()
        a = term()
        eat()
        return 'equal', a, term()

    def args():
        out = []
        if see() == '(':
            eat()
            out.append(term())
            while eat() == ',': out.append(term())
        return out

    def term():
        t = eat()
        return t if t[0] in 'XYZ' else (t, args())
    return whole()


class World:
    def __init__(self, formulas, most, limit=5_000_000):
        self.most, self.limit, self.formulas = most, limit, [parse(f) for f in formulas]
        self.find_kinds()
        # a thing is a number below `most`, or if it isn't known yet, a list of `most` variables of which one is true
        self.solver, self.count, self.clauses, self.made = Glucose4(), 1, 0, {}
        self.add(1)                                                             # 1 is "true"
        self.there = {k: [1, 1, *(self.new() for _ in range(most - 2))] for k in self.kinds}          # is there a third thing of this kind, a fourth ...
        for xs in self.there.values():
            for a, b in itertools.pairwise(xs[2:]): self.add(-b, a)

    def find_kinds(self):
        up, self.boxes, self.of = {}, {}, {}                                    # of: the kinds of the wires that a formula names

        def top(x):
            while x in up: x = up[x]
            return x

        def same(a, b):
            if top(a) != top(b): up[top(a)] = top(b)

        def term(t, at):
            if isinstance(t, str): return at[t]
            self.boxes[t[0]] = len(t[1]), True
            for i, a in enumerate(t[1]): same(term(a, at), (t[0], i))
            return t[0], 'out'

        def walk(f, at):
            if f[0] == 'and':
                for x in f[1]: walk(x, at)
            elif f[0] == 'iff': walk(f[1], at), walk(f[2], at)
            elif f[0] == 'equal': same(term(f[1], at), term(f[2], at))
            elif f[0] == 'holds':
                self.boxes[f[1]] = len(f[2]), False
                for i, a in enumerate(f[2]): same(term(a, at), (f[1], i))
            else:
                self.of[id(f)] = [(id(f), v) for v in f[1]]
                walk(f[2], {**at, **dict(zip(f[1], self.of[id(f)]))})
        for f in self.formulas: walk(f, {})
        self.ends = {b: ([top((b, i)) for i in range(n)], top((b, 'out')) if gives else None) for b, (n, gives) in self.boxes.items()}
        self.kinds = sorted({k for a, o in self.ends.values() for k in [*a, *([] if o is None else [o])]}, key=str) or ['thing']
        # a wire that no box has is of the first kind: any will do
        self.of = {f: [k if (k := top(x)) in self.kinds else self.kinds[0] for x in xs] for f, xs in self.of.items()}

    def new(self):
        self.count += 1
        return self.count

    def add(self, *clause):
        self.solver.add_clause(clause)
        self.clauses += 1
        if self.clauses > self.limit: raise TooLarge

    def line(self, box, args):
        """what the table of a box has for known things"""
        key = box, args, 'line'
        if key not in self.made:
            kind = self.ends[box][1]
            out = self.made[key] = tuple(self.new() for _ in range(1 if kind is None else self.most))
            if kind is not None:
                self.add(*out)
                for a, b in itertools.combinations(out, 2): self.add(-a, -b)
                for a, b in zip(out, self.there[kind]): self.add(-a, b)
        return self.made[key]

    def box(self, box, args):
        if all(isinstance(a, int) for a in args): return self.line(box, args)
        if (box, args) not in self.made:
            out = self.made[box, args] = tuple(self.new() for _ in range(1 if self.ends[box][1] is None else self.most))
            for choice in itertools.product(*([(a, None)] if isinstance(a, int) else enumerate(a) for a in args)):
                when = [-x for _, x in choice if x is not None]
                for x, y in zip(out, self.line(box, tuple(i for i, _ in choice))):
                    self.add(*when, -y, x)
                    self.add(*when, y, -x)
        return self.made[box, args]

    def term(self, t, at): return at[t] if isinstance(t, str) else self.box(t[0], tuple(self.term(a, at) for a in t[1]))

    def all(self, xs):
        xs = tuple(sorted({x for x in xs if x != 1}))
        if -1 in xs or any(-x in xs for x in xs): return -1
        if len(xs) < 2: return xs[0] if xs else 1
        if xs not in self.made:
            v = self.made[xs] = self.new()
            for x in xs: self.add(-v, x)
            self.add(v, *(-x for x in xs))
        return self.made[xs]

    def any(self, xs): return -self.all([-x for x in xs])

    def same(self, a, b):
        if a == b: return 1
        if isinstance(a, int): a, b = b, a
        if isinstance(a, int): return -1
        if isinstance(b, int): return a[b]
        return self.all([-self.all([x, -y]) for x, y in zip(a, b)])             # each has one that is true

    def truth(self, f, at):
        kind = f[0]
        if kind == 'and': return self.all([self.truth(x, at) for x in f[1]])
        if kind == 'iff':
            a, b = self.truth(f[1], at), self.truth(f[2], at)
            return 1 if a == b else self.any([self.all([a, b]), self.all([-a, -b])])
        if kind == 'equal': return self.same(self.term(f[1], at), self.term(f[2], at))
        if kind == 'holds': return self.box(f[1], tuple(self.term(a, at) for a in f[2]))[0]
        if self.most ** len(f[1]) > 20_000: raise TooLarge
        cases = []
        for xs in itertools.product(range(self.most), repeat=len(f[1])):
            here, x = [self.there[k][i] for k, i in zip(self.of[id(f)], xs)], self.truth(f[2], {**at, **dict(zip(f[1], xs))})
            cases.append(self.all([*here, x]) if kind == '?' else self.any([*(-h for h in here), x]))
        return self.any(cases) if kind == '?' else self.all(cases)

    def give(self, f, xs):
        """one case of a law: xs are the things on its outer wires"""
        if f[0] != '!': self.add(self.truth(f, {}))
        else: self.add(*(-self.there[k][i] for k, i in zip(self.of[id(f)], xs)), self.truth(f[2], dict(zip(f[1], xs))))

    # ------------------------------------------------------------ a world that the solver found, tried for all things
    def read(self):
        true = self.solver.get_model()
        yes = lambda x: x <= len(true) and true[x - 1] > 0
        self.size = {k: sum(map(yes, xs)) for k, xs in self.there.items()}
        self.table = {b: np.zeros([self.size[k] for k in a], dtype=bool if o is None else np.int8) for b, (a, o) in self.ends.items()}
        for key, out in self.made.items():
            if key[-1] == 'line' and all(i < n for i, n in zip(key[1], self.table[key[0]].shape)):
                self.table[key[0]][key[1]] = yes(out[0]) if self.ends[key[0]][1] is None else next(i for i, x in enumerate(out) if yes(x))

    def value(self, t, at): return at[t] if isinstance(t, str) else self.table[t[0]][tuple(self.value(a, at) for a in t[1])]

    def holds(self, f, at, axes):
        kind = f[0]
        if kind == 'and':
            out = np.bool_(True)
            for x in f[1]: out = out & self.holds(x, at, axes)
            return out
        if kind == 'iff': return self.holds(f[1], at, axes) == self.holds(f[2], at, axes)
        if kind == 'equal': return np.asarray(self.value(f[1], at) == self.value(f[2], at))
        if kind == 'holds': return np.asarray(self.table[f[1]][tuple(self.value(a, at) for a in f[2])])
        # one axis more for each wire, in front
        more = {v: np.arange(self.size[k]).reshape([-1] + [1] * (axes + i)) for i, (v, k) in enumerate(zip(f[1], self.of[id(f)]))}
        out = self.holds(f[2], {**at, **more}, axes + len(more))
        while out.ndim > axes: out = out.any(axis=0) if kind == '?' else out.all(axis=0)
        return out

    def fails(self, f, most=6):
        """some cases where a law fails"""
        if f[0] != '!': return [] if self.holds(f, {}, 0) else [()]
        sizes = [self.size[k] for k in self.of[id(f)]]
        if np.prod(sizes, dtype=float) > 3e7: raise TooLarge
        n = len(sizes)
        bad = np.argwhere(~np.broadcast_to(self.holds(f[2], {v: np.arange(s).reshape([-1] + [1] * (n - 1 - i)) for i, (v, s) in enumerate(zip(f[1], sizes))}, n), sizes))
        return [tuple(map(int, bad[i])) for i in self.chance.sample(range(len(bad)), min(len(bad), most))]

    def find(self, seconds):
        """True if there is a world, which is then in `table` and `size`. False if there is none, and None if the time was over"""
        end, self.chance, given = time.time() + seconds, random.Random(1), collections.defaultdict(set)
        for f in self.formulas:
            if f[0] != '!' or len(f[1]) < 3:
                for xs in itertools.product(range(self.most), repeat=len(f[1]) if f[0] == '!' else 0): self.give(f, xs)
        while time.time() < end:
            if not self.solver.solve(): return False
            self.read()
            wrong = [(f, xs) for f in self.formulas for xs in self.fails(f)]
            if not wrong: return True
            for f, xs in wrong:
                assert xs not in given[id(f)], (f, xs)                          # the solver has kept what was given
                given[id(f)].add(xs)
                self.give(f, xs)
        return None


def world(formulas, most, seconds=60):
    """a World in which all are true. False if there is none of this size, None if it isn't known"""
    w = World(formulas, most)
    try: found = w.find(seconds)
    except (TooLarge, MemoryError, ValueError): return None                     # numpy has no more than 64 axes
    return w if found else found


def judge(seconds, sizes, theory):
    """each size in a process of its own. A box that always answers is taken to have one answer, which asks for more than the laws do"""
    answers = []
    for size in sizes:
        try: said = subprocess.run([sys.executable, __file__, '--one', str(seconds), str(size), theory], capture_output=True, text=True, timeout=2 * seconds + 20)
        except subprocess.TimeoutExpired: said = None
        answers.append(said.stdout.strip() if said and said.returncode == 0 else 'not known')
        if answers[-1].startswith('a world'): return answers[-1]
    return 'not known' if 'not known' in answers else 'none'


if __name__ == '__main__':
    if sys.argv[1] == '--one':
        found = world(collapse_relations.problem(sys.argv[4], one=True)[0].values(), int(sys.argv[3]), float(sys.argv[2]))
        print('not known' if found is None else f'a world, {" ".join(map(str, sorted(found.size.values())))}' if found else 'none')
    else:
        seconds, sizes, *some = sys.argv[1:]
        some = [t.replace('.', '/') for t in some] or collapse_relations.theories()
        with ThreadPoolExecutor(4) as pool:
            for theory, answer in zip(some, pool.map(lambda t: judge(int(seconds), [int(s) for s in sizes.split(',')], t), some)): print(f'{theory}: {answer}', flush=True)
