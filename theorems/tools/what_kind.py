"""What kind of thing does each wire carry? A wire of Chyp carries anything, so a sequence could be read at itself, and from that follows x = y (Cantor).
This gives each wire a kind, and says where a law, a theorem or a step of a proof can't have one.

    PYTHONPATH=FOLDER_OF_CHYP python tools/what_kind.py [-v] [THEORY...]

Without names it takes core/functions and every theory above it: those where a value is read as a function. The kinds of their boxes are in BOXES, and a definition has
the kind that its diagram gives it. A wire gets the most general kind (unification, as Robinson's, so a kind is never inside itself). For a law it says:

    MIXED     its two sides have no kinds that fit: it says something that our reading of the boxes doesn't mean
    OPEN      one side says less of a wire on the outside than the other. Erasing a box does that. Backwards such a law could bring in a thing of the wrong kind
For a theorem:
    MIXED     there are no kinds that fit its two sides, or a diagram of its proof doesn't fit them
    TURNS     a step uses an open law forwards and one backwards, so the kinds of one diagram don't carry over to the other by themselves
    INSIDE    a diagram has a wire whose kind is free, though the kinds of all outer wires are known

If nothing is MIXED and nothing TURNS, each step of each proof is between two diagrams where every wire keeps its kind. So the theorems hold
where functions are all functions from one set to another, if the laws do. That a law holds there is not said here: tests try that, on random things."""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
import chyp.parser as CP

# D is data: numbers, places, states, pairs, texts. Seq(a), Arr(a): at each D an a. Op: an operation on things of any kind. Map(a,b): a map that keeps operations.
# Prog(a,b): makes of an a and a b an a. Move, Change: from D to D. Doing(a): from Arr(a) to Arr(a). Way(f,x): reads an f as a function from x to x.
# Fn(a,b): a function from a to b (polynomials/shapes). Lens: a couple of two of them. Table(t): reads things of the family t, which is seq or arr. Small letters are any kind. each(...) is an overloaded box: see below
BOXES = """
copy: a -> a a              del: a ->                copy.turned: a -> a a      copy.crossed: a -> a a
alike: a a -> Bool          holds: -> Bool   fails: -> Bool   choice: Bool b b -> b
with: Op a a -> a           turning: Op -> Op        settled: Op -> Op          full: Op -> Op         unit: Op -> a          grouped: Op -> Op      inverse: Op a -> a
send: Map(a,b) a -> b       source: Map(a,b) -> Op   target: Map(a,b) -> Op     endo: Op Map(a,b) -> Map(a,b)                 between: Map(a,b) -> Map(a,b)
sum.of: Ring -> Op          product.of: Ring -> Op   ring: Ring -> Ring         stone: Ring -> Ring    one.in: Ring -> Ring
by.left: Ring a -> Map(a,a)                          by.right: Ring a -> Map(a,a)
value.at: Way(f,x) f x -> x constant: Way(f,x) x -> f                           chaining: Way(f,x) -> Op                      apart.at: Way(f,x) f f -> x
entry.at: Table(t) Fam(t,a) D -> a                   entry.all: Table(t) a -> Fam(t,a)                 entry.apart: Table(t) Fam(t,a) Fam(t,a) -> D
pair.of: Pairs D D -> D     left.of: Pairs D -> D    right.of: Pairs D -> D     some_pairs: -> Pairs

none: -> D                  next: D -> D             some_sequences: -> Table(seq)
loop: Prog(a,D) a D -> a    loops: Prog(a,D) a -> Seq(a)                        does: Prog(a,D) a D -> a                      breaks: Prog(a,D) Seq(a) -> D
folding: Op Seq(a) -> Prog(a,D)                                                later: Seq(a) -> Seq(a)                       past: Seq(a) D -> Seq(a)
back: Seq(a) D -> Seq(a)    backs: Op a Seq(a) -> Seq(a)
some_numbers: -> Ring       place: D -> Map(Seq(a),a)                           sum_to: D -> Map(Seq(a),a)
spread: Seq(a) -> Seq(Seq(a))                        product: D Seq(Seq(a)) Seq(Seq(a)) -> Seq(Seq(a))                        blend_by: D Seq(Seq(a)) -> Map(Seq(a),Seq(a))

value: Fn(a,b) a -> b       as.is: -> Fn(a,a)        gives: b -> Fn(a,b)     composed: Fn(a,b) Fn(b,c) -> Fn(a,c)     pairing: Fn(a,b) Fn(a,c) -> Fn(a,Two(b,c))
couple: a b -> Two(a,b)     ones: -> Fn(Two(a,b),a)  others: -> Fn(Two(a,b),b)                       agrees: Fn(a,b) Fn(a,b) -> Fn(a,Bool)   absent: -> D
lensing: Lens -> Lens       outer: Lens -> Lens      inner: Lens -> Lens     one: Lens -> Lens       other: Lens -> Lens

every: Doing(a) Arr(Arr(a)) -> Arr(Arr(a))           move: Move Arr(a) -> Arr(a)                       reader: Lens -> Move   writer: Lens D -> Move
axes: Lens -> Lens          some_arrays: -> Table(arr)                          some_moves: -> Way(Move,D)                    some_doings: -> Way(Doing(a),Arr(a))
along: Lens Doing(a) Arr(a) -> Arr(a)                working: Lens Doing(a) -> Doing(a)                whole: -> Lens         nest: Lens Lens -> Lens
lengths: -> Op              starts: Seq(D) -> Move   table: Seq(D) -> Move      picked: Seq(a) Move -> Seq(a)                  row_folds: Op Seq(a) Seq(D) -> Seq(a)
levels: Seq(Seq(D)) -> Seq(Move)                     shrinking: Op Seq(Seq(D)) -> Prog(Seq(a),D)       tables: Op D Seq(D) Seq(Seq(D)) -> Seq(Move)
takes: Prog(a,b) a b -> a     joining.loops: Op -> Prog(a,a)   moved_by: Prog(a,D) D -> Prog(a,D)                  after.loops: Prog(a,b) Seq(b) -> Prog(a,D)    both: a b -> Two(a,b)
by_rows: Prog(a,c) Prog(c,D) c Seq(D) -> Prog(Two(D,a),D)                       row_loops: Prog(a,D) a Seq(D) -> Seq(a)       side: Seq(a) Seq(b) -> Seq(Two(a,b))
nesting: -> Op              tail: -> Lens            push: D D -> D             row: D Arr(a) -> Arr(a)
spot: Op D -> Map(Arr(a),a) sum_over: Ring Shape -> Map(Arr(a),a)               visit: Shape Arr(a) -> Seq(a)                 nth: Shape D -> D      size: Shape -> D
ever: Map(a,b) Arr(a) -> Arr(b)                      contract: Ring Lens Shape Arr(a) -> Arr(a)        steady: Lens Arr(a) -> Arr(a)
planes: Lens Lens D Arr(a) -> Arr(Arr(a))
"""
# Boxes that have these kinds only in one file and in what is built on it: granted theorems and our theories use one name for different things. What stands lower wins.
# Set(a): a finite set. Sub: a subgroup, by its name. Mod(r,v): a module of vectors v with scalars r. Part: a part of a module. Lin(r,v,s,w): a linear map. Pol(a): a polynomial, Mat(a): a matrix.
# Act(g,v): a group g that moves vectors v. Space(v), Family(g,v), C and R: a space with an inner product, vectors that a group names, complex and real numbers.
HERE = """
[granted/function_of_choice_core]
reached: D D -> Bool
[granted/positive_numbers]
product: D D -> D           plus: D D -> D           power: D D -> D            one: -> D
[granted/factorial]
factorial: D -> D           fact.over: D D -> D      fact.over.same: D -> D
[granted/powers_in_monoids]
pow.of: Op a D -> a
[granted/prime_induction]
at: Seq(a) D -> a           last: Seq(a) a -> D      factor: D -> D             lead.of: Seq(a) a -> D                        left.over: Seq(a) a -> D
[granted/one_sided_inverse]
starred: Ring -> Ring       matrices.over: Ring -> Ring
[granted/polynomial_values]
polys.in: Ring -> Ring      valuing: Ring a -> Map(Pol(a),a)                    the.x: Ring -> Pol(a)    const.in: Ring a -> Pol(a)
[granted/polynomials_by_degree]
polys: Ring -> Ring         variables: Ring -> D     part.in: Ring D a -> a    slope: Ring D a -> a     slopes: Ring a -> Seq(a)
[granted/characteristic_polynomial]
char.at: Ring D Mat(a) D -> a                        trace.of: Ring D Mat(a) -> a                        det.of: Ring D Mat(a) -> a
invertible: Ring D Mat(a) -> Mat(a)                  turned.back: Ring D Mat(a) -> Mat(a)                sign.of: Ring D -> a
[granted/global_functions]
stalk: Ring P -> Ring       germ: Ring P a -> Germ(a)                           regular: Ring Section(a) -> Section(a)
sect.at: Ring Section(a) P -> Germ(a)                global.of: Ring Section(a) -> a                     where.germs: Ring a a -> P
[granted/subgroup_index]
kernel: Map(a,b) -> Sub     image.of: Map(a,b) -> Sub                           tally: -> Op             fitted.map: Map(a,b) Map(b,c) -> Map(b,c)
after.map: Map(a,b) Map(b,c) -> Map(a,c)             pulled: Map(a,b) Sub -> Sub                         pushed: Map(a,b) Sub -> Sub
meet.sub: Op Sub Sub -> Sub join.sub: Op Sub Sub -> Sub                         size.sub: Op Sub -> D    index.sub: Op Sub -> D   rel.index: Op Sub Sub -> D
[granted/sum_over_image]
sum.over: Op Set(a) Fn(a,b) -> b                     of.member: Fn(a,b) a -> b                           chained.fn: Fn(b,c) Fn(a,b) -> Fn(a,c)
image.set: Set(a) Fn(a,b) -> Set(b)                  first.clash: Set(a) Fn(a,b) -> a                    second.clash: Set(a) Fn(a,b) -> a

[core/subgroups]
class.of: Op Sub a -> a     normal: Op Sub -> Sub    kernel: Map(a,b) -> Sub    image.of: Map(a,b) -> Sub                     back.to: Map(a,b) b -> a                    from.of: Map(a,b) b -> a
[numbers/order]
reached: D D -> Bool         meeting: D -> Prog(Bool,D)  before: D -> D           met.self: -> Seq(Bool)
[core/commutative_rings]
commuting: Ring -> Ring
[core/modules]
vectors.of: Mod(r,v) -> Op  ring.of: Mod(r,v) -> Ring                           by.scalar: Mod(r,v) r -> Map(v,v)            by.vector: Mod(r,v) v -> Map(r,v)
from.module: Lin(r,v,s,w) -> Mod(r,v)                to.module: Lin(r,v,s,w) -> Mod(s,w)                 scalar.to: Lin(r,v,s,w) r -> s
linear: Lin(r,v,s,w) -> Map(v,w)                     in.part: Mod(r,v) Part v -> v                       pulled: Lin(r,v,s,w) Part -> Part
over.itself: Ring -> Mod(a,a)                        zero.part: -> Part
[core/finite_sets]
after.fn: Fn(b,c) Fn(a,b) -> Fn(a,c)                 of.member: Fn(a,b) a -> b   all.fn: b -> Fn(a,b)    first.turned: Op -> a    second.turned: Op -> a
empty.set: -> Set(a)        put.in: a Set(a) -> Set(a)                          is.in: a Set(a) -> Bool  sum.over: Op Set(a) Fn(a,b) -> b                    sum.fn: Op Fn(a,b) -> Fn(Set(a),b)
with.fn: Op Fn(a,b) Fn(a,b) -> Fn(a,b)               same.fn: Fn(a,b) Fn(a,b) -> Fn(a,Bool)              map.fn: Map(a,b) -> Fn(a,b)
every: Set(a) Fn(a,Bool) -> Bool
image.set: Set(a) Fn(a,b) -> Set(b)                  pick: Set(a) Fn(a,Bool) -> a                        tells: Fn(a,b) a -> Fn(a,Bool)
tells.all: Set(a) Fn(a,b) -> Fn(a,Bool)              misses: Fn(a,b) b -> Fn(a,Bool)                     given.that: Fn(a,Bool) Fn(a,Bool) -> Fn(a,Bool)
image.fn: Fn(a,b) -> Fn(Set(a),Set(b))               every.fn: Fn(a,Bool) -> Fn(Set(a),Bool)             one.fn: Fn(a,b) -> Fn(Set(a),Bool)
has.fn: a -> Fn(Set(a),Bool)                         last.set: Fn(Set(a),b) b -> Set(a)                  last.element: Fn(Set(a),b) b -> a
[core/double_sums]
at.two: Grid(a,b,c) a b -> c                         row.fn: Grid(a,b,c) a -> Fn(b,c)                    col.fn: Grid(a,b,c) b -> Fn(a,c)
rows.fn: Op Set(b) Grid(a,b,c) -> Fn(a,c)            cols.fn: Op Set(a) Grid(a,b,c) -> Fn(b,c)           turned.fn: Op Set(b) Grid(a,b,c) -> Fn(Set(a),c)
[core/module_sums]
part.fn: Mod(r,v) Part -> Fn(v,v)
[core/fields]
field: Ring -> Ring         inverse.in: Ring a -> a  ordered: Ring -> Ring       order.in: Ring -> Op
[numbers/complex]
z.make: R R -> C            z.re: C -> R             z.im: C -> R               z.conj: C -> C           z.add: C C -> C          z.mul: C C -> C          z.neg: C -> C
z.0: -> C                   z.1: -> C                z.real: R -> C             r.0: -> R                r.1: -> R                r.add: R R -> R          r.mul: R R -> R
r.neg: R -> R               r.max: R R -> R          r.min: R R -> R            r.sub: R R -> R

[standard/cayley]
star.of: Ring a -> a        real.in: Ring a -> a
[standard/columns]
box.sums: Op Seq(D) Seq(D) Seq(a) D D -> Seq(a)      tall.columns: Op Seq(D) Seq(D) Seq(a) D D -> Seq(a)
[standard/coset_sum]
acting.group: Act(g,v) -> Op                         added: Act(g,v) -> Op       moved: Act(g,v) g v -> v                     fixed.by: Act(g,v) Sub v -> v
cosets.of: Act(g,v) Sub g -> Set(g)                  normalised: Ring D -> Set(v)                        scale.by: Ring a v -> v  coordinate: Ring v D -> a
coset.choice: Act(g,v) Sub Fn(z,g) -> Fn(z,g)        moving: Act(g,v) v -> Fn(g,v)                       apart.fn: Fn(a,b) Fn(a,b) -> a
[standard/denominators]
scalars.of: Mod(r,v) -> Op  act.on: Mod(r,v) r v -> v                           within: Mod(r,v) Part v -> Bool               denominator.of: Mod(r,v) Set(r) D -> r
both.names: Mod(r,v) Set(r) D D -> D                 clearing: Mod(r,v) Set(r) Part v -> D               left.module: Bil(r,v,s,w,t,u) -> Mod(r,v)
right.module: Bil(r,v,s,w,t,u) -> Mod(s,w)           to.module: Bil(r,v,s,w,t,u) -> Mod(t,u)             left.scalar: Bil(r,v,s,w,t,u) r -> t
right.scalar: Bil(r,v,s,w,t,u) s -> t                paired.by: Bil(r,v,s,w,t,u) v w -> u
[standard/distance]
vectors.of: Space(v) -> Op  inner.of: Space(v) v v -> C                         family.space: Family(g,v) -> Space(v)         family.group: Family(g,v) -> Op
family.at: Family(g,v) g -> v                        family.kernel: Family(g,v) g -> C
[standard/euler_by_degree]
variable: Ring D -> a       slopes.by.degree: Ring D a -> Seq(a)
[standard/linear_factors]
linear.factors: Ring Seq(a) -> Seq(Pol(a))           differences: Ring a Seq(a) -> Seq(a)
[standard/locally_constant]
base.of: Ring -> Ring       scalar.in: Ring b -> a   unchanging: Ring Local(b) -> Local(b)               at.prime: Local(b) P -> b
as.section: Ring Local(b) -> Section(a)              point.sum: Ring Local(b) Local(b) -> Local(b)       point.product: Ring Local(b) Local(b) -> Local(b)
[standard/positive_rationals]
ratios: -> Op               num: D -> Ratio          from.ratios: Name(a) -> Map(Ratio,a)                values.of: Name(a) -> Seq(a)
[standard/shifts]
shift: Ring D Seq(a) -> Seq(Seq(a))                  entry.terms: Ring Seq(Seq(a)) Seq(Seq(a)) D D -> Seq(a)                  cut.weights: Ring D Seq(a) Seq(a) D -> Seq(a)
[standard/spikes]
spike: a D a -> Seq(a)      heaped: a D a -> Seq(a)
"""
# flat(x) is x at each number, and filled(x) is x in each cell. For an operation, a map or a ring it is also the one that works on sequences (arrays) place by place. Which one
# is meant is told by the kind of what comes out
EACH = {'flat': 'seq', 'filled': 'arr'}


class Mixed(Exception): pass


class Unknown(Exception): pass


class Kinds:
    """kinds are tuples (name, *parts) or numbers, which are kinds not known yet"""
    def __init__(self): self.is_, self.late = {}, []
    def new(self): self.is_[len(self.is_)] = None; return len(self.is_) - 1
    def top(self, k):
        while isinstance(k, int) and self.is_[k] is not None: k = self.is_[k]
        return k
    def inside(self, v, k):
        k = self.top(k)
        return k == v if isinstance(k, int) else any(self.inside(v, x) for x in k[1:])
    def same(self, a, b):
        a, b = self.top(a), self.top(b)
        if a == b: return
        if isinstance(b, int): a, b = b, a
        if isinstance(a, int):
            if self.inside(a, b): raise Mixed(f'a kind inside itself: {self.show(b)}')
            self.is_[a] = b
        elif a[0] != b[0] or len(a) != len(b): raise Mixed(f'{self.show(a)} is not {self.show(b)}')
        else:
            for x, y in zip(a[1:], b[1:]): self.same(x, y)
    def show(self, k, names=None):
        k = self.top(k)
        if isinstance(k, int): return '?' if names is None else names.setdefault(k, 'abcdefghijklmnopqrstuvwxyz'[len(names) % 26] + str(len(names) // 26 or ''))
        if k[0] == 'Fam' and not isinstance(self.top(k[1]), int): return {'seq': 'Seq', 'arr': 'Arr'}[self.top(k[1])[0]] + f'({self.show(k[2], names)})'
        return k[0] + (f'({", ".join(self.show(x, names) for x in k[1:])})' if len(k) > 1 else '')
    def each(self, last=False):
        """settles the overloaded boxes whose result is known, and at the end the others, as the constant ones"""
        go = True
        while go and self.late:
            go = False
            for job in self.late[:]:
                family, x, y = job; k, put = self.top(y), self.top(x)
                if isinstance(k, int) and not (last and job is self.late[0]): continue
                self.late.remove(job); go = True
                if not isinstance(k, int) and k[0] in ('Op', 'Ring'): self.same(x, k)
                elif not isinstance(k, int) and k[0] == 'Map':
                    a, b = self.new(), self.new(); self.same(x, ('Map', a, b)); self.same(k, ('Map', ('Fam', (family,), a), ('Fam', (family,), b)))
                else: self.same(y, ('Fam', (family,), x))
    def fresh(self, kind, names):
        if isinstance(kind, str): return names.setdefault(kind, None) if names.get(kind) is not None else names.__setitem__(kind, self.new()) or names[kind]
        return (kind[0], *(self.fresh(x, names) for x in kind[1:]))


LENS = ('Two', ('Fn', ('D',), ('D',)), ('Fn', ('Two', ('D',), ('D',)), ('D',)))           # one function that reads, and one that writes


def read_kind(tok):
    name = tok.pop(0); parts = []
    if tok and tok[0] == '(':
        while tok.pop(0) != ')' and tok: parts.append(read_kind(tok))
    if name == 'Lens': return LENS
    if name in ('Seq', 'Arr'): return ('Fam', (name.lower(),), *parts)
    return name if re.fullmatch('[a-z]', name) else (name, *parts)


def read_boxes(text):
    out = {}
    for line in re.split(r'\s+(?=[\w.]+:)', text.strip()):
        name, rest = line.split(':'); left, right = rest.split('->')
        sides = []
        for side in (left, right):
            tok, kinds = re.findall(r'[\w.]+|[(),]', side), []
            while tok: kinds.append(read_kind(tok))
            sides.append(kinds)
        out[name] = sides
    return out


SIGNS = read_boxes(BOXES)
HERE = [(x.split(']')[0], read_boxes(x.split(']')[1])) for x in HERE.split('[')[1:]]


def under(name, seen=None):
    """this file and all that it imports: theories, granted theorems"""
    seen = {} if seen is None else seen; path = os.path.join(ROOT, name + '.chyp' if name.startswith('granted/') else name + '/given.chyp')
    if name not in seen:
        seen[name] = open(path).read() if os.path.exists(path) else ''
        for x in re.findall(r'^import ([\w.]+?)(?:\.given)?$', seen[name], re.M): under(x.replace('.', '/'), seen)
    return seen


class Theory:
    def __init__(self, name):
        self.name, self.signs, self.ways = name, dict(SIGNS), {}
        if name == 'arrays/loops': self.signs |= {x: self.signs[x + '.loops'] for x in ('after', 'joining')}        # two names that stand for something else elsewhere
        where, below = os.path.join(ROOT, name), under(name)
        for file, signs in HERE:
            if file in below: self.signs |= signs
        proof = open(os.path.join(where, 'proof.chyp')).read() if os.path.exists(os.path.join(where, 'proof.chyp')) else ''
        head = '\n'.join(re.findall(r'^import .*', proof, re.M)) + f'\nimport {name.replace("/", ".")}.given\n'
        says = open(os.path.join(where, 'says.chyp')).read(); given = open(os.path.join(where, 'given.chyp')).read()
        head += '\n'.join(re.findall(r'^(?:def|gen|let) .*', proof, re.M)) + '\n'
        self.steps, code = {}, head + 'import logic.copies.says\n' * ('logic.copies.says' not in head)
        for n, body in re.findall(r'^rewrite ([^\s]+) : (.*?)(?=^rewrite |^#|^rule |^import |^let |^def |^gen |\Z)', proof, re.S | re.M):
            first, *rest = re.split(r'\n\s*= ', '\n' + body.strip().replace('\n  =', '\n ='))
            terms, by = [first.strip()], []
            for r in rest:
                m = re.match(r'(.*?)(?:\s+by (.*))?$', r.strip(), re.S); terms.append(m[1]); by.append(m[2] or 'refl')
            self.steps[n] = by
            if f'rule {n} :' not in says: code += f'rule {n} : {terms[0]} = {terms[-1]}\n'                 # a lemma that only this proof has
            for i, t in enumerate(terms): code += f'rule diagram.{n}.{i} : {t} = {t}\n'
        self.code = code
        self.rules = {}
        for text in (code, says):
            state = CP.parse(text, os.path.join(ROOT, 'all.chyp'))
            bad = [e for e in state.errors if 'already defined' not in str(e)]
            if bad: raise Exception(f'{name}: {bad[:2]}')
            self.rules.update(state.rules)
        self.own = [n for n in re.findall(r'^rule ([^\s]+)', given, re.M)]; self.says = [n for n in re.findall(r'^rule ([^\s]+)', says, re.M)]
        for n, r in self.rules.items():                                        # definitions, the lower ones first
            if n.endswith('_def') and n[:-4] not in self.signs and n[:-4] not in EACH:
                try: self.define(n[:-4], r.rhs)
                except Unknown: pass                                           # nothing is lost: whatever uses this box stops with that error
    def define(self, box, g):
        k = Kinds(); ends = self.lay(k, g); k.each(last=True); names = {}
        def out(x):
            x = k.top(x)
            return names.setdefault(x, '_%d' % len(names)) if isinstance(x, int) else (x[0], *map(out, x[1:]))
        self.signs[box] = [[out(x) for x in side] for side in ends]
    def lay(self, k, g):
        """gives the wires of a diagram their kinds, and returns those of its inputs and outputs"""
        wire = {v: k.new() for v in g.vertices()}; self.wires = wire
        for e in g.edges():
            d = g.edge_data(e)
            if d.value in EACH: k.late.append((EACH[d.value], wire[d.s[0]], wire[d.t[0]])); continue
            if d.value not in self.signs: raise Unknown(f'{self.name}: say in BOXES what kinds {d.value} has')
            names = {}; s, t = self.signs[d.value]
            if (len(s), len(t)) != (len(d.s), len(d.t)): raise Exception(f'{self.name}: {d.value} has other wires in BOXES: {s} {t}')
            for v, x in zip([*d.s, *d.t], [*s, *t]):
                try: k.same(wire[v], k.fresh(x, names))
                except Mixed as m: raise Mixed(f'{d.value}: {m}')
        k.each()
        return [wire[v] for v in g.inputs()], [wire[v] for v in g.outputs()]
    def of(self, *graphs):
        """the kinds of the outer wires which fit all of these diagrams, and the number of kinds inside the last one that stay free"""
        k, first = Kinds(), None
        for g in graphs:
            ends = self.lay(k, g)
            if first:
                for a, b in zip(first, ends):
                    for x, y in zip(a, b): k.same(x, y)
            first = first or ends
        k.each(last=True); names = {}
        shown = ' '.join(k.show(x, names) for x in first[0]) + ' -> ' + ' '.join(k.show(x, names) for x in first[1])
        known = len(names)
        for v in self.wires.values(): k.show(v, names)
        return shown, len(names) - known
    def law(self, n):
        r = self.rules[n]
        try: both = self.of(r.lhs, r.rhs)[0]
        except Mixed as m: return 'MIXED', f'{self.why(r)}{m}'
        a, b = self.of(r.lhs)[0], self.of(r.rhs)[0]
        return ('' if a == b == both else 'OPEN', f'{a}  |  {b}  |  {both}')
    def why(self, r):
        for side, g in (('left: ', r.lhs), ('right: ', r.rhs)):
            try: self.of(g)
            except Mixed: return side
        return 'together: '
    def way(self, n):
        """1 if what fits the left side of the rule fits the right side too, -1 for the opposite, 0 if both are true, None if neither is"""
        back = -1 if n[0] == '-' else 1; n = n.lstrip('-')
        if n not in self.ways:
            r = self.rules[n]; a, b, both = self.of(r.lhs)[0], self.of(r.rhs)[0], self.of(r.lhs, r.rhs)[0]
            self.ways[n] = 0 if a == b == both else 1 if a == both else -1 if b == both else None
        return self.ways[n] and back * self.ways[n]
    def theorem(self, n):
        r = self.rules[n]; out = []
        if n not in self.steps: return out
        for i in range(len(self.steps[n]) + 1):
            try:
                _, free = self.of(r.lhs, r.rhs, self.rules[f'diagram.{n}.{i}'].lhs)
                if free: out.append(('INSIDE', f'{n}, diagram {i}: {free}'))
            except Mixed as m: out.append(('MIXED', f'{n}, diagram {i}: {m}'))
        for i, by in enumerate(self.steps[n]):
            used = {x: self.way(x) for x in re.findall(r'-?[\w.]+', re.sub(r'simp|\+\w+', ' ', by)) if x not in ('refl', 'rule')}
            if None in used.values() or {1, -1} <= set(used.values()): out.append(('TURNS', f'{n}, step {i + 1}: {used}'))
        return out


def look(name):
    t = Theory(name); out = []
    for n in t.own + t.says:
        kind, text = t.law(n)
        if kind: out.append((kind, f'{name}: {n}: {text}'))
    for n in t.steps: out += [(a, f'{name}: {b}') for a, b in t.theorem(n)]
    return out, len(t.own), len(t.says), sum(len(x) for x in t.steps.values())


def above(names):
    """these theories and all that import them, or are imported by core/functions and need kinds too"""
    on = {}
    for where, _, files in os.walk(ROOT):
        if {'given.chyp', 'says.chyp'} <= set(files):
            text = ''.join(open(os.path.join(where, f)).read() for f in files if f.endswith('.chyp'))
            on[os.path.relpath(where, ROOT)] = {x.rsplit('.', 1)[0].replace('.', '/') for x in re.findall(r'^import (\S+)', text, re.M)}
    found = set(names)
    while more := {n for n in on if on[n] & found} - found: found |= more
    return sorted(found)


def main(names):
    import collections, multiprocessing
    more = [os.path.relpath(x, ROOT) for x in glob.glob(os.path.join(ROOT, 'standard', '*'))] + ['core/subgroups', 'core/commutative_rings', 'core/modules', 'core/finite_sets', 'core/double_sums', 'core/module_sums']
    names = names or sorted({*above(['core/functions']), *more}) + ['core/maps', 'core/operations', 'core/pairs', 'core/rings', 'algebra/group', 'lenses/laws', 'lenses/pairs']
    total, lines = collections.Counter(), []
    with multiprocessing.Pool(4) as p:
        for name, (out, laws, said, steps) in zip(names, p.imap(look, names)):
            total.update(a for a, _ in out); total.update(laws=laws, theorems=said, steps=steps); lines += out
    return total, lines


if __name__ == '__main__':
    total, lines = main([x for x in sys.argv[1:] if x != '-v'])
    for a, b in lines:
        if a in ('MIXED', 'TURNS') or '-v' in sys.argv: print(a, b)
    print(', '.join(f'{k}: {n}' for k, n in sorted(total.items())))
