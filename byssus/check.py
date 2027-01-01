"""Check chyp files: errors, proofs, and what the proofs take on trust."""
from __future__ import annotations

import copy
import filecmp
import os
import random
import signal
import sys
from dataclasses import dataclass, field
from itertools import chain
from typing import Any, Callable, Iterator, Optional

from . import folds
from .diagram import Diagram, box_graph, term
from .ends import erasable, look
from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .kernel.parts import ApplyTacticPart, RewritePart
from .kernel.rule import Rule
from .loader import LIBRARY, PRIMS, Loaded, ProgramError, StepReport, Translator, check_imported, check_proofs, constant, load, named, prim_name, used_rules
from .proved import Proved
from .runtime import Runtime, RunError, Stopped, _poke
from .specialize import PRELUDE
from .values import Name, show_inputs, show_value

PROOF_SUFFIX = '_proof.chyp'
RUNS = 60                 # of a rule, on inputs of any form
ALIKE = 300               # and on few values, given more than once, with pairs and symbols among them
LISTS = 300               # and on programs and lists
SIZED = 36                # and on longer lists, and trees
SMALLER = 400             # more runs to find a small input for a rule that is false
GROWN = 80                # and on inputs that grow, up to 40 items or leaves
NEAR = 2000               # and on numbers near the ones in the rule: a false rule is often false only there
SECONDS = 1.0             # for one input
AGAIN = 5.0               # for the side that gave nothing in that time while the other did: a busy machine can stop for a second
CANNOT_RUN = 'has no definition, so it cannot run'        # but a proof about it holds, whatever the box is


@dataclass
class FileReport:
    path: str
    errors: list[tuple[str, int, str]] = field(default_factory=list)
    warnings: list[tuple[str, int, str]] = field(default_factory=list)
    proofs: list[StepReport] = field(default_factory=list)
    assumed: list[str] = field(default_factory=list)   # rules that nothing vouches for, imported ones too
    tested: int = 0                                     # rules of this file confirmed by running them
    trusted: list[str] = field(default_factory=list)   # rules that the proofs use, that were only tried on samples, and that are not byssus's own
    meaning: str = ''                                   # what that program is, as an equation
    covers: str = ''                                    # the program a proof file is about

    @property
    def ok(self) -> bool:
        return not self.errors and all(p.ok for p in self.proofs)


def chyp_files(target: str) -> list[str]:
    if os.path.isfile(target):
        return [target]
    found = []
    for root, dirs, files in os.walk(target):
        dirs[:] = sorted(d for d in dirs if not d.startswith('.'))
        found += [os.path.join(root, f) for f in sorted(files) if f.endswith('.chyp')]
    return found


def check_file(path: str, prog: Optional[Loaded] = None, again: bool = True) -> FileReport:
    """Without `again`, proofs of byssus's own library that held before are not checked once more (proved.py)."""
    prog = prog or load(path)
    # A diagram with undefined boxes is fine to reason about; it only cannot run.
    rep = FileReport(path)
    for e in prog.errors:
        (rep.warnings if CANNOT_RUN in e[2] else rep.errors).append(e)
    if prog.state.errors:
        return rep
    rep.proofs = check_proofs(prog.state)
    before = None if again else Proved(prog.state, ours)
    prog.state.at_once = True
    used, theorems = used_rules(prog.state, before and before.rests)       # reads the proofs that this file uses, so there can be more errors
    known = {(e[1], e[2]) for e in rep.errors}
    for f, line, msg in prog.state.errors:
        if (line, msg) not in known and not any(p.line == line and not p.ok for p in rep.proofs):
            rep.errors.append((f, line, msg))
    for p in check_imported(prog.state, theorems) if before is None else before.check(theorems, lambda n: ordinary(prog, n)):
        if not p.ok:
            rep.errors.append((prog.state.where[p.name][0], p.line, f'{p.name}, which this file uses, is not proved: {p.detail}'))
    judge_rules(prog, rep, used, before)
    rep.assumed += believed(prog, used, theorems)
    judge_endings(prog, rep, used if before is None else used - before.rests.keys() | set(prog.state.stated) & used)
    if before is not None:
        before.keep()
    if path.endswith(PROOF_SUFFIX):
        link(prog, rep)
    return rep


# ------------------------------------------------------------ rules taken on trust

def believed(prog: Loaded, used: set[str], theorems: list[str], own: bool = True) -> list[str]:
    """The defs of Linux calls and C functions that these proofs open. Such a def says what the box gives where there is no Linux and no library,
    so what is proved with it may be false for a native program."""
    from .x86.pieces import outside
    found = {n for n in used if n.endswith('_def') and outside(n[:-4])}
    todo: list[str] = []                         # simp opens every def that it meets, without naming it
    for p in chain(prog.state.parts if own else [], *(prog.state.steps_of(n) for n in theorems)):
        if isinstance(p, (RewritePart, ApplyTacticPart)) and p.tactic == 'simp' and '+nodefs' not in p.tactic_args:
            rule = prog.state.rules.get(p.name)
            graphs = [g for g in (p.lhs, p.rhs, rule and rule.lhs, rule and rule.rhs) if g]
            todo += [str(g.edge_data(e).value) for g in graphs for e in g.edges()]
    seen: set[str] = set()
    while todo:
        box = todo.pop()
        if box not in seen and box in prog.defs:
            seen.add(box)
            todo += [str(prog.defs[box].edge_data(e).value) for e in prog.defs[box].edges()]
    return sorted(found | {f'{b}_def' for b in seen if outside(b)})


def judge_rules(prog: Loaded, rep: FileReport, used: set[str], before: Optional[Proved] = None) -> None:
    """Rules are axioms. Sort the ones stated in this file, and those of imported files that its
    proofs use: true by their form, confirmed by running both sides, refuted, or simply assumed."""
    here = {n for n in prog.state.stated if prog.state.where[n][0] == prog.path}
    if not here | used:
        return
    rt = Runtime(prog)
    introduced: set[str] = set()
    given: dict[str, Rule] = {}                  # the first rule about a new box says what it is
    endless: list[tuple[str, str, bool]] = []
    for name in prog.state.stated:
        rule = prog.state.rules[name]
        if by_form(rule):
            continue
        new = introduces(rule, prog, introduced)
        if new:
            introduced.add(new)
            if constant(new) is None:
                given[new] = rule
            continue
        if name not in here | used:
            continue
        verdict, detail = tried(prog, rt, name, before)
        if verdict == 'unknown' and (says := boxes_given(rule, given)):
            verdict, detail = with_meanings(prog, rule, given)
            detail += f' (rule {given[says[0]].name} already says what {says[0]} is)'
        if verdict in ('held', 'slow') and name in used and rule.lhs.inputs() and not chooses(rule) and not ours(prog.state.where[name][0]):
            rep.trusted.append(name)
        if verdict == 'false':
            rep.errors.append((*prog.state.where[name], f"rule {name} is false: {detail}"))
        elif verdict in ('endless', 'slow'):
            endless.append((name, detail, verdict == 'slow'))
        elif verdict == 'held':
            rep.tested += name in here
        else:
            rep.assumed.append(name)
    if endless:
        ends = Endings(prog)
        for name, detail, held in endless:
            # that it runs a program from its input does not count here, because all programs that were given do end
            why = next((why for g in (prog.state.rules[name].lhs, prog.state.rules[name].rhs) if (why := ends.blame(g)) and why != INPUT), '')
            if why:
                rep.errors.append((*prog.state.where[name], f'rule {name} may be false: {detail}. It is not known to end: it {why}'))
            elif held:                    # it only takes long, and it held where there was time to wait
                rep.tested += name in here
            else:
                rep.assumed.append(name)


def boxes_given(rule: Rule, given: dict[str, Rule]) -> list[str]:
    return [l for l in dict.fromkeys(labels(rule.lhs) + labels(rule.rhs)) if l in given]


def with_meanings(prog: Loaded, rule: Rule, given: dict[str, Rule]) -> tuple[str, str]:
    """try_rule, where a box that an earlier rule introduced is what that rule says. So a second rule can't say something else."""
    new: dict[str, Graph] = {}
    todo = boxes_given(rule, given)
    while todo:
        box = todo.pop()
        if box not in new:
            new[box] = given[box].rhs
            todo += boxes_given(given[box], {b: r for b, r in given.items() if b not in new})
    state = copy.copy(prog.state)
    state.defs = {**prog.defs, **new}
    more = Loaded(prog.path, state)
    tr = Translator(more)
    tr.run()
    if more.errors:                              # some box in them has no meaning
        return 'unknown', ''
    return try_rule(more, Runtime(more), rule)


def ours(path: str) -> bool:
    """Is this a file of byssus's library, as byssus ships it?"""
    if path.startswith(PRELUDE + os.sep):
        return True
    _, found, inside = path.rpartition(f'{os.sep}{LIBRARY}{os.sep}')
    shipped = os.path.join(PRELUDE, inside)
    return bool(found) and os.path.isfile(shipped) and filecmp.cmp(path, shipped, shallow=False)


TRIED: dict[Any, tuple[str, str]] = {}          # what came out for a rule, because many files use the same ones, or copies of them


def tried(prog: Loaded, rt: Runtime, name: str, before: Optional[Proved] = None) -> tuple[str, str]:
    """try_rule, once for the same rule with the same definitions, wherever they are written."""
    rule = prog.state.rules[name]
    key = whole(prog, rule)
    if key not in TRIED:
        TRIED[key] = ('held', '') if before is not None and before.did_hold(name, key) else try_rule(prog, rt, rule)
        if before is not None and TRIED[key][0] == 'held':
            before.holds(name, key)
    return TRIED[key]


def ordinary(prog: Loaded, theorem: str) -> bool:
    """A proof that opens no def of a Linux call or a C function, and uses no rule that runs a program on one side only: `believed` and `judge_endings` have nothing to say about it"""
    return not believed(prog, set(), [theorem], own=False) and not one_sided(prog, set(named(prog.state.steps_of(theorem))))


def whole(prog: Loaded, rule: Rule) -> tuple[Any, ...]:
    """The rule, and all the definitions that it can reach."""
    known: dict[str, tuple[Any, ...]] = {}
    todo = [rule.lhs, rule.rhs]
    while todo:
        for new in {meant(l) for l in labels(todo.pop())} & prog.defs.keys() - known.keys():
            known[new] = plainly(prog.defs[new])
            todo.append(prog.defs[new])
    return plainly(rule.lhs), plainly(rule.rhs), tuple(sorted(known.items(), key=lambda d: d[0]))


def plainly(g: Graph) -> tuple[Any, ...]:
    """A diagram as it is stored: its boxes in their order, and which wires they share."""
    return tuple(g.inputs()), tuple(g.outputs()), tuple((str(d.value), tuple(d.s), tuple(d.t)) for d in map(g.edge_data, g.edges()))


def labels(g: Graph) -> list[str]:
    return [str(g.edge_data(e).value) for e in g.edges()]


def by_form(rule: Rule) -> bool:
    """Laws that hold for every program: results can be copied and discarded,
    and running quote.f is f."""
    left = [l for l in labels(rule.lhs) if l not in ('copy', 'del')]
    n, m = len(rule.lhs.inputs()), len(rule.lhs.outputs())
    if len(left) == 1:
        f = left[0]
        a, b = Diagram(n), Diagram(n)
        w = a.box(f, a.inputs)[0]
        if m == 2:
            return same(rule, a.graph([w, w]), b.graph([b.box(f, b.inputs)[0] for _ in range(2)]))
        if m == 0:
            a.box('del', [w], 0)
            return same(rule, a.graph([]), b.graph([]))
    if sorted(l for l in left if l != 'cons')[-1:] == ['run'] and len(left) == n + 1 and m == 1:
        q = next(l for l in left if l not in ('run', 'cons'))
        if q.startswith('quote.'):
            d = Diagram(n)                 # several inputs arrive as pairs
            w = d.box('run', [d.box(q, [])[0], d.pack(d.inputs)])[0]
            return same(rule, d.graph([w]), box_graph(q[len('quote.'):], n, 1))
    return False


def chooses(rule: Rule) -> bool:
    """`n.5 * id * id ; ite = id * del`: what an `ite` takes when its test is a number that is written there."""
    tests = [c for l in labels(rule.lhs) if type(c := constant(l)) is int]
    if len(labels(rule.lhs)) != 2 or len(tests) != 1 or len(rule.lhs.inputs()) != 2:
        return False
    a, b = Diagram(2), Diagram(2)
    lhs = a.graph(a.box('ite', [a.box(f'n.{tests[0]}'.replace('-', 'm'), [])[0], *a.inputs]))
    b.box('del', [b.inputs[1 if tests[0] else 0]], 0)
    return same(rule, lhs, b.graph([b.inputs[0 if tests[0] else 1]]))


def same(rule: Rule, lhs: Graph, rhs: Graph) -> bool:
    return find_iso(rule.lhs, lhs) is not None and find_iso(rule.rhs, rhs) is not None


def introduces(rule: Rule, prog: Loaded, earlier: set[str]) -> Optional[str]:
    """A rule may name a new box: `new = something not using it`, once."""
    l = labels(rule.lhs)
    if len(l) != 1 or rule.lhs.num_vertices() != len(rule.lhs.inputs()) + len(rule.lhs.outputs()):
        return None
    new = l[0]
    c = constant(new)
    taken = prim_name(new) is not None or new in prog.defs or new in earlier
    if isinstance(c, Name):
        taken = taken or c.name in prog.defs or c.name in earlier
    elif c is not None:
        taken = True
    if taken:
        return None
    used = set(labels(rule.rhs))
    # everything on the right must have a meaning already, or be a box that is never given one
    for u in used:
        cu = constant(u)
        if u in PRIMS or u in prog.defs or u in earlier:
            continue
        if isinstance(cu, Name) and (cu.name in prog.defs or cu.name in earlier):
            continue
        if cu is not None and not isinstance(cu, Name):
            continue
        if cu is None and u != new and prim_name(u) is None and not any(labels(prog.state.rules[n].lhs) == [u] for n in prog.state.stated):
            continue
        return None
    return new


class TooSlow(Exception):
    pass


def within(seconds: float, fn: Callable[[], Any]) -> Any:
    if not hasattr(signal, 'setitimer'):
        return fn()

    def stop(*_: Any) -> None:
        raise TooSlow()
    old = signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return fn()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


EDGES = [2**31 - 1, 2**31, -2**31, 2**32, 2**63 - 1, -2**63, 255, -128]
BEYOND = [2**63, -2**63 - 1, 2**64 + 1, -2**64]     # numbers that a register cannot hold


def samples(rng: random.Random, n: int) -> Iterator[Any]:
    ops = ['fst', 'snd', 'add', 'eq', 'pairp', 'mul']

    def memory() -> Any:
        """Something at the small addresses, where the small numbers below point to."""
        mem: Any = 0
        for at in range(-8, 24, 8):
            mem = _poke(((at, 8), rng.getrandbits(64)), mem)
        return mem

    def value(depth: int) -> Any:
        r = rng.random()
        if depth == 0 or r < 0.45:
            return rng.choice([0, 0, 1, 1, 2, 3, 5, 7, -1])
        if r < 0.55:
            return rng.choice(['a', 'b'])
        if r < 0.65:
            return ('op', rng.choice(ops))
        if depth == 3 and r < 0.75:
            return memory() if r < 0.7 else rng.choice(EDGES)
        return (value(depth - 1), value(depth - 1))
    numbers = rng.random() < 0.3
    for _ in range(n):
        yield rng.choice([0, 1, 2, -1, -3, *EDGES, *BEYOND]) if numbers and rng.random() < 0.7 else value(3)


def short_lists(rng: random.Random, n: int) -> Iterator[Any]:
    """1 to 4 small numbers, as the state of a loop is: `samples` rarely gives one that a loop runs on."""
    for i in range(n):
        numbers = [rng.randrange(rng.choice([8, 40])) for _ in range(1 + i % 4)]
        x: Any = numbers.pop()
        while numbers:
            x = (numbers.pop(), x)
        yield x


def outcome(rt: Runtime, code: Any, x: Any) -> Any:
    try:
        return rt.run_code(code, x)
    except Stopped as e:
        return ('stop', e.args[0])


def numbers_in(prog: Loaded, rule: Rule) -> list[int]:
    """The numbers in a rule, and then those in the definitions that it uses."""
    found: dict[int, None] = {}
    seen: set[str] = set()
    todo = [rule.lhs, rule.rhs]
    while todo:
        for l in labels(todo.pop(0)):
            c = constant(l)
            if type(c) is int:
                found[c] = None
            elif (name := meant(l)) in prog.defs and name not in seen:
                seen.add(name)
                todo.append(prog.defs[name])
    return list(found)


def near(rng: random.Random, numbers: list[int], n: int, runs: int) -> Iterator[list[Any]]:
    """Inputs of 64 bits that are equal, or next to each other, or next to a number in the rule."""
    top = 2**63 - 1
    known = [k for k in numbers if -top <= k <= top - 1][:20] or [0]
    mostly = [*known[:4], 0]

    def one() -> int:
        return rng.choice([rng.choice(mostly), rng.choice(known), rng.randrange(-2**63, 2**63), rng.randrange(-300, 300),
                           rng.choice([top, -top - 1, 2**31, 2**32, -2**31])])
    for k in range(runs):
        given: list[Any]
        if k % 3 == 0:                        # all of them about the same
            v = one()
            given = [v + rng.choice([0, 1]) for _ in range(n)]
        elif k % 3 == 1:                      # about one of a few
            some = [one() for _ in range(3)]
            given = [rng.choice(some) + rng.choice([0, 0, 1, -1]) for _ in range(n)]
        else:                                 # each by itself
            given = [one() + rng.choice([0, 0, 1, -1]) for _ in range(n)]
        given = [max(-top - 1, min(top, v)) for v in given]
        if rng.random() < 0.2:                # and with memory, pairs or programs among them
            given = [x if rng.random() < 0.5 else v for x, v in zip(samples(rng, n), given)]
        yield given


def alike(rng: random.Random, n: int, runs: int) -> Iterator[list[Any]]:
    """Inputs taken from one to three values, pairs and symbols among them. Equal inputs are rare in `samples`, and `near` has mostly numbers; a rule such
    as "from u to u there is only u" is false only for two equal pairs, because a box for numbers reads a pair as 0."""
    small = [0, 0, 0, 1, 1, -1, 2, 3]
    forms = [(1, 2), (2, 1), (0, 0), (1, 0), ('a', 'b'), ((1, 2), 0), (0, (1, 2)), 'a', 'b']
    for _ in range(runs):
        pool = [rng.choice(small if rng.random() < 0.5 else forms) for _ in range(rng.randint(1, 3))]
        yield [rng.choice(pool) for _ in range(n)]


def lists(rng: random.Random, n: int, runs: int) -> Iterator[list[Any]]:
    """Programs, and lists of up to four items that end in 0. `samples` gives a program and such a list together once in many hundred times, and a rule
    such as "it is the same to turn a list round before `list.map`" is false only there."""
    programs = [*(('op', o) for o in ('fst', 'snd', 'pairp', 'add', 'sub', 'mul', 'eq', 'lt')), ('id', 0), ('const', 0), ('const', 1)]
    items = [0, 1, 1, 2, 3, 5, -1, 'a', (1, 2), (2, 1), (0, 3)]

    def one() -> Any:
        r = rng.random()
        if r < 0.4:
            return rng.choice(programs)
        if r < 0.9:
            x: Any = 0
            for _ in range(rng.choice([0, 1, 2, 2, 3, 3, 4])):
                x = (rng.choice(items), x)
            return x
        return rng.choice(items)
    for _ in range(runs):
        yield [one() for _ in range(n)]


def sized(rng: random.Random, numbers: list[int], n: int, runs: int) -> Iterator[list[Any]]:
    """Lists about as long as a number in the rule says, and trees that go on to both sides. The others have up to four items, and few pairs inside one another."""
    sizes = [k + d for k in numbers if 1 < k <= 100 for d in (-1, 0, 1)][:15] + [6, 10]

    def tree(depth: int) -> Any:
        return (tree(depth - 1), tree(depth - 1)) if depth else rng.choice([0, 1, 2])

    def one(k: int) -> Any:
        if k < 0:
            return tree(8)
        x: Any = 0
        for _ in range(k):
            x = (rng.choice([1, 2, 3]), x)
        return x
    for k in range(runs):
        size = [*sizes, -1][k % (len(sizes) + 1)]
        yield [one(size) if n == 1 or rng.random() < 0.6 else rng.choice([0, 1, 2, ('op', 'fst'), ('op', 'add')]) for _ in range(n)]


def grown(rng: random.Random, n: int, runs: int) -> Iterator[list[Any]]:
    """Inputs that get larger from one to the next, as QuickCheck does it: lists of up to `runs` / 2 items, trees with so many leaves in any shape, rows of
    pairs that go on to the left, numbers of that size, and programs made of others."""
    programs = [('op', o) for o in ('fst', 'snd', 'pairp', 'add', 'sub', 'mul', 'eq', 'lt')] + [('id', 0), ('const', 1)]

    def program(k: int) -> Any:
        if k < 2 or rng.random() < 0.4:
            return rng.choice(programs)
        return (rng.choice(['seq', 'fork']), (program(k // 2), program(k // 2)))

    def leaf(k: int) -> Any:
        return rng.randint(-k, k) if rng.random() < 0.9 else rng.choice(['a', (1, 2), 0])

    def tree(k: int) -> Any:
        if k < 2:
            return leaf(3)
        left = rng.randint(1, k - 1)
        return (tree(left), tree(k - left))

    def one(k: int) -> Any:
        r = rng.random()
        if r < 0.25:
            return program(min(k, 8))
        if r < 0.7:
            x: Any = 0
            for _ in range(rng.choice([k, k, rng.randint(0, k)])):
                x = (leaf(k), x)
            return x
        if r < 0.8:
            return tree(k)
        if r < 0.87:
            x = leaf(k)
            for _ in range(k):
                x = (x, leaf(3))
            return x
        return leaf(k)
    for k in range(runs):
        yield [one(k // 2 + 1) for _ in range(n)]


def smaller(x: Any) -> Iterator[Any]:
    """Values that are simpler than this one, the simplest first."""
    if type(x) is tuple:
        if type(x[0]) is str:                  # a program stays whole
            return
        yield 0
        yield x[0]
        yield x[1]
        yield from ((x[0], y) for y in smaller(x[1]))
        yield from ((y, x[1]) for y in smaller(x[0]))
    elif x != 0:
        yield 0
        if type(x) is int and abs(x) > 1:
            yield from (x // 2 if x > 0 else -(-x // 2), x - 1 if x > 0 else x + 1)


def shortest(args: list[Any], breaks: Callable[[list[Any]], bool], tries: int = SMALLER) -> list[Any]:
    """The same failure on smaller inputs: takes a smaller value for one input as long as the rule stays false."""
    found = True
    while found and tries > 0:
        found = False
        for i, x in enumerate(args):
            for y in smaller(x):
                tries -= 1
                if tries < 0:
                    break
                if breaks(new := [*args[:i], y, *args[i + 1:]]):
                    args, found = new, True
                    break
            if found:
                break
    return args


def packed(args: list[Any]) -> Any:
    x: Any = args[-1] if args else 0
    for a in reversed(args[:-1]):
        x = (a, x)
    return x


def coded(prog: Loaded, rule: Rule) -> list[Any]:
    """Both sides of a rule as programs. Raises ProgramError if one has no meaning."""
    tr = Translator(prog)
    tr.kinds()
    # any definition will do as the "caller": it only affects how calls are marked
    tr.comp_branch.setdefault('?', -1)
    return [tr.translate('?', g) for g in (rule.lhs, rule.rhs)]


class NoAnswer:
    """What a program gives that has not ended after SECONDS, or that needs too much memory."""


def answer(rt: Runtime, code: Any, x: Any, seconds: float = SECONDS) -> Any:
    try:
        return within(seconds, lambda: outcome(rt, code, x))
    except (TooSlow, RecursionError):
        return NoAnswer


def try_rule(prog: Loaded, rt: Runtime, rule: Rule, runs: int = RUNS, close: int = NEAR) -> tuple[str, str]:
    """Run both sides: 'false', 'held', 'slow' if they gave the same but on some input only one of them gave an
    answer in time, 'endless' if that is all there is, or 'unknown'.
    That a rule held is a test, not a proof."""
    try:
        sides = coded(prog, rule)
    except ProgramError as e:
        return 'unknown', str(e)
    n = len(rule.lhs.inputs())
    rng = random.Random(0)
    done = slow = 0
    endless = ''
    inputs: Iterator[list[Any]] = (list(samples(rng, n)) for _ in range(runs if n else 1))
    if n:
        numbers = numbers_in(prog, rule)
        inputs = chain(inputs, alike(random.Random(3), n, ALIKE), lists(random.Random(4), n, LISTS), sized(random.Random(5), numbers, n, SIZED),
                       grown(random.Random(6), n, GROWN), near(random.Random(1), numbers, n, close))
    for args in inputs:
        x = packed(args)
        try:
            wait = SECONDS if not slow else SECONDS / 20         # most rules on large numbers count up to them, so don't wait each time
            left = answer(rt, sides[0], x, wait)
            right = answer(rt, sides[1], x, wait) if left is not NoAnswer or not slow else left
            if not slow and (left is NoAnswer) != (right is NoAnswer):
                if left is NoAnswer:
                    left = answer(rt, sides[0], x, AGAIN)
                else:
                    right = answer(rt, sides[1], x, AGAIN)
        except RunError:
            continue
        given = show_inputs(args, 80) or 'no input'
        if left is NoAnswer or right is NoAnswer:
            slow += 1
            if left is not right and slow == 1:
                endless = f'on {given} one side gives {show_value(right if left is NoAnswer else left, 80)}, and the other has not ended after {AGAIN:g} s'
            if slow == 20:
                break
            continue
        done += 1
        if left != right:
            def breaks(other: list[Any]) -> bool:
                try:
                    a, b = (answer(rt, side, packed(other), SECONDS / 20) for side in sides)
                except RunError:
                    return False
                return a is not NoAnswer and b is not NoAnswer and a != b
            args = shortest(args, breaks)
            given = show_inputs(args, 80) or 'no input'
            left, right = (answer(rt, side, packed(args), AGAIN) for side in sides)
            return 'false', f'on {given} the sides give {show_value(left, 80)} and {show_value(right, 80)}'
    return ('slow' if done else 'endless', endless) if endless else ('held', '') if done else ('unknown', '')


# ------------------------------------------------------------ programs that may not end

# Rules such as run_ite, induction_nat and induction_list run a program on one side only. They hold for programs that end, so
# the proof has to say which program it is. They are not found by their names, but by giving them programs that stop.
# the inputs of these boxes that are run as programs
PROGRAMS = {'run': 1, 'checked': 1, 'nat.where': 3, 'nat.holds': 3, 'nat.steps': 3, 'nat.step': 2,
            'list.where': 3, 'list.holds': 3, 'list.steps': 3, 'list.step': 2}


# These stop on some inputs only. A side that runs a program on one more input than the other is not seen with a program that always stops
SOMETIMES = [('if', (('op', 'fst'), (('op', 'fst'), ('op', 'stop')))), ('if', (('op', 'snd'), (('op', 'fst'), ('op', 'stop'))))]


def runs_on_one_side(prog: Loaded, rt: Runtime, rule: Rule, runs: int = 200) -> bool:
    """Whether some program is run by one side and not by the other. The programs given here leave with `stop`, and that shows."""
    try:
        sides = coded(prog, rule)
    except ProgramError:
        return False
    n, rng = len(rule.lhs.inputs()), random.Random(2)

    def stops(code: Any, x: Any) -> Optional[bool]:
        try:
            within(SECONDS, lambda: rt.run_code(code, x))
        except Stopped:
            return True
        except (TooSlow, RecursionError, RunError):
            return None
        return False

    def value() -> Any:
        r = rng.random()
        if r < 0.5:
            return rng.choice([('op', 'stop'), ('op', 'stop'), ('op', 'fst'), ('op', 'add'), ('op', 'snd'), *SOMETIMES])
        return rng.randrange(-1, 4) if r < 0.9 else (value(), value())
    for _ in range(runs):
        x = packed([value() for _ in range(n)])
        if {stops(code, x) for code in sides} == {True, False}:
            return True
    return False


def one_sided(prog: Loaded, names: set[str]) -> set[str]:
    """Those of these rules that run a program on one side only. That erasing a result is one of them is judged by itself."""
    rt = Runtime(prog)
    running = {'run', 'checked'}
    grown = True
    while grown:
        more = {n for n, g in prog.defs.items() if n not in running and running & {meant(l) for l in labels(g)}}
        running |= more
        grown = bool(more)
    st = prog.state
    return {n for n in names if n in st.stated and running & {meant(l) for g in (st.rules[n].lhs, st.rules[n].rhs) for l in labels(g)}
            and not by_form(st.rules[n]) and erases(st.rules[n]) is None and runs_on_one_side(prog, rt, st.rules[n])}


def is_run_ite(rule: Rule) -> bool:
    d = Diagram(4)
    f = d.box('ite', d.inputs[:3])[0]
    left = d.graph([d.box('run', [f, d.inputs[3]])[0]])
    d = Diagram(4)
    c, a, b, x = d.inputs
    return same(rule, left, d.graph([d.box('ite', [c, d.box('run', [a, x])[0], d.box('run', [b, x])[0]])[0]]))


INPUT = 'runs a program that it gets, and that one may never end'


def erases(rule: Rule) -> Optional[Graph]:
    """If the rule says that erasing the results of some boxes is erasing their inputs: those boxes, without the `del`s."""
    l, r = rule.lhs, rule.rhs
    if l.outputs() or r.outputs() or set(labels(r)) - {'del'} or r.num_edges() != len(r.inputs()) or set(labels(l)) <= {'del'}:
        return None
    return opened(l)


def opened(g: Graph) -> Graph:
    """The same boxes, giving also what they erase."""
    g = g.copy()
    gone = []
    for e in list(g.edges()):
        if str(g.edge_data(e).value) == 'del':
            v = g.source(e)[0]
            g.remove_edge(e)
            if v not in g.inputs():
                gone.append(v)
    g.set_outputs([*g.outputs(), *gone])
    return g


def part(g: Graph, v: int, place: tuple[int, ...]) -> tuple[Graph, int]:
    """The same boxes, and the wire with the part of v that is at this place: 0 is the first half of a pair, 1 the second."""
    g = g.copy()
    for k in place:
        w = g.add_vertex()
        g.add_edge([v], [w], ('snd' if k else 'fst'))
        v = w
    return g, v


class Endings:
    """Which boxes may be erased: `f ; del = del` says that f ends on every input, because erasing its result is then the
    same as never running it. With a program that runs forever, that proves 0 = 1."""

    def __init__(self, prog: Loaded) -> None:
        self.prog = prog
        self.runs_both: dict[str, bool] = {}
        st = prog.state
        self.tr = Translator(prog)
        self.tr.kinds()
        self.tr.comp_branch.setdefault('?', -1)
        self.codes = dict(prog.codes)
        graphs = dict(prog.defs)
        for name in st.stated:            # a proof file introduces a new box by an equation
            rule = st.rules[name]
            left = labels(rule.lhs)
            if len(left) == 1 and rule.lhs.num_vertices() == len(rule.lhs.inputs()) + len(rule.lhs.outputs()) \
                    and prim_name(left[0]) is None and len(rule.lhs.outputs()) == 1 \
                    and (constant(left[0]) is None or isinstance(constant(left[0]), Name)) \
                    and meant(left[0]) not in graphs and left[0] not in labels(rule.rhs):
                graphs[meant(left[0])] = rule.rhs
        # the boxes that a proof file introduces mean something only here
        self.tr.defs = graphs
        self.tr.cyclic = set(self.tr.cyclic) | (set(graphs) - set(prog.defs))
        hidden = {}
        for name, g in graphs.items():
            try:
                if name not in self.codes:
                    self.codes[name] = self.tr.translate('?', g)
                if 'del' in labels(g):
                    hidden[name] = self.tr.translate('?', opened(g))
            except (ProgramError, KeyError):
                pass
        self.codes.update(folds.known(graphs))
        self.bad, self.needs = erasable(self.codes, hidden)

    def blame(self, g: Graph) -> str:
        """Why these boxes may not be erased, or ''."""
        for l in labels(g):
            if constant(l) is None and prim_name(l) is None and l not in self.codes:
                return ''                 # a box without a meaning: the rule is what is said about it
        try:
            code = self.tr.translate('?', g)
        except (ProgramError, KeyError):
            return ''
        boxes = [l for l in labels(g) if l in self.codes]
        if len(boxes) == 1 and boxes[0] in self.bad:
            return self.bad[boxes[0]]
        needs, why = look(code, self.codes, self.needs, self.bad)
        return why or (INPUT if needs else '')

    def one_side(self, g: Graph, rule: Rule) -> str:
        """Why this rule, which runs a program on one side only, can't be used on this diagram, or ''."""
        of_rule = {*labels(rule.lhs), *labels(rule.rhs)}
        for e in g.edges():
            label, given = str(g.edge_data(e).value), g.source(e)
            if label in PROGRAMS:
                wires: list[tuple[int, tuple[int, ...]]] = [(v, ()) for v in given[:PROGRAMS[label]]]
            elif label not in of_rule:
                continue
            elif label in self.bad:
                return f'calls {label}, which {self.bad[label]}'
            else:                         # inputs are packed as (0 . (1 . 2)), and `needs` has the places that are run
                last = len(given) - 1
                wires = []
                for p in sorted(self.needs.get(label, ())) if given else ():
                    i = min(next((i for i, k in enumerate(p) if k == 0), len(p)), last)
                    wires.append((given[i], p[i + (i < last):]))
            for v, place in wires:
                inside, v = part(g, v, place) if place else (g, v)
                if why := self.program(inside, v):
                    return why
        return ''

    def program(self, g: Graph, v: int, run: bool = True) -> str:
        """Why the program on this wire is not known to end, or ''. With run=False: why what makes the value on this wire is not."""
        g = g.copy()
        above, todo = set(), [v]
        while todo:
            for e in g.in_edges(todo.pop()):
                if e not in above:
                    above.add(e)
                    todo += g.source(e)
        for e in list(g.edges()):
            if e not in above:
                g.remove_edge(e)
        g.set_outputs([v])
        try:
            code = self.tr.translate('?', g)
        except (ProgramError, KeyError) as e:
            if run:
                return f'has no meaning here ({e})'
            return next((self.bad[l] for l in labels(g) if l in self.bad), '')
        needs, why = look(code, self.codes, self.needs, self.bad, run=run)
        return why or (INPUT if needs else '')

    def thrown_away(self, g: Graph) -> str:
        """Why this diagram erases something not known to end, or ''."""
        return next((why for e in g.edges() if str(g.edge_data(e).value) == 'del'
                     if (why := self.program(g, g.source(e)[0], run=False))), '')

    def chosen(self, g: Graph) -> bool:
        """Is one of the two answers that an `ite` chooses from not known to end?"""
        return any(self.program(g, v, run=False) for e in g.edges() if str(g.edge_data(e).value) == 'ite' for v in g.source(e)[1:])

    def eager(self, g: Graph) -> set[str]:
        """The definitions that this diagram can reach and that run both programs that an `ite` chooses from."""
        seen: set[str] = set()
        todo = [g]
        while todo:
            for name in {meant(l) for l in labels(todo.pop())} & set(self.tr.defs) - seen:
                seen.add(name)
                todo.append(self.tr.defs[name])
        for name in seen - set(self.runs_both):
            self.runs_both[name] = self.chosen(self.tr.defs[name])
        return {name for name in seen if self.runs_both[name]}


def judge_endings(prog: Loaded, rep: FileReport, used: set[str]) -> None:
    st = prog.state
    here = {n for n in st.stated if st.where[n][0] == prog.path}
    claims = {n: g for n in st.stated if n in here | used and (g := erases(st.rules[n])) is not None}
    parts: list[tuple[str, RewritePart | ApplyTacticPart]] = []
    for p in st.parts:
        if isinstance(p, (RewritePart, ApplyTacticPart)):
            parts.append((prog.path, p))
    for name in used & set(st.imported_proofs):
        parts += [(st.where[name][0], p) for p in st.steps_of(name) if isinstance(p, (RewritePart, ApplyTacticPart))]
    named = {str(a).removeprefix('-') for _, p in parts for a in p.tactic_args}
    one = one_sided(prog, named)
    steps = [(f, p) for f, p in parts if one & {str(a).removeprefix('-') for a in p.tactic_args}]
    if not claims and not steps:
        return
    ends = Endings(prog)
    for n, g in claims.items():
        if why := ends.blame(g):
            what = ' ; '.join(l for l in labels(g) if l != 'copy')
            rep.errors.append((*st.where[n], f'rule {n} erases {what}, which is not known to end: it {why}'))
    # `run_ite` runs both programs and then takes one answer. That is still right for a program that may never end if we read
    # `ite` as working out only the answer it takes. Read so, a rule is right as long as nothing that may never end is erased.
    # Both readings are the same where no `ite` chooses from such an answer, so only the other steps are looked at.
    lazy = []
    for f, p in steps:
        for rule in [str(a) for a in p.tactic_args if str(a).removeprefix('-') in one]:
            meaning = st.rules[rule.removeprefix('-')]
            why = next((why for g in st.sides(p) if (why := ends.one_side(g, meaning))), '')
            if not why:
                continue
            if is_run_ite(meaning):
                lazy.append(why)
                continue
            rep.errors.append((f, p.line, f'{rule} only holds for programs that end, and the one in this step {why}'))
    # A theorem that says so itself would call two programs equal of which only one ends, as `{ite(b, F, G)} x` and `ite(b, {F} x, {G} x)`
    for name in dict.fromkeys(p.name for _, p in parts if p.name in st.rules) if lazy else []:
        l, r = st.rules[name].lhs, st.rules[name].rhs
        if ends.chosen(l) or ends.chosen(r) or ends.eager(l) != ends.eager(r):
            rep.errors.append((*st.where[name], f'{name} uses run_ite, and one of its sides runs both programs that an `ite` chooses from: '
                               'that one may never end where the other side does'))
    for f, p in parts if lazy else []:
        if any(ends.chosen(g) for g in st.sides(p)) and (why := next((why for g in st.sides(p) if (why := ends.thrown_away(g))), '')):
            rep.errors.append((f, p.line, 'this step erases what an `ite` or a `del` does not need, but it may never end: it ' + why))


def meant(label: str) -> str:
    """The definition that a box calls or quotes."""
    c = constant(label)
    return str(c.name) if isinstance(c, Name) else label


# ------------------------------------------------------------ X_proof.chyp speaks about X.chyp

def link(proof: Loaded, rep: FileReport) -> None:
    """Every definition in X.chyp must be the statement of a proved theorem X_def."""
    path = proof.path[:-len(PROOF_SUFFIX)] + '.chyp'
    if not os.path.exists(path):
        rep.errors.append((proof.path, 0, f'there is no {os.path.basename(path)} for this proof to be about'))
        return
    prog = load(path)
    if errors := [e for e in prog.errors if CANNOT_RUN not in e[2]]:
        rep.errors += errors
        return
    good = {p.name for p in rep.proofs if p.ok}
    stated = {**proof.state.rules, **proof.state.theorems}
    mine = {n: g for n, g in prog.defs.items() if prog.state.where[n][0] == path}
    for name, g in mine.items():
        thm = stated.get(name + '_def')
        want = box_graph(name, len(g.inputs()), len(g.outputs()))
        if name in proof.defs and find_iso(proof.defs[name], g):
            continue
        if name + '_def' not in good or thm is None:
            rep.errors.append((proof.path, 0, f'no proved theorem {name}_def for the definition of {name}'))
        elif name in proof.defs or not same(thm, want, g):
            rep.errors.append((proof.path, 0, f'theorem {name}_def does not state the definition of {name} in {os.path.basename(path)}'))
    base = os.path.basename(path)
    if rep.assumed:
        return
    rep.covers = base
    whole = stated.get(base[:-len('.chyp')] + '_meaning')
    if whole is not None and base[:-len('.chyp')] + '_meaning' in good:
        rep.meaning = f'{term(whole.lhs)} = {term(whole.rhs)}'


def quick(fn: Callable[[], Any]) -> Any:
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(max(old, 6000))
    try:
        return fn()
    finally:
        sys.setrecursionlimit(old)
