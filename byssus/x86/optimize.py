"""Optimize an assembly diagram with chyp rewrite rules.

Every step rewrites the diagram with one named rule, at a place that the chyp
kernel's own matcher found. The rules come from laws.chyp and x86/optimize.chyp.
For constants and definitions there are too many to list, so this file writes
the instances a diagram calls for (`x86_sub64_n.5_n.1`, `drop_x86_mul64`, ...)
and hands them to the same matcher. The steps, kept, are the proof.
"""
from __future__ import annotations

import hashlib
import os
import re
from collections import Counter
from typing import Any, Callable, Iterator, Optional

from ..backed import as_list
from ..diagram import Diagram, Unsupported, box_graph, term
from ..kernel.graph import Graph
from ..kernel.matcher import find_iso
from ..kernel.rule import Rule
from ..kernel.state import module_filename
from ..loader import LIBRARY, Loaded, library, prim_name, topological
from ..numbers import magic, power_of_two
from ..prove import ProofFailed, Step, by_lines, until
from ..rewriter import LAWS, Part, Rewriter, Try, build, names, pieces, redraw, stages
from . import walks
from .choices import Choices
from .decide import CUTS as SPANS, within
from .idioms import Idioms
from .memory import STORES, Memory
from .multiples import Multiples
from .parted import parted, stored_at
from .paths import DECIDED, PARITY, Paths
from .ranges import Ranges, digest, inside
from .sums import SUMS, box_at, next_known, next_last, next_shifts, parts, tree
from .terms import join, meet, pair
from .words import Words
from .xors import Xors

MAX_SLOTS = 64
COMPARE = ('x86_equal', 'x86_less', 'x86_below', 'x86_equal32', 'x86_less32', 'x86_below32', 'x86_not')
CUTS = ('x86_low8', 'x86_zero8', 'x86_low16', 'x86_zero16', 'x86_low32', 'x86_zero32')
COSTS = {'x86_add32': 2, 'x86_sub32': 2, 'x86_mul32': 2}      # and a widening, when written as assembly
SEARCH = 'x86/arithmetic/widen.chyp'
PRODUCTS = 'x86/arithmetic/digits.chyp'
EQUAL = ('x86/shift/equal.chyp', 'x86/logical/equal.chyp')
KNOWN = {'xor_same', 'xor_same_r', 'xor_same_low', 'xor_same_low_r', 'xor_same_low32', 'xor_same_low32_r', 'xor_low32', 'xor_zero_low32', 'sub_is_0', 'low_rem',                                  # used by xors.py
         'known_times_times', 'known_plus_times', 'known_minus', 'known_shift', 'or_as_sum',      # used by `multiples`
         *(f'join_{n}{b}' for n in ('or', 'add', 'xor') for b in (32, 64))}                       # and by `joined`
FACTS = {'add64_low', 'sub64_low', 'mul64_low', 'mul64_add', 'mul64_add_r', 'mul64_regroup', 'sub64_as_sum',
         'law_mul_add', 'law_sub', 'law_shl'}                         # only used in proofs
DIVISIONS = {'x86_div': 'div', 'x86_rem': 'rem', 'x86_udiv64': 'udiv', 'x86_urem64': 'urem'}
SIGNS = {'x86_wide32': 'x86_sar32', 'x86_wide64': 'x86_sar64'}      # the upper half before a division
LATE = ('x86/arithmetic/carry.chyp', 'x86/bit/optimize.chyp', 'x86/transfer/optimize.chyp')               # tried when known numbers have been worked out
RECENT = {'x86/bit/count.chyp': 2, 'x86/bmi/optimize.chyp': 3}              # late too, from this x86-64 version on: --march
SHORT = 'x86/arithmetic/division32.chyp'         # used by `short_divisions`
OTHERS = (SHORT, 'x86/memory/overlap.chyp', 'x86/flags/choices.chyp', 'x86/flags/ranges.chyp', 'x86/flags/paths.chyp', 'x86/flags/parity.chyp')      # for the files of those names
BY_RULES = {f'{n}_by_{w}' for n in DIVISIONS.values() for w in ('magic', 'shift', 'mask', 'div')} | {'rem_is_0', 'urem_is_0', 'rem_is_0_mask'}      # by `divisions`
MIN_MAX = [f'x86_{m}64' for m in ('min', 'max', 'umin', 'umax')]
ORDERING = {'xor_assoc', 'xor_comm', 'xor_swap', 'mul_comm', 'uhigh_comm', 'high_comm',
            'sum64_assoc', 'sum64_comm', 'sum64_swap', 'mulu_comm', 'or_comm'}      # used by `arranged`
MAX_FOUND = 200
COMMUTES = {'x86_mul64': 'mul_comm', 'x86_high64': 'high_comm', 'x86_uhigh64': 'uhigh_comm', 'x86_mulu32': 'mulu_comm', 'x86_or': 'or_comm'}
REGROUPS = {'x86_xor': 'xor', 'x86_add64': 'sum64'}      # these also regroup: sum64_assoc, ...
JOINS = {'x86_or': 'or_comm', 'x86_xor': 'xor_comm', 'x86_add64': 'sum64_comm'}      # which join two shifts, and turn around
MOST_CHOICES = 4                # tests that are written as choices
MOST_BLOCKS = 200                # definitions, one for each instruction
LONGEST_TEST = 6                # instructions of a loop's test, which is written twice; moves are not counted
MAX_PIECES = 8                  # in a rule that is used backwards


class Widen(Exception):
    """A loop's input holds a constant that is not the same every time."""


def rule_files(folder: str) -> list[str]:
    """The files with rules: those that x86/optimize.chyp imports, and itself."""
    path = os.path.join(library(folder), 'x86', 'optimize.chyp')
    if not os.path.exists(path):
        return []
    with open(path) as f:
        found = re.findall(r'^import\s+([\w.]+)', f.read(), re.M)
    names = [n.removeprefix(LIBRARY + '.') for n in found]
    return [module_filename(n, '') for n in names if n not in ('x86', 'laws', 'x86.memory.laws')] + ['x86/optimize.chyp']


def named(path: str, folder: str) -> str:
    """The name of a file, as `rule_files` gives it: from the library, or else from the program directory."""
    name = os.path.relpath(path, library(folder))
    return os.path.relpath(path, folder) if name.startswith(os.pardir) else name


def cost(g: Graph) -> int:
    """About how many instructions a diagram takes."""
    return sum(COSTS.get(box, 1) * n for box, n in names(g).items() if box.startswith('x86_'))


TURNS = ('x86_xor', 'x86_and', 'x86_or', 'x86_add64', 'x86_mul64', 'x86_uhigh64', 'x86_equal')       # operands may change places


class Optimizer(Rewriter, Memory):
    imports = ('lib.x86.optimize', 'lib.x86')          # what the proof and the new program need

    def __init__(self, prog: Loaded, source: str, known: list[Any], out: str,
                 pointers: Optional[list[int]] = None, data: str = '', version: int = 1) -> None:
        super().__init__(prog, source, out)
        self.known = known
        # With pointers, memory is the first input, and these arguments (from 1) point into it.
        self.pointers = pointers
        self.data = data                     # the box that puts the files' tables in that memory
        self.ordered = pointers is not None  # put operands that may change places in one order
        self.choosing, self.chosen = True, False       # write tests as choices where that may be done, and whether that was done
        self.searching = True              # try the rules of x86/arithmetic/widen.chyp
        self.widening = False              # or use them wherever they match: not cheaper, but always the same form
        self.by_digits = False             # open products with the rules of x86/arithmetic/digits.chyp
        # the rules of x86/optimize.chyp and of the files it imports, in that order, stated or proved
        folder = os.path.dirname(prog.path)
        files = rule_files(folder)
        here = [(files.index(f), n) for n in prog.state.rules if n in prog.state.where
                and (f := named(prog.state.where[n][0], folder)) in files and not n.endswith('_def')]
        self.order = LAWS + [n for k, n in sorted(here, key=lambda r: r[0]) if files[k] not in (SEARCH, PRODUCTS, *EQUAL, *LATE, *RECENT, *OTHERS) and n not in ORDERING | KNOWN | FACTS | BY_RULES]
        self.products = [n for k, n in here if files[k] == PRODUCTS]
        self.openings = [n for k, n in here if files[k] == SEARCH]
        self.late = [n for f in (*LATE, *(f for f, v in RECENT.items() if v <= version)) for k, n in here if files[k] == f]
        self.short = [n for k, n in here if files[k] == SHORT]
        self.choices, self.ranges, self.paths, self.words = Choices(self), Ranges(self), Paths(self), Words(self)
        self.idioms, self.xors, self.divides = Idioms(self), Xors(self), Multiples(self)
        self.same_form = [n for k, n in here if files[k] in EQUAL]
        self.needless: set[str] = set()    # what ends with a test whose two sides give the same
        self.loop_starts = self.headers()
        self.open: set[tuple[str, tuple[int, ...]]] = set()    # places in a loop's input that vary
        self.slots: dict[tuple[str, tuple[int, ...]], set[tuple[str, str]]] = {}   # stores that a loop's memory has

    def for_equality(self) -> None:
        """Bring programs to one form that can be compared, instead of a cheap one."""
        self.ordered = self.widening = True
        self.openings = [*self.openings, *(n for n in self.same_form if n.endswith('_wide'))]
        self.order = [*self.order, *(n for n in self.same_form if not n.endswith('_wide') and n not in KNOWN)]

    # --- the whole job
    def run_rules(self) -> None:
        """Rewrite until only new definitions are left: one for the function, one
        for each loop that stays, and two for each test that stays."""
        while True:
            try:
                self.attempt()
                return
            except Widen:
                pass       # a loop was entered with another constant than before

    def attempt(self) -> None:
        self.parts, self.loops = [], {}
        self.rules, self.gens, self.support = dict(self.first_rules), {}, []
        self.values, self.meaning, self.needs = {}, {}, {}
        self.arguments = self.lemma_steps = 0
        self.divides.seen.clear()
        self.inside = False                # a block, rather than the whole program
        n = len(self.defs[self.source].inputs())
        left = n - len(self.known) - self.fixed(n)
        d = Diagram(left)
        # a whole memory is one constant
        known = [d.box(self.const_label(v), [])[0] if isinstance(v, tuple) else d.value(v) for v in self.known]
        g = d.graph(d.box(self.source, self.given(d, known, n)))
        self.whole = g
        self.gen(self.out, left, 1)
        self.add_rule(self.out + '_spec', box_graph(self.out, left, 1), g)
        self.todo: list[tuple[str, int]] = [(self.out, left)]
        while self.todo:
            self.define(*self.todo.pop())
        if found := {n for n in self.alike() if n not in self.needless}:
            self.needless |= found
            raise Widen
        self.result = self.parts[0].body

    def fixed(self, count: int) -> int:
        """How many inputs are filled in, besides the known ones."""
        return 0

    def given(self, d: Diagram, known: list[int], count: int) -> list[int]:
        """What the function gets: its `count` inputs."""
        if self.pointers is None:
            return known + d.inputs
        args = [d.box(self.data, [d.inputs[0]])[0] if self.data else d.inputs[0], *known, *d.inputs[1:]]
        for i in self.pointers:
            if 0 < i < len(args):            # not one that the function does not use
                args[i] = d.box('x86_apart', [args[i]])[0]
        return args

    def define(self, name: str, inputs: int) -> None:
        """Rewrite what the new box `name` means until nothing applies, and cut the
        result off at a test that nothing decides or at the start of a loop."""
        start = box_graph(name, inputs, 1)
        steps = [(self.rules[name + '_spec'].rhs.copy(), name + '_spec')]
        looping = any(name == n for n, _ in self.loops.values())
        if looping:
            self.open_header(steps)
        self.settle(steps)
        self.arrange_operands(steps)
        apart = False
        while header := self.header(steps[-1][0]):
            # go round once more; if that ends at an unknown test, keep the loop
            ahead = list(steps)
            self.open_header(ahead)
            self.settle(ahead)
            # a test before the loop may answer one inside it, for the first time round: that one is written apart, once
            shown = any(rule in DECIDED for _, rule in ahead[len(steps):])
            if shown and apart or self.undecided(ahead[-1][0]) and not shown:
                break
            steps, apart = ahead, apart or shown
        if header:
            self.arrange(steps, header)
            header = self.header(steps[-1][0])
        elif self.undecided(steps[-1][0]) and not self.one_answer(steps, name) and self.choosing:
            self.as_choice(steps)
        if self.searching:
            self.explore(steps)
        if self.by_digits:
            self.open_products(steps)
        self.arrange_operands(steps)
        while box := next((b for b in MIN_MAX if b in names(steps[-1][0])), None):      # there is no instruction for these
            steps.append((self.apply(steps[-1][0], box + '_def', None), box + '_def'))
        header = self.header(steps[-1][0])
        if not header and self.paths.bits and (bit := self.paths.cut_first(steps[-1][0])) is not None:
            steps.append((self.apply(steps[-1][0], '-bit_low64', bit), '-bit_low64'))
        g = self.tidy(steps[-1][0], steps)
        if header:
            goal = self.cut_loop(g, header)
        elif self.undecided(g):
            goal = self.cut_test(g, name)
        else:
            self.parts.append(Part(name, start, steps, [], g))
            return
        back: list[Step] = []
        g = self.tidy(self.apart_cuts(g, steps), steps)
        if header:
            goal = self.skip_cuts(goal, back)
        end = self.close(back[-1][0] if back else goal, back)
        if not find_iso(end, g):
            raise ProofFailed(f'{name}: the two sides end up different:\n  {term(g)}\n  {term(end)}')
        self.parts.append(Part(name, start, steps, back, goal))

    def alike(self) -> Iterator[str]:
        """The new definitions that end with a test, where both sides give the same whatever they are given."""
        bodies = {p.name: p.body for p in self.parts}
        for p in self.parts:
            sides = [bodies[n] for l in names(p.body) if (n := l.removeprefix('quote.')) in bodies and n != l]
            if self.undecided(p.body) and len(sides) == 2 and len(names(sides[0])) == 2 and names(sides[0])['del'] and find_iso(*sides):
                yield p.name

    def one_answer(self, steps: list[Step], name: str) -> bool:
        """Do without the test at the end, if both sides give the same once each knows what the test has shown. To compare
        programs this is tried always, and otherwise after the two sides were found to be alike."""
        if not (name in self.needless or self.widening) or not self.paths.on or not self.ends_soon(steps[-1][0]):
            return False
        before = dict(self.rules), dict(self.gens), list(self.support), list(self.todo), self.arguments, self.lemma_steps
        ahead = list(steps)
        g = self.tidy(ahead[-1][0], ahead)
        goal = self.cut_test(g, name)
        news = [n for n, _ in self.todo[len(before[3]):]]
        g = self.tidy(self.apart_cuts(g, ahead), ahead)
        back: list[Step] = []
        if self.shown and find_iso(self.close(goal, back), g):
            for (_, r), h in zip(back[::-1], [*(h for h, _ in back[-2::-1]), goal]):
                ahead.append((h, r[1:] if r.startswith('-') else '-' + r))
            for r in ('run_ite', *(r for n in news for r in (self.run_quote(n), n + '_spec'))):
                ahead.append((self.apply(ahead[-1][0], r, None), r))
            self.settle(ahead)
            while h := next(self.results(ahead[-1][0], '-x86_choose_def'), None):
                ahead.append((h, '-x86_choose_def'))
                self.settle(ahead)
            left = names(ahead[-1][0])
            if not any(b in ('run', 'ite', 'x86_choose') or b.startswith(('quote.', 'x86_when_')) for b in left):
                del self.todo[len(before[3]):]
                steps[:] = ahead
                return True
        self.rules, self.gens, self.support, self.todo, self.arguments, self.lemma_steps = before
        return False

    def as_choice(self, steps: list[Step]) -> None:
        """Do both sides of a test and choose, instead of going one way, where both sides only give values that are there
        already. To compare programs, always, so that it does not matter which of the two a compiler wrote."""
        ahead = list(steps)
        for _ in range(MOST_CHOICES):
            g = ahead[-1][0]
            if not self.ends_soon(g):
                return
            ahead.append((self.apply(g, 'run_ite', None), 'run_ite'))
            self.settle(ahead)
            if 'run' not in names(ahead[-1][0]):
                break
        while 'run' not in names(ahead[-1][0]) and (h := next(self.results(ahead[-1][0], '-x86_choose_def'), None)):
            ahead.append((h, '-x86_choose_def'))
            self.settle(ahead)
        g = ahead[-1][0]
        more = names(g) - names(steps[-1][0])
        if 'run' in names(g) or any(b.startswith('quote.') or b in self.defs and b in self.loop_starts for b in names(g)) or not self.widening and any(
                box.startswith('x86_') and box not in (*COMPARE, 'x86_choose', 'x86_low64', *CUTS) or box in ('cons', 'ite') for box in more):
            return
        asked = [frozenset(self.uncut_origin(g, v) for v in g.source(e)) for e in g.edges() if str(g.edge_data(e).value) in COMPARE]
        if not self.widening and len(set(asked)) < len(asked):
            return                           # what one test says may decide the other, which paths.py sees
        steps[:] = ahead
        self.chosen = True

    def uncut_origin(self, g: Graph, v: int) -> Any:
        box, e = self.choices.maker(g, v)
        return self.choices.origin(g, g.source(e)[0] if box == 'x86_low64' or box in CUTS else v)

    def ends_soon(self, g: Graph) -> bool:
        """Whether the two programs of a test have no loop and are short."""
        todo = [b[6:] for b in names(g) if b.startswith('quote.')]
        seen: set[str] = set()
        while todo:
            n = todo.pop()
            if n in self.loop_starts or len(seen) > MOST_BLOCKS:
                return False
            if n in seen or n not in self.defs:
                continue
            seen.add(n)
            todo += [b for b in (l.removeprefix('quote.') for l in names(self.defs[n])) if b in self.defs and not b.startswith('x86')]
        return True

    def open_products(self, steps: list[Step]) -> None:
        """Rewrite 64-bit products as vector code has to work them out, from 32-bit ones."""
        self.order += self.products
        try:
            self.settle(steps)
        finally:
            del self.order[-len(self.products):]

    def explore(self, steps: list[Step]) -> None:
        """Try the rules of x86/arithmetic/widen.chyp at every place where they match, one after
        the other, simplifying in between. Keep the cheapest diagram that turns up."""
        while self.widening:
            h, rule = next(((h, r) for r in self.openings for h in self.results(steps[-1][0], r)), (None, ''))
            if h is None:
                return
            steps.append((h, rule))
            self.settle(steps)
        first = steps[-1][0]
        seen = [first]
        todo: list[tuple[Graph, list[Step]]] = [(first, [])]
        best: tuple[int, list[Step]] = (cost(first), [])
        while todo and len(seen) < MAX_FOUND:
            g, way = todo.pop(0)
            for rule in self.openings:
                for h in self.results(g, rule):
                    path = [*way, (h, rule)]
                    self.settle(path)
                    end = path[-1][0]
                    if any(find_iso(end, s) for s in seen):
                        continue
                    seen.append(end)
                    todo.append((end, path))
                    if cost(end) < best[0]:
                        best = (cost(end), path)
        steps += best[1]

    # --- loops
    def headers(self) -> set[str]:
        """The definitions that a loop comes back to."""
        after: dict[str, list[str]] = {}
        for n, g in self.defs.items():
            after[n] = [b for b in (l[6:] if l.startswith('quote.') else l for l in names(g))
                        if b in self.defs and not b.startswith('x86_')]
        # an instruction's box is a step on the way, not a place to come back to
        steps = {n for n in after if not self.is_block(n)}
        for n in after:
            seen: dict[str, None] = {}
            todo = after[n][::-1]
            while todo:
                step = todo.pop()
                if step not in seen:
                    seen[step] = None
                    todo += after[step][::-1] if step in steps else []
            after[n] = [b for b in seen if b not in steps]
        found: set[str] = set()
        state = {self.source: 1}
        work = [(self.source, iter(after[self.source]))]
        while work:
            n, rest = work[-1]
            m = next(rest, None)
            if m is None:
                state[n] = 2
                work.pop()
            elif state.get(m) == 1:
                found.add(m)
            elif m not in state:
                state[m] = 1
                work.append((m, iter(after[m])))
        return {self.lowest(n, after, steps) for n in found}

    def lowest(self, start: str, after: dict[str, list[str]], steps: set[str]) -> str:
        """`below`, for each of several tests that come one after the other. The first of all if there is nothing else."""
        seen = [start]
        while (n := self.below(seen[-1], after, steps)) != seen[-1]:
            if n in seen:
                return start
            seen.append(n)
        return n

    def below(self, start: str, after: dict[str, list[str]], steps: set[str]) -> str:
        """Where a loop starts, given the place that it comes back to. If that is a short test that may end the loop,
        this is what comes after the test. The test is then done once before the loop, and once at the end of every
        round, which takes one jump less."""
        def goes(n: str) -> bool:
            """Whether it comes back from here."""
            return n == start or any(start in after[m] for m in self.until(n, start, after))
        def work(n: str) -> int:
            return sum(k for b, k in names(self.defs[n]).items() if b in steps and not b.startswith(('at.', 'mov', 'xchg', 'jmp', 'go')))
        inside = [n for n in after[start] if goes(n)]
        if work(start) > LONGEST_TEST or len(inside) != 1 or len(after[start]) < 2:
            return start
        rest = self.until(inside[0], start, after)
        if not any(work(n) for n in rest):          # its test is at the end already
            return start
        if any(b.startswith('call') for n in (start, *rest) for b in names(self.defs[n])):       # not a loop, but a recursion
            return start
        n = inside[0]
        while len(after[n]) == 1 and not steps & names(self.defs[n]).keys():       # it only goes on to another
            n = after[n][0]
        return n

    @staticmethod
    def until(first: str, last: str, after: dict[str, list[str]]) -> set[str]:
        """The places that come after `first`, and it, without going on from `last`."""
        seen: set[str] = set()
        todo = [first]
        while todo:
            n = todo.pop()
            if n not in seen and n != last:
                seen.add(n)
                todo += after[n]
        return seen

    def last_box(self, g: Graph) -> Optional[int]:
        return next(iter(g.in_edges(g.outputs()[0])), None) if len(g.outputs()) == 1 else None

    def header(self, g: Graph) -> Optional[int]:
        """The box that enters a loop, when that is the last thing left to do."""
        e = self.last_box(g)
        for f in g.edges():
            if str(g.edge_data(f).value) in self.loop_starts and f != e:
                raise Unsupported('a call that is not the last step, inside a loop or recursion, is not supported yet')
        return e if e is not None and str(g.edge_data(e).value) in self.loop_starts else None

    def undecided(self, g: Graph) -> bool:
        e = self.last_box(g)
        return e is not None and str(g.edge_data(e).value) == 'run'

    def open_header(self, steps: list[Step]) -> None:
        g = steps[-1][0]
        e = self.last_box(g)
        assert e is not None
        rule = self.block(str(g.edge_data(e).value))
        steps.append((self.apply(g, rule, e), rule))

    def arrange(self, steps: list[Step], header: int) -> None:
        """Give the memory that enters a loop the same stores in the same order every
        time: sorted by address, and with a 0 where nothing was stored yet."""
        name = str(steps[-1][0].edge_data(header).value)
        for (loop, path), slots in self.slots.items():
            if loop != name:
                continue
            g = steps[-1][0]
            last = self.last_box(g)
            assert last is not None
            v = g.source(last)[0]
            for i in path:
                v = g.source(next(iter(g.in_edges(v))))[i]
            missing = set(slots)
            while (e := next(iter(g.in_edges(v)), None)) is not None and (place := self.store_at(g, e)):
                missing.discard(place)
                v = g.source(e)[2]
            if e is None or not self.const_value(str(g.edge_data(e).value))[0]:
                continue
            for box, at in sorted(missing):
                rule = self.fresh(str(g.edge_data(e).value), box, at)
                if rule is None:
                    break
                g = self.apply(g, rule, e)
                steps.append((g, rule))
                # the constant that is now under the new store
                e = next(f for f in g.edges() if self.store_at(g, f) == (box, at)
                         and self.const_value(self.label(g, g.source(f)[2]))[0])
                e = next(iter(g.in_edges(g.source(e)[2])))
        while found := self.unsorted(steps[-1][0]):
            rule, edges = found
            steps.append((self.apply(steps[-1][0], rule, edges[0], edges[1:]), rule))

    def cut_loop(self, g: Graph, e: int) -> Graph:
        """Replace the loop and the stack it is given by one new box, whose inputs
        are the values that the stack holds."""
        header = str(g.edge_data(e).value)
        d, wire = redraw(g)
        leaves: list[int] = []
        shape = self.shape(g, g.source(e)[0], d, wire, leaves, header, ())
        if header not in self.loops:
            name = f'{self.out}_loop{len(self.loops) + 1}'
            self.loops[header] = (name, shape)
            inner = Diagram(len(leaves))
            arg = build(inner, shape, list(inner.inputs))
            self.gen(name, len(leaves), 1)
            self.add_rule(name + '_spec', box_graph(name, len(leaves), 1), inner.graph(inner.box(header, [arg])))
            self.todo.append((name, len(leaves)))
        name, first = self.loops[header]
        self.compare(header, first, shape)
        return d.graph(d.box(name, leaves))

    def shape(self, g: Graph, v: int, d: Diagram, wire: dict[int, int], leaves: list[int],
              header: str, path: tuple[int, ...]) -> Any:
        """How a loop's input is built: from pairs, stores and constants, around the
        values that are left open ('?')."""
        e = next(iter(g.in_edges(v)), None)
        box = '' if e is None else str(g.edge_data(e).value)
        fixed = box in ('cons', *STORES) or self.const_value(box)[0]
        if not header and box in CUTS:
            fixed = True               # cut a value off only where it is used
        if e is None or not fixed or (header, path) in self.open:
            leaves.append(wire[v])
            return '?'
        return (box, *(self.shape(g, w, d, wire, leaves, header, (*path, i)) for i, w in enumerate(g.source(e))))

    def compare(self, header: str, a: Any, b: Any) -> None:
        """Two ways to come to this loop. If they are not built alike, find out what to leave open, and start again."""
        found = parted(a, b)
        if found is None:
            return
        what, path = found
        at = (header, tuple(path))
        if what == 'stores':
            # one time more was stored than the other: from now on, start with all of it
            for i in path:
                a, b = a[1 + i], b[1 + i]
            stores = stored_at(a) + stored_at(b)
            slots = self.slots.setdefault(at, set())
            before = len(slots)
            slots |= {s for s in stores if s}
            if before < len(slots) <= MAX_SLOTS and None not in stores:
                raise Widen()
        if what != 'open':
            raise Unsupported('a loop uses more of the stack each time round')
        self.open.add(at)
        raise Widen()

    def skip_cuts(self, goal: Graph, back: list[Step]) -> Graph:
        """A loop that only looks at the last bits of an input does not need the rest cut off."""
        rules = []
        e = self.last_box(goal)
        assert e is not None
        loop = str(goal.edge_data(e).value)
        for i, v in enumerate(goal.source(e)):
            if self.label(goal, v) in CUTS and (rule := self.without_cut(loop, i, self.label(goal, v), len(goal.source(e)))):
                rules.append(rule)
        g = goal
        undo: list[Step] = []
        for rule in rules:
            undo.insert(0, (g, '-' + rule))
            g = self.apply(g, rule, None)
        back += undo
        return g

    def without_cut(self, loop: str, i: int, cut: str, n: int) -> Optional[str]:
        """Prove that the loop gives the same with this cut on input i and without it, by
        going round once on both sides, or give up."""
        name = f'{loop}_{i + 1}_{cut}'
        if name in self.rules:
            return name
        d = Diagram(n)
        left = d.graph(d.box(loop, [d.box(cut, [w])[0] if k == i else w for k, w in enumerate(d.inputs)]))
        sides = []
        for g in (left, box_graph(loop, n, 1)):
            steps: list[Step] = [(self.apply(g, loop + '_spec', None), loop + '_spec')]
            self.open_header(steps)
            self.settle(steps)
            if self.undecided(steps[-1][0]):
                steps.append((self.apply(steps[-1][0], 'run_ite', None), 'run_ite'))
                self.settle(steps)
            self.tidy(steps[-1][0], steps)
            sides.append(steps)
        if not find_iso(sides[0][-1][0], sides[1][-1][0]):
            return None
        right = box_graph(loop, n, 1)
        self.rules[name] = Rule(left.copy(), right.copy(), name)
        steps, others = sides[0], until(sides[1], sides[0][-1][0])
        # one walk from left to right: the other side's steps turned round. A `theorem` could not be used as a rule.
        for (_, r), h in zip(others[::-1], [*(h for h, _ in others[-2::-1]), right]):
            steps.append((h, r[1:] if r.startswith('-') else '-' + r))
        for h, _ in steps:
            self.need_gens(h)
        self.lemma_steps += len(steps)
        self.support.append(f'rewrite {name} :\n  {term(left)}' + by_lines(steps, together=self.erase_together))
        return name

    # --- tests
    def cut_test(self, g: Graph, name: str) -> Graph:
        """run (ite (t, a, b), input) -> the same with two new programs, which are
        given only the values that the input is built from."""
        e = self.last_box(g)
        assert e is not None
        chosen, given = g.source(e)
        ite = next(iter(g.in_edges(chosen)), None)
        if ite is None or str(g.edge_data(ite).value) != 'ite':
            raise Unsupported('the code runs a program that is not known')
        d, wire = redraw(g, 'x86_low64' if self.paths.on else '')
        found: list[int] = []
        shape = self.shape(g, given, d, wire, found, '', ())
        shown = self.paths.shown(g, ite, wire, found)
        self.shown = shown is not None
        first = shown.first if shown else []
        # each value once, in an order that does not depend on how the compiler wrote the test and the branches
        leaves = [*dict.fromkeys(first), *sorted(set(found) - set(first), key=self.spelled(d))]
        whole = self.paths.whole(g, wire)            # they are cut to 64 bits already, and saying so once more is useful
        self.arguments += 1
        k = self.arguments
        pre = f'{self.out}_arg{k}'
        self.gen(pre, 1, 1)
        inner = Diagram(1)
        have = {w: inner.box('x86_low64', [v])[0] if w in whole else v for w, v in zip(leaves, inner.unpack(inner.inputs[0], len(leaves)))}
        self.add_rule(pre + '_def', box_graph(pre, 1, 1),
                      inner.graph([build(inner, shape, [have[w] for w in found])]))
        news = []
        for v, way in zip(g.source(ite)[1:], ('then', 'else')):
            old = str(g.edge_data(next(iter(g.in_edges(v)))).value)[len('quote.'):]
            new = f'{self.out}_{way}{k}'
            news.append(new)
            self.gen(new, 1, 1)
            fact = shown.of[way] if shown else ''
            self.add_rule(f'quote_{new}_spec', box_graph('quote.' + new, 0, 1),
                          self.paths.composed(shown, fact, pre, old) if shown and fact else self.composed(pre, old))
            self.branch_spec(new, pre, old, fact, bool(shown and shown.number))
            self.todo.append((new, 1))
        self.dup('quote.' + pre, 0)
        by = [f'quote_{news[0]}_spec', f'quote_{news[1]}_spec', f'-dup_quote.{pre}', '-comp_ite']
        if shown:
            self.choose = self.paths.choose(shown, news, by, len(leaves))
        else:
            c = Diagram(1)
            w = c.box('ite', [c.inputs[0], *(c.box('quote.' + n, [])[0] for n in news)])
            self.choose = self.add_lemma(f'choose_{news[0]}', c.graph(w), by)
        if shown and shown.short:
            self.paths.test_last(d, shown)
        elif shown:
            self.paths.alone(d, shown.first, shown.parity)
        quotes = [d.box('quote.' + n, [])[0] for n in news]
        code = d.box('ite', [wire[g.source(ite)[0]], *quotes])[0]
        self.pre = pre
        return d.graph(d.box('run', [code, d.pack(leaves)]))

    @staticmethod
    def spelled(d: Diagram) -> Callable[[int], tuple[int, str]]:
        """How a wire is made from the inputs, as text: for every way to write the same diagram the same."""
        text = {w: f'?{i}' for i, w in enumerate(d.inputs)}
        for box, ins, outs in d.boxes:
            args = [text[w] for w in ins]
            if box in TURNS:
                args.sort()
            made = hashlib.sha256(f'{box}({",".join(args)})'.encode()).hexdigest()
            text.update({w: f'{made}.{i}' for i, w in enumerate(outs)})
        return lambda w: (w not in d.inputs, text[w])

    def branch_spec(self, new: str, pre: str, old: str, fact: str = '', number: bool = False) -> None:
        g = left = box_graph(new, 1, 1)
        steps: list[Step] = []
        first = ['run_comp', *['run_pev'] * number, self.run_quote(fact)] if fact else []
        for r in ('-' + self.run_quote(new), f'quote_{new}_spec', *first, 'run_comp', self.run_quote(pre), self.run_quote(old)):
            g = self.apply(g, r, None)
            steps.append((g, r))
        self.rules[new + '_spec'] = Rule(left.copy(), g.copy(), new + '_spec')
        self.support.append(f'rewrite {new}_spec :\n  {term(left)}' + by_lines(steps, together=self.erase_together))

    def close(self, goal: Graph, steps: list[Step]) -> Graph:
        """Rewrite a new definition back to what it was cut from."""
        g = goal
        e = self.last_box(g)
        assert e is not None
        box = str(g.edge_data(e).value)
        rules = [self.choose, 'run_comp', self.run_quote(self.pre), self.pre + '_def'] if box == 'run' else [box + '_spec']
        for r in rules:
            g = self.apply(g, r, None)
            steps.append((g, r))
        while found := self.advance(g, tidy_only=True):
            g, rule = found
            steps.append((g, rule))
        g = self.apart_cuts(g, steps)
        return self.tidy(g, steps)

    def apart_cuts(self, g: Graph, steps: list[Step]) -> Graph:
        """Cut each copy of an input to 64 bits by itself, and only once."""
        if not self.paths.on:
            return g
        for rule in ('low_low', self.dup('x86_low64', 1)):
            while h := next(self.results(g, rule), None):
                g = h
                steps.append((g, rule))
        while h := next(self.results(g, 'low_low'), None):
            g = h
            steps.append((g, 'low_low'))
        return g

    def more(self, g: Graph) -> Iterator[Try]:
        yield from self.idioms.steps(g)
        yield from self.words.steps(g)
        yield from self.gather(g)
        yield from self.memory(g)
        yield from self.overwritten(g)
        if self.widening:
            yield from self.uncut(g)
        if 'join_or64' in self.rules:         # x86/shift/optimize.chyp is there
            yield from self.joined(g)
        if 'known_minus' in self.rules:       # x86/arithmetic/multiples.chyp is there
            yield from self.multiples(g)
        if 'xor_same' in self.rules:          # x86/logical/optimize.chyp
            yield from self.xors.steps(g)
        if 'choose_same' in self.rules:       # x86/flags/choices.chyp
            yield from self.choices.steps(g)
        if 'less_yes' in self.rules:          # x86/flags/ranges.chyp
            yield from self.ranges.steps(g)
        if self.paths.on:                     # x86/flags/paths.chyp
            yield from self.paths.steps(g)
        if 'rem_is_0' in self.rules:          # x86/arithmetic/multiple.chyp
            yield from self.divides.steps(g)
        if 'div_by_magic' in self.rules:      # and x86/arithmetic/division.chyp
            yield from self.divisions(g)
        if self.short and not self.inside:    # x86/arithmetic/division32.chyp. In a block, a number that will be known is not known yet
            yield from self.short_divisions(g)
        if 'sub_is_0' in self.rules and not self.divides.busy and not self.inside:       # last: a remainder is seen by its difference
            yield 'sub_is_0'

    def opens(self, name: str) -> bool:
        return not name.startswith('x86_')

    def is_block(self, name: str) -> bool:
        return not name.startswith('x86.') and super().is_block(name)

    def works_out(self, box: str) -> bool:
        return box.startswith('x86_') and not box.startswith('x86_store') or super().works_out(box)

    def gather(self, g: Graph) -> Iterator[Try]:
        """`x86_and` of a number with itself: when there are more copies of the number,
        make the two that meet here come from one copy box, where the rule sees them. And the same for `cltd`."""
        def producer(v: int) -> Optional[int]:
            return next(iter(g.in_edges(v)), None)

        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box in SIGNS and 'wide_sign32' in self.rules:
                if step := self.sign_joined(g, e):
                    yield step
                    return
            if box not in ('x86_and', 'x86_or', 'x86_shld64', 'x86_shld32'):
                continue
            a, b = g.source(e)[:2]
            above = [producer(v) for v in (a, b)]
            labels = ['' if f is None else str(g.edge_data(f).value) for f in above]
            if labels[0] == labels[1] and labels[0].startswith(('x86_low', 'x86_zero')):
                a, b = [g.source(f)[0] for f in above if f is not None]
            if step := self.together(g, a, b):
                yield step
                return

    def sign_joined(self, g: Graph, e: int) -> Optional[tuple[str, tuple[int, ...]]]:
        """What `cltd` and `cqto` make, the sign of a number in the upper half and that number: make the two come from one copy box, where
        the rules see them. Where the number was made twice, which other rules do, the lemma says it for the box that makes it."""
        box = str(g.edge_data(e).value)
        a, b = g.source(e)
        sign = next(iter(g.in_edges(a)), None)
        if sign is None or str(g.edge_data(sign).value) != SIGNS[box] or self.const_value(self.label(g, g.source(sign)[1])) != (True, int(box[len('x86_wide'):]) - 1):
            return None
        a = g.source(sign)[0]
        one, two = [next(iter(g.in_edges(v)), None) for v in (a, b)]
        made = self.label(g, a)
        if one is None or two is None or one == two or made != self.label(g, b) or not made.startswith('x86_') or len(g.source(one)) > 2:
            return self.together(g, a, b)
        known = []
        for v, w in zip(g.source(one), g.source(two)):
            known.append(self.label(g, v) if self.const_value(self.label(g, v))[0] and self.label(g, v) == self.label(g, w) else '')
            if not known[-1]:
                if step := self.together(g, v, w):
                    return step
                if not self.from_one_copy(g, v, w):
                    return None
        if box == 'x86_wide64':
            return None                      # wide_sign64_low32, ... say it for the cuts
        d = Diagram(known.count(''))
        pairs = [d.box('copy', [v], 2) for v in d.inputs]
        ins = [[d.box(k, [])[0] if k else pairs[known[:i].count('')][side] for i, k in enumerate(known)] for side in (0, 1)]
        upper = d.box('x86_sar32', [d.box(made, ins[0])[0], d.box(self.const_label(31), [])[0]])[0]
        start = d.graph(d.box(box, [upper, d.box(made, ins[1])[0]]))
        apart = [self.dup(k, 0) for k in known if k]
        return self.add_lemma('_'.join(['wide_sign32', made, *filter(None, known)]), start, [*('-' + r for r in apart), '-' + self.dup(made, len(known)), 'wide_sign32']), (one, two, sign, e)

    def from_one_copy(self, g: Graph, v: int, w: int) -> bool:
        above = [next(iter(g.in_edges(x)), None) for x in (v, w)]
        return above[0] is not None and above[0] == above[1]

    def together(self, g: Graph, a: int, b: int) -> Optional[tuple[str, tuple[int, ...]]]:
        """The next step to make two copies of one value come from one copy box, a first.
        None if they do already, or are not copies of the same."""
        step = meet(self.copies(g, a), self.copies(g, b))
        return None if step is None else ('-' * step[1] + step[0], tuple(step[2]))

    # --- cuts to 32 bits
    def uncut(self, g: Graph) -> Iterator[Try]:
        """A cut to 32 bits is not needed when only the last 32 bits are used in the end. The
        rules of x86/registers/width.chyp see that past one box; this looks past several."""
        cuts = {'x86_low32': 'low', 'x86_zero32': 'zero'}
        rules = set(self.order)
        for e in sorted(g.edges()):
            first = str(g.edge_data(e).value)
            if first not in cuts:
                continue
            way: list[tuple[str, int]] = []       # the boxes after it, and where they are entered
            v = g.target(e)[0]
            edges = [e]
            while (f := next(iter(g.out_edges(v)), None)) is not None:
                box, side = str(g.edge_data(f).value), list(g.source(f)).index(v)
                edges.append(f)
                if box in cuts and len(way) > 1:
                    yield self.past_boxes(first, way, box), tuple(edges)
                    return
                if side > 1 or f'low_{box[4:]}_low_{"lr"[side]}' not in rules:
                    break
                way.append((box, side))
                v = g.target(f)[0]

    def past_boxes(self, first: str, way: list[tuple[str, int]], last: str) -> str:
        """Put a cut after every box, drop the first one, and take the others away again."""
        d = Diagram(len(way) + 1)
        v = d.box(first, [d.inputs[0]])[0]
        for (box, side), w in zip(way, d.inputs[1:]):
            v = d.box(box, [v, w] if side == 0 else [w, v])[0]
        cut = {'x86_low32': 'low', 'x86_zero32': 'zero'}

        def rule(k: int, before: str) -> str:
            box, side = way[k]
            return f'{cut[last] if k == len(way) - 1 else "low"}_{box[4:]}_{before}_{"lr"[side]}'
        inner = range(1, len(way))
        return self.add_lemma('_'.join(['uncut', cut[first], *(b[4:] + 'lr'[i] for b, i in way), cut[last]]),
                              d.graph(d.box(last, [v])),
                              ['-' + rule(k, 'low') for k in reversed(inner)] + [rule(0, cut[first])]
                              + [rule(k, 'low') for k in inner])

    # --- arithmetic with known numbers
    def number_in(self, box: str) -> Optional[int]:
        """The number that a constant is."""
        known, c = self.const_value(box)
        return c if known and isinstance(c, int) else None

    def multiples(self, g: Graph) -> Iterator[Try]:
        """Bring multiples of one number together, so that the rules of x86/arithmetic/multiples.chyp see them."""
        def term_of(v: int) -> tuple[int, bool, int]:
            """What a term is a multiple of (its place, before any copying, or -1 for a number), whether it is multiplied,
            and by which wire."""
            t = tree(g, v, self.number_in, 1)
            if isinstance(t, int):
                return -1, False, v
            times = t[0] == 'x86_mul64' and isinstance(t[2], int)
            w = g.source(box_at(g, next(iter(g.in_edges(v))), []))[0] if times else v
            up = self.copies(g, w)
            return (g.source(up[0][0])[0] if up else w), times, w

        ors = self.widening and 'or_as_sum' in self.rules
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box not in (*SUMS, 'x86_mul64', 'x86_shl64', 'x86_or'):
                continue
            t = (box, *(tree(g, v, self.number_in, 2) for v in g.source(e)))
            f = next(iter(g.out_edges(g.target(e)[0])), None)
            user = ('', ('',)) if f is None else (str(g.edge_data(f).value), tree(g, g.source(f)[-1], self.number_in, 0) if g.source(f)[1:] else ('',))
            if isinstance(t[1], int) and isinstance(t[2], int):
                continue
            if found := next_known(t, user, ors):
                rule, ways = found
                yield self.as_shift(t[2]) if rule == 'shift' else (rule, tuple(box_at(g, e, w) for w in ways))
                return
            if box not in SUMS or user[0] in SUMS and (f is None or user[0] == 'x86_add64' or g.source(f)[0] == g.target(e)[0]):
                continue                    # part of a longer sum, seen from its last step

            # the terms of the whole sum, and the boxes that add them
            t = (box, *(tree(g, v, self.number_in, 1, sums=True) for v in g.source(e)))
            boxes, below = parts(t)
            nodes = [box_at(g, e, w) for w in boxes]
            terms = [term_of(g.source(box_at(g, e, w[:-1]))[w[-1]]) for w in below]
            two_terms = pair([of for of, _, _ in terms])
            if not two_terms:
                if last := next_last(t):
                    at = [box_at(g, e, w) for w in last[1]]
                    if last[0] == 'factor':
                        yield self.same_factor(self.const_label(t[1][2])), tuple(at)
                    else:
                        yield '-sub64_as_sum', (*at, next(iter(g.in_edges(g.source(at[1])[1]))))
                    return
                continue
            if minus := [f for f in nodes if str(g.edge_data(f).value) == 'x86_sub64']:
                yield 'known_minus', (minus[-1],)
            elif nested := [w for w in boxes if w and w[-1] == 0]:
                yield 'sum64_assoc', (box_at(g, e, nested[-1][:-1]), box_at(g, e, nested[-1]))
            else:
                # t0 + (t1 + (t2 + ...)): nodes[k] adds term k to the rest
                i, j = two_terms
                one, two = terms[i], terms[j]
                how = join(len(terms) - 1, i, j, one[0] == -1)
                if how is None:
                    return
                rule, places = how
                if rule == 'like':
                    if step := self.together(g, one[2], two[2]):
                        yield step
                        return
                    rule = f'like_{"a" if one[1] else "1"}{"b" if two[1] else "1"}{"_r" * (len(places) > 1)}'
                yield '-' * (rule == 'sum64_assoc') + rule, tuple(nodes[k] for k in places)
            return

    def joined(self, g: Graph) -> Iterator[Try]:
        """a << 13 | b >> 51 is one instruction, by the rules of x86/shift/optimize.chyp."""
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box not in JOINS:
                continue
            if found := next_shifts((box, *(tree(g, v, self.number_in, 1) for v in g.source(e)))):
                size, by, turned = found
                yield self.join(box, str(size), by, turned == 1)
                return

    def join(self, box: str, size: str, by: list[int], swapped: bool) -> str:
        """The rule for these two shifts."""
        far = by[swapped]
        name = f'join_{box[4:]}_{size}_{"_".join(map(str, by))}'
        d = Diagram(2)
        kinds = ('shr', 'shl') if swapped else ('shl', 'shr')
        wires = [d.box(f'x86_{kind}{size}', [v, d.value(k)])[0] for kind, v, k in zip(kinds, d.inputs, by)]
        op = box.removeprefix('x86_').removesuffix(size)
        return self.folded(name, d.graph(d.box(box, wires)),
                           [*[JOINS[box]] * swapped, '-' + self.result_of(f'x86_sub{size}', [int(size), far]), '-' + self.dup(self.const_label(far), 0),
                            f'join_{op}{size}'], [])

    def as_shift(self, c: int) -> str:
        """x * 2^k = x shifted left by k, where that is not part of a sum."""
        k = power_of_two(c)
        d = Diagram(1)
        w = d.box('x86_mul64', [d.inputs[0], d.box(self.const_label(c), [])[0]])
        return self.add_lemma(f'times_{c}', d.graph(w), ['-' + self.result_of('x86_shl64', [1, k]), '-known_shift'])

    def same_factor(self, c: str) -> str:
        """a*c + b*c = (a + b)*c for this number c."""
        d = Diagram(2)
        w = d.box('x86_add64', [d.box('x86_mul64', [v, d.box(c, [])[0]])[0] for v in d.inputs])
        return self.add_lemma(f'same_factor_{c}', d.graph(w), ['-' + self.dup(c, 0), '-mul64_add'])

    def divisions(self, g: Graph) -> Iterator[Try]:
        """Divide by a known number with the rules of x86/arithmetic/division.chyp. They need numbers that
        fit the divisor; the rule itself tests that they do."""
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box.startswith('x86_by_') and box in self.defs:
                yield box + '_def'
            if box not in DIVISIONS:
                continue
            x, by = [self.label(g, v) for v in g.source(e)]
            known, d = self.const_value(by)
            signs = box in ('x86_div', 'x86_rem')
            above = [] if not signs or x == 'x86_low64' else self.words.above(g, g.source(e)[0])
            if not known or not isinstance(d, int) or not 2 <= d < 2**63 or self.const_value(x)[0] or above is None:
                continue
            place = (*above, e)
            power = power_of_two(d)
            if power >= 0:
                extra = [power]
            elif not (extra := magic(d, signs)):
                continue
            kind = DIVISIONS[box]
            if box in ('x86_rem', 'x86_urem64') and power < 0:
                rule = kind + '_by_div'
            else:
                way = 'magic' if power < 0 else 'shift' if box in ('x86_div', 'x86_udiv64') else 'mask'
                rule = self.divide(box, by, extra, f'{kind}_by_{way}')
            yield (self.words.divided(g, rule, box, by, place) if above else rule), place
            return

    def short_divisions(self, g: Graph) -> Iterator[Try]:
        """The rules of x86/arithmetic/division32.chyp. They look for a cut to 32 bits, which is gone where a number is known, or known
        to be small. So first those, with the cut written again and taken away again in one lemma."""
        r = self.ranges
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box not in DIVISIONS:
                continue
            cut = 'x86_low32' if box in ('x86_div', 'x86_rem') else 'x86_zero32'
            made = [r.made(g, v) for v in g.source(e)]
            args = [r.labels(g, x) for x in made]
            bare = [x for x in args if x[0] != cut]
            after = next(iter(g.out_edges(g.target(e)[0])), None)
            last = '' if after is None else str(g.edge_data(after).value)
            rule = {'x86_div': {'x86_zero32': 'quot_zero', 'x86_low32': 'quot_low'}.get(last, ''), 'x86_rem': 'rem_is_short',
                    'x86_udiv64': 'uquot_zero', 'x86_urem64': 'urest_zero'}[box]
            if box == 'x86_div' and not bare and last == 'copy' and self.all_short(g, g.target(e)[0]):
                yield self.dup(box, 2), (after, e)          # a quotient for each use, which are one again when written as assembly
                return
            if not rule or not bare or len(bare) == 2 and bare[0] == bare[1] or not all(isinstance(x, tuple) and within(r.span(x), SPANS[cut]) for x in bare):
                continue
            if shared := walks.look(walks.again, walks.shared, g, self.const_value, e, as_list(made)):
                yield self.step(g, *shared)
                return
            place = [e, *(f for x in made for f in inside(x))]
            start = r.start(box, args)
            if box == 'x86_div' and after is not None:
                start = start >> box_graph(last, 1, 1)
                place.append(after)
            yield self.add_lemma(digest(rule, *args), start, [*('-' + self.uncut_small(cut, x) for x in bare), rule]), tuple(place)
            return
        yield from self.short

    def all_short(self, g: Graph, v: int) -> bool:
        """Whether division32.chyp has a rule for every use of this quotient."""
        f = next(iter(g.out_edges(v)), None)
        if f is None:
            return False
        box, side = str(g.edge_data(f).value), list(g.source(f)).index(v)
        if box == 'copy':
            return all(self.all_short(g, w) for w in g.target(f))
        after = next(iter(g.out_edges(g.target(f)[0])), None)
        cut = '' if after is None else {'x86_low32': '_low', 'x86_zero32': '_zero'}.get(str(g.edge_data(after).value), '')
        short = f'quot_{box[len("x86_"):]}'
        return box in ('x86_low32', 'x86_zero32') or side < 2 and any(f'{short}{c}_{"lr"[side]}' in self.rules for c in {'', cut})

    def uncut_small(self, cut: str, x: Any) -> str:
        """The rule that this cut does nothing to x, which is known to be small."""
        known, c = self.const_value(x[0])
        if known:
            return self.result_of(cut, [c])
        found = self.ranges.use(cut, [x])
        assert found is not None
        rule, numbers, facts = found
        return self.ranges.lemma(digest(rule, x), self.ranges.start(cut, [x]), rule, numbers, facts)

    def divide(self, box: str, by: str, extra: list[int], rule: str, is_0: bool = False) -> str:
        """The rule for this divisor, with the numbers that fit it put in."""
        def slow(d: Diagram) -> int:
            x = d.inputs[0] if box.startswith('x86_u') else d.box('x86_low64', [d.inputs[0]])[0]
            out = d.box(box, [x, d.box(by, [])[0]])[0]
            return d.box('x86_equal', [out, d.box(self.const_label(0), [])[0]])[0] if is_0 else out
        labels = [self.const_label(v) for v in extra]
        d = Diagram(1)
        w = slow(d)
        for l in labels:
            d.box('del', [d.box(l, [])[0]], 0)
        given = self.add_lemma(f'{rule}_{by}_given', d.graph([w]), [self.drop(l, 0) for l in labels])
        name = f'{rule}_{by}'
        if name in self.rules:
            return name
        d = Diagram(1)
        start = d.graph([slow(d)])
        g = self.apply(start, '-' + given, None)
        # the numbers can go to the rule in any order: take the one that the test is given right
        for h in self.results(g, rule):
            test = next(e for e in h.edges() if str(h.edge_data(e).value).startswith(('x86_fits_', 'x86_is_power')))
            if [self.origin(h, v) for v in h.source(test)] == [by, *labels]:
                self.rules[name] = Rule(start.copy(), h.copy(), name)
                self.support.append(f'rewrite {name} :\n  {term(start)}\n  = {term(g)} by -{given}\n  = {term(h)} by {rule}')
                return name
        raise ProofFailed(f'{rule} does not apply to a division by {by}')

    def origin(self, g: Graph, v: int) -> str:
        """The box that makes a value, before any copying."""
        up = self.copies(g, v)
        return self.label(g, g.source(up[0][0])[0] if up else v)

    # --- lemmas that end by working everything out
    def folded(self, name: str, start: Graph, by: list[str], facts: list[str], spread: bool = True) -> str:
        """A lemma: these rules once each, and then the facts, the laws and whatever can be worked out."""
        if name in self.rules:
            return name
        self.need_gens(start)
        # a rule may fit in more than one way, such as with two boxes that are both thrown away:
        # take the way in which its test is decided
        for steps in self.ways(start, by):
            while step := self.fold(steps[-1][0], facts, spread):
                steps.append(step)
            if not spread or not names(steps[-1][0])['ite']:
                break
        else:
            raise ProofFailed(f'{name}: no way to apply {", ".join(by)} to {term(start)}')
        g = steps[-1][0]
        self.rules[name] = Rule(start.copy(), g.copy(), name)
        for h, _ in steps:
            self.need_gens(h)
        self.support.append(f'rewrite {name} :\n  {term(start)}' + by_lines(steps, together=self.erase_together))
        self.lemma_steps += len(steps)
        return name

    def fold(self, g: Graph, facts: list[str], spread: bool) -> Optional[Step]:
        for rule in [*facts, *LAWS, *self.numbers(g, spread)]:
            h = next(self.results(g, rule), None)
            if h is not None:
                return h, rule
        return None

    def numbers(self, g: Graph, spread: bool) -> Iterator[str]:
        """Rules for the numbers and pointers that are thrown away, copied or worked out."""
        for e in sorted(g.edges()):
            box, before = str(g.edge_data(e).value), [self.label(g, v) for v in g.source(e)]
            known = [self.const_value(l) for l in before]
            if box == 'del' and before[0] not in ('', 'copy'):
                yield self.drop(before[0], len(g.source(next(iter(g.in_edges(g.source(e)[0]))))))
            elif box == 'copy' and known[0][0]:
                yield self.dup(before[0], 0)
            elif before and all(k and isinstance(v, int) for k, v in known):
                if prim_name(box) in ('mul', 'add', 'sub', 'shr'):
                    yield self.fact(prim_name(box) or '', [v for _, v in known])
                elif (box.startswith(('x86_', 'mem.')) or prim_name(box) in ('eq', 'lt')) and not box.startswith('x86_store'):
                    yield self.result_of(box, [v for _, v in known])
        for e in sorted(g.edges()):
            if spread and str(g.edge_data(e).value) == 'copy' and (box := self.label(g, g.source(e)[0])).startswith('x86_'):
                yield self.dup(box, len(g.source(next(iter(g.in_edges(g.source(e)[0]))))))

    def with_unused(self, name: str, start: Graph, labels: list[str]) -> str:
        """start = start with some boxes that are thrown away, for a rule that asks for them."""
        d = Diagram(0)
        wires = [d.box(l, [])[0] for l in labels]
        for w in wires:
            d.box('del', [w], 0)
        extra = d.graph([])
        return '-' + self.add_lemma(name, start * extra, [self.drop(l, 0) for l in labels])

    def applied(self, box: str, labels: list[str]) -> Graph:
        d = Diagram(0)
        return d.graph(d.box(box, [d.box(l, [])[0] for l in labels]))

    # --- pointers
    # --- one order for operands that may change places
    def arrange_operands(self, steps: list[Step]) -> None:
        while self.ordered and (found := self.arranged(steps[-1][0])):
            steps.append(found)
            self.settle(steps)

    def arranged(self, g: Graph) -> Optional[Step]:
        """Put the operands of xor, sums and products in one order, constants last and
        what takes longest to compute first, so that it is waited for least."""
        depth: dict[int, int] = {v: 0 for v in g.inputs()}
        text: dict[int, str] = {v: f'input {i}' for i, v in enumerate(g.inputs())}
        kind = dict(text)          # the same without the constants, so that lanes that do the same get one order
        leaves: dict[int, tuple[str, list[str]]] = {}
        address: set[int] = set()          # sums that are addresses have an order of their own
        for e in topological(g):
            box, src, out = str(g.edge_data(e).value), g.source(e), g.target(e)
            if box == 'copy':
                for v in out:
                    depth[v], text[v], kind[v] = depth[src[0]], text[src[0]], kind[src[0]]
                    if src[0] in address:
                        address.add(v)
                    if src[0] in leaves:
                        leaves[v] = leaves[src[0]]
                continue
            cost = 4 if box.startswith('x86_load') else 3 if box in COMMUTES else 1
            if box == 'x86_apart' or box == 'x86_add64' and address & set(src):
                address |= set(out)
            below = max([depth[v] for v in src], default=-cost)
            parts = [text[v] for v in src]
            if box in REGROUPS and out[0] not in address:
                # the same digest however the terms are grouped
                same = {v: leaves[v][1] for v in src if v in leaves and leaves[v][0] == box}
                parts = sorted(t for v in src for t in same.get(v, [text[v]]))
                below = max(depth[v] - (v in same) for v in src)
                leaves[out[0]] = box, parts
            elif box in COMMUTES:
                parts.sort()
            alike = ['number' if self.const_value(box)[0] else box, *sorted(kind[v] for v in src)]
            for i, v in enumerate(out):
                depth[v] = below + cost
                kind[v] = hashlib.sha256(' '.join([str(i), *alike]).encode()).hexdigest()
                text[v] = hashlib.sha256(' '.join([box, str(i), *parts]).encode()).hexdigest()

        def key(v: int) -> tuple[bool, int, str, str]:
            return self.const_value(self.label(g, v))[0], -depth[v], kind[v], text[v]

        def use(rule: str, *edges: int) -> Step:
            return self.apply(g, rule, edges[0], edges[1:]), rule
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if box in COMMUTES:
                a, b = g.source(e)
                if key(a) > key(b):
                    return use(COMMUTES[box], e)
            if box not in REGROUPS or address & {*g.source(e), *g.target(e)}:
                continue
            a, b = g.source(e)
            if self.label(g, a) == box:
                return use(REGROUPS[box] + '_assoc', e, next(iter(g.in_edges(a))))
            if self.label(g, b) == box:
                f = next(iter(g.in_edges(b)))
                if key(a) > key(g.source(f)[0]):
                    return use(REGROUPS[box] + '_swap', e, f)
            elif key(a) > key(b):
                return use(REGROUPS[box] + '_comm', e)
        return None

    def modules(self, labels: Counter[str]) -> list[str]:
        imports = []
        if labels['x86_apart']:
            imports.append('lib.x86.memory.pointers')
        if any(l.startswith('x86_when_') for l in labels):
            imports.append('lib.x86.flags.paths')
        if any(l in PARITY for l in labels):
            imports.append('lib.x86.flags.parity')
        return imports


def equality(name: str, left: Optimizer, right: Optimizer, modules: list[str]) -> str:
    """One theorem: both programs, with their known inputs, are the same."""
    support = list(left.support)
    text = {s.split(' :')[0]: s for s in support}
    for s in right.support:
        head = s.split(' :')[0]
        if head not in text:
            support.append(s)
        elif text[head] != s:
            raise ProofFailed(f'the two proofs need different versions of {head}')
    support = [s for s in support if not s.startswith((f'rule {left.out}_spec', f'rule {right.out}_spec'))]
    gens = {n: k for n, k in {**left.gens, **right.gens}.items() if n not in (left.out, right.out)}
    lines = [*(f'import {m}' for m in modules), 'import lib.x86.optimize', '']
    lines += [f'gen {n} : {a} -> {b}' for n, (a, b) in gens.items()] + ['', *support, '']
    first = left.parts[0].steps[1:]
    second = until(right.parts[0].steps[1:], first[-1][0])
    sides = [('LHS', stages(f'{name}_left', left.whole, first, lines)), ('RHS', stages(f'{name}_right', right.whole, second, lines))]
    lines += [f'theorem {name} : {term(left.whole)} = {term(right.whole)}', 'proof']
    for side, steps in sides:
        lines.append(f'  rewrite {side}' + by_lines(steps, '    '))
    lines += ['qed', '']
    return '\n'.join(lines)


def way_back(name: str, left: Optimizer, right: Optimizer) -> str:
    """A file with the walk from the right program to the left one, step by step: down to
    the diagram where both sides meet, and then the left side's steps backwards."""
    up = left.parts[0].steps[1:]
    down = until(right.parts[0].steps[1:], up[-1][0])
    lines = [f'import {name}', 'import lib.x86.optimize', '']
    walk: list[Step] = []
    before = [left.whole, *(h for h, _ in up)]
    for k, (h, (at, rule)) in reversed(list(enumerate(zip(before, up), 1))):
        if rule[0] != '-' and pieces(left.rules[rule].rhs) > MAX_PIECES:
            # chyp would try the loose pieces in every order, so give it the whole step
            lines += [f'rewrite {name}_{k} :', f'  {term(h)}', f'  = {term(at)} by {rule}', '']
            rule = f'{name}_{k}'
        walk.append((h, rule[1:] if rule[0] == '-' else '-' + rule))
    steps = stages(f'{name}_back', right.whole, [*down, *walk], lines)
    lines += [f'rewrite {name}_back :', f'  {term(right.whole)}' + by_lines(steps), '']
    return '\n'.join(lines)
