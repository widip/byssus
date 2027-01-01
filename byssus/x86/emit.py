"""Write optimized x86-64 diagrams as assembly, and compare them.

The diagrams of one program are first turned into blocks of operations on named
values. A test ends a block and starts two others; a loop is a block that is
jumped to, with new values for its inputs. Copies, pairs and boxes that only
keep 64 bits cost nothing, because every value here lives in a 64-bit register.
"""
from __future__ import annotations

import hashlib
import os
from dataclasses import dataclass, field
from functools import lru_cache
from random import Random
from typing import Any, Callable, Iterable, Iterator, Optional, Sequence

from ..backed import as_list, items
from ..diagram import Unsupported, atom
from ..kernel.graph import Graph
from ..loader import Loaded, constant, load, topological
from ..rewriter import Part
from ..specialize import PRELUDE
from ..numbers import signed
from .decide import WIDE
from .said import Apart
from . import placing
from .lines import FREE, KEEPS, REGISTER, SLOT, STACK, Line, name as register, shown, text as plain
from .moves import WORD
from .places import Bytes, firsts, known_apart
from .plan import after_each, heights, in_turn
from .convention import ARGUMENTS
from .users import how_often
from .alike import left_over, weigh

SECOND = ('x86_when_less_2', 'x86_when_not_less_2')
STORE = 'x86_store'


KEPT = '''this function puts numbers on its own stack, such as registers that it saves, and has a loop that reads from a pointer that it was given.
If no such pointer ever gets to the function's own stack, however far the loop goes, say so with --away. C takes that for granted,
but it can't be proved from the code: with a length that is large enough, the loop would read there'''


@dataclass
class Choice:
    """One rule of x86/pick.chyp: the boxes on its left, written as the instructions on its right."""
    names: list[str]            # without x86. and in the order they are written, such as ['cqto', 'idivq']
    flag: str                   # the condition that is tested, such as `e`
    answer: int                 # which output of the last instruction is kept
    turns: bool = False         # whether its operands may change places
    number: Optional[int] = None        # a constant that the rule brings along, such as the places of a shift

    @property
    def name(self) -> str:
        return self.names[0]


class Picks:
    """Which instruction writes what, read from the rules in x86/pick.chyp and the files it imports."""

    def __init__(self, prog: Loaded) -> None:
        self.of: dict[tuple[str, ...], Choice] = {}
        self.unless: dict[str, str] = {}             # a condition -> the opposite one
        self.apart: dict[tuple[str, ...], str] = {}  # a box, and a constant before it -> an instruction that keeps the operands
        turned: list[set[str]] = []
        for name, rule in prog.state.rules.items():
            left, right = boxes(rule.lhs), boxes(rule.rhs)
            if name.startswith('turn_') and left == right:
                turned.append(instructions(left))
            elif name.startswith('lea_'):
                self.apart[tuple(sorted(left))] = right[0][len('x86.'):]
            elif name.startswith('pick_') and left[0].startswith('x86.if_') and left[1:] == ['x86_not']:
                self.unless[left[0][len('x86.if_'):]] = right[0][len('x86.if_'):]
            elif name.startswith('pick_') and all(b.startswith(('x86_', 'n.')) for b in left):
                # in front of another box, these only say what size the number on the wire has, or that it is the carry flag
                key = tuple(sorted([b for b in left if b not in ('x86_low64', 'x86_low32', 'x86_if_b', 'x86_bit')] or left))
                self.of.setdefault(key, self.choice(rule.rhs, right))
        for c in self.of.values():
            used = {'x86.' + n for n in c.names} | ({'x86.if_' + c.flag} if c.flag else set())
            c.turns = any(t and t <= used and (not c.flag or 'x86.if_' + c.flag in t) for t in turned)
        self.single = {k[0]: c for k, c in self.of.items() if len(k) == 1}

    def choice(self, g: Graph, names: list[str]) -> Choice:
        flag = next((n[len('x86.if_'):] for n in names if n.startswith('x86.if_')), '')
        last = next((e for e in g.in_edges(g.outputs()[0])), None)
        answer = list(g.target(last)).index(g.outputs()[0]) if last is not None else 0
        found = [c for n in names if n.startswith('n.') and isinstance(c := constant(n), int)]
        return Choice([n[len('x86.'):] for n in names if n.startswith('x86.') and not n.startswith('x86.if_')], flag, answer,
                      number=found[0] if found else None)

    def times(self, box: str, by: Value) -> Optional[Choice]:
        """The instruction for multiplying by this number, if there is a better one than imulq."""
        return self.of.get(tuple(sorted((box, atom(by))))) if box == 'x86_mul64' and isinstance(by, int) else None

    def get(self, *left: str) -> Choice:
        c = self.of.get(tuple(sorted(left)))
        if c is None:
            raise Unsupported(f'no rule in x86/pick.chyp turns {" and ".join(left)} into an instruction')
        return c

    def opposite(self, flag: str) -> str:
        if flag not in self.unless:
            raise Unsupported(f'no rule in x86/pick.chyp says what the opposite of x86.if_{flag} is')
        return self.unless[flag]


def boxes(g: Graph) -> list[str]:
    return [b for b in (str(g.edge_data(e).value) for e in topological(g)) if b not in ('copy', 'del')]


def instructions(names: list[str]) -> set[str]:
    return {n for n in names if n.startswith('x86.')}


def picks(folder: str = PRELUDE) -> Picks:
    return Picks(load(os.path.join(folder, 'x86', 'pick.chyp')))


WITH_CARRY = ('x86_adc64', 'x86_sbb64', 'x86_borrows64')
CARRIES = ('x86_below', 'x86_below32', 'x86_carry64', 'x86_bt64')          # boxes that an instruction leaves in the carry flag
KEEPS_FLAGS = ('movq', 'movl', 'movabsq', 'leaq', 'movslq')
SETS_FLAGS = ('addq', 'subq', 'andq', 'orq', 'xorq', 'negq', 'shlq', 'shrq', 'sarq')         # by their result, which is not 0 places for a shift


class Var:
    """A value that is only known when the program runs."""


@dataclass(frozen=True)
class Place:
    """What is in memory at an address, read by the instruction that uses it."""
    box: str
    base: Var
    offset: int
    after: int = 0              # how many stores were done before it is read, or for a store, before this one

    @property
    def at(self) -> tuple[Var, int]:
        return self.base, self.offset


Value = Any         # an int, a Var, a Place, or a pair of values


def needs(values: list[Value]) -> set[Var]:
    return {v.base if isinstance(v, Place) else v for v in values if isinstance(v, (Var, Place))}


@dataclass
class Block:
    inputs: list[Var] = field(default_factory=list)              # of the function, or of a loop
    ops: list[tuple[str, Var, list[Value]]] = field(default_factory=list)
    result: Optional[Value] = None
    # (box, left, right, then, else): go to `then` when the box gives 1
    branch: Optional[tuple[str, Value, Value, 'Block', 'Block']] = None
    jump: Optional[tuple[str, list[Value]]] = None               # to a loop, with its inputs
    leaves: Optional[Var] = None                                 # the memory that a loop or both sides of the test are given

    def after(self) -> set[Var]:
        """What is needed once the operations are done."""
        if self.branch:
            _, a, b, yes, no = self.branch
            return {v for v in (a, b) if isinstance(v, Var)} | yes.before() | no.before()
        return {v for v in (self.jump[1] if self.jump else [self.result]) if isinstance(v, Var)}

    def before(self) -> set[Var]:
        return self.needed()[0]

    def needed(self) -> list[set[Var]]:
        """What is needed before each operation, and once they are done."""
        return after_each([([out], needs(args)) for _, out, args in self.ops], self.after())


class Program:
    def __init__(self, parts: list[Part], rules: Picks, reads: bool = False, share: bool = True, fit: bool = True,
                 order: Optional[Random] = None, tall: bool = False, pointers: Sequence[int] = (),
                 apart: Sequence[Apart] = (), away: bool = False) -> None:
        self.parts = {p.name: p for p in parts}
        self.rules = rules
        self.share = share                  # keep large constants in registers
        self.order, self.tall = order, tall  # which operand to work out first: any, or the one that needs most registers
        self.reads = reads                  # memory is the first input
        self.name = parts[0].name
        self.loops = {p.name for p in parts if p.name.startswith(self.name + '_loop')}
        self.pointers = {k: Var() for k in pointers}         # the arguments that are boxes, p.1, p.2, ...
        self.numbers = {v: k for k, v in self.pointers.items()}
        self.groups = tuple((a.pointers, a.size) for a in apart)
        self.place: dict[str, int] = {}      # which input of a loop is the memory
        self.away: set[Var] = set(self.pointers.values())    # what leads away from the function's own stack
        self.main = self.fresh(self.name)
        if reads:
            self.memory = self.main.inputs.pop(0)
        self.blocks = {n: self.fresh(n) for n in self.loops}
        self.left_out = self.forget_stack() if reads and self.loops else 0
        if self.left_out and not away:
            raise Unsupported(KEPT)
        self.drop_inputs()
        if reads and fit:
            for b, memory in self.memories():
                self.reading_all(b, memory)
        if fit:
            for b in self.every_block():
                self.fuse(b)

    def fresh(self, name: str) -> Block:
        inputs = [Var() for _ in self.parts[name].body.inputs()]
        b = self.block(name, list(inputs))
        if name == self.name:
            for k in sorted(self.pointers):
                while len(inputs) < k:
                    inputs.append(Var())             # an argument that is not used
                inputs.insert(k, self.pointers[k])
        b.inputs = inputs
        return b

    def forget_stack(self) -> int:
        """Leave out what the function puts on its own stack, such as registers that it saves, if it never reads from there, and say
        how many stores that were. This is not proved in Chyp: it takes for granted that a pointer of the caller never comes to the
        function's stack, however far a loop moves it. x86_apart says so only for where it starts. So the user has to say it: --away."""
        blocks = self.every_block()
        made = {out: (box, args) for b in blocks for box, out, args in b.ops}
        given = {v: [b.jump[1][i] for b in blocks if b.jump and b.jump[0] == n] for n, l in self.blocks.items() for i, v in enumerate(l.inputs)}
        away = self.away | set(given)

        def leads_away(v: Value) -> bool:
            if isinstance(v, Var) and v not in away and (op := made.get(v)):
                if op[0] not in ('x86_add64', 'x86_sub64'):
                    return False
                sides = [leads_away(x) for x in op[1]]
                return sides == [True, False] or op[0] == 'x86_add64' and sides == [False, True]
            return isinstance(v, Var) and v in away
        while wrong := {v for v, all_of_them in given.items() if v in away and v not in self.away and not all(map(leads_away, all_of_them))}:
            away -= wrong
        puts = {out: args[2] for box, out, args in (op for b in blocks for op in b.ops) if box.startswith(STORE) and isinstance(args[1], int) and args[1] < 0}
        if not puts or not all(leads_away(args[0]) for box, args in made.values() if box.startswith('x86_load')):
            return 0

        def before(v: Value) -> Value:
            while isinstance(v, Var) and v in puts:
                v = puts[v]
            return (before(v[0]), before(v[1])) if isinstance(v, tuple) else v
        for b in blocks:
            b.ops = [(box, out, list(map(before, args))) for box, out, args in b.ops if out not in puts]
            b.result = before(b.result)
            if b.jump:
                b.jump = (b.jump[0], list(map(before, b.jump[1])))
        return len(puts)

    def memories(self) -> list[tuple[Block, Var]]:
        """The function and its loops, each with the memory it is given. That is no input of a loop any more: there is only one memory,
        and what is stored is there when the loop starts."""
        found = [(self.main, self.memory)]
        seen = {self.name}
        for b, memory in found:                      # grows while it is read
            todo = [(b, memory)]
            while todo:
                c, m = todo.pop()
                m = self.newest(c, m)
                if c.branch:
                    todo += [(arm, m) for arm in c.branch[3:]]
                if not c.jump or m not in c.jump[1]:
                    continue
                loop, args = c.jump
                at = args.index(m)
                if loop not in seen:
                    seen.add(loop)
                    self.place[loop] = at
                    found.append((self.blocks[loop], self.blocks[loop].inputs.pop(at)))
                if self.place[loop] != at:
                    raise Unsupported('a loop is given its memory in two ways')
                c.jump = (loop, [*args[:at], *args[at + 1:]])
                c.leaves = m
        return found

    @staticmethod
    def newest(b: Block, memory: Value) -> Value:
        """The memory after the stores of this block."""
        for box, out, args in b.ops:
            if box.startswith(STORE) and args[2] is memory:
                memory = out
        return memory

    def reading_all(self, b: Block, memory: Value) -> None:
        """The branches first: afterwards they do not ask for memory any more."""
        if b.branch:
            after = self.newest(b, memory)
            for arm in b.branch[3:]:
                self.reading_all(arm, after)
            if after is not memory:
                b.leaves = after
        self.reading(b, memory)

    def reading(self, b: Block, given: Value) -> None:
        """Fit loads and products to the processor's instructions."""
        made = {out: (box, args) for box, out, args in b.ops}
        stores, since = self.stored(b, made, given)

        def place(box: str, address: Value, after: int = 0) -> Place:
            box2, args = made.get(address, ('', []))
            if box2 == 'x86_add64' and isinstance(args[0], Var) and isinstance(args[1], int) and -2**31 <= args[1] < 2**31:
                return Place(box, args[0], args[1], after)
            if not isinstance(address, Var):
                raise Unsupported('reading a fixed address is not supported yet')
            return Place(box, address, 0, after)
        uses = how_often([*(v for _, _, args in b.ops for v in args if isinstance(v, Var)), *b.after(), *needs([v for _, v, _ in stores])])
        into = self.changed(b, stores, since, uses, place)

        def fits(box: str, args: list[Value]) -> bool:
            return box == 'x86_xor' or tuple(sorted((box, 'x86_load64'))) in self.rules.of and all(isinstance(v, Var) for v in args)
        inside: dict[Var, Place] = {}        # loads that the next instruction can do by itself
        late: dict[Var, int] = {}            # how many stores a value has to wait for
        for i, (box, out, args) in enumerate(b.ops):
            late[out] = max([0, *(late.get(v, 0) for v in args if isinstance(v, Var))])
            if box.startswith('x86_load'):
                b.ops[i] = (box, out, [p := place(box, args[0], since[args[1]])])
                late[out] = max(late[out], p.after)
                if uses[out] == 1 and box != 'x86_load64' or uses[out] == 1 and any(
                        out in a and fits(n, a) for n, _, a in b.ops):
                    inside[out] = p
        # A narrow load is widened as it is read. Of two operands, only one can be in memory.
        for i, (box, out, args) in enumerate(b.ops):
            if box in ('x86_zero8', 'x86_zero16', 'x86_zero32') and args[0] in inside:
                p = inside[args[0]]
                if p.box == 'x86_load' + box[len('x86_zero'):]:
                    b.ops[i] = ('zero_' + p.box, out, [p])
            elif fits(box, args) and not any(isinstance(v, Place) for v in args):
                k = next((k for k in (0, 1) if args[k] in inside and inside[args[k]].box == 'x86_load64' and args[0] is not args[1]
                          and not any(inside[args[k]].after <= to.after < late.get(args[1 - k], 0) and self.meets(inside[args[k]], to)
                                      for _, _, to in into)), None)      # nor if the other one has to wait for a store there
                if k is not None:
                    b.ops[i] = (box, out, [args[1 - k], inside[args[k]]])
        # what the result needs, each value just before its first use, both halves of a product together
        made = {out: (box, args) for box, out, args in b.ops}
        partner: dict[Var, Var] = {}
        halves = {tuple(sorted(map(repr, args))): out for box, out, args in b.ops if box == 'x86_mul64'}
        for box, out, args in b.ops:
            if box == 'x86_uhigh64' and (low := halves.get(tuple(sorted(map(repr, args))))) is not None:
                partner[out], partner[low] = low, out
        size: dict[Var, int] = {}            # about how many registers working out a value takes, if that is more than 1

        def first(args: list[Value]) -> list[Var]:
            vs = [x for w in args for x in needs([w])]
            if self.order:
                self.order.shuffle(vs)
            return sorted(vs, key=lambda v: -size.get(v, 1)) if self.tall else vs
        if self.share:
            # a large constant that is used again stays in a register
            big = {v: [a for a in args if isinstance(a, int) and not -2**31 <= a < 2**31] for v, (_, args) in made.items()}
            # both halves of a product use it once
            again = how_often(c for v, cs in big.items() for i, c in enumerate(cs) if made[v][0] != 'x86_uhigh64' or c in cs[:i])
            kept = {c: Var() for c, k in again.items() if k > 1}
            made = {v: (box, [kept.get(a, a) if isinstance(a, int) else a for a in args]) for v, (box, args) in made.items()}
            made.update({v: ('constant', [c]) for c, v in kept.items()})
        if self.tall:
            names = list(made)
            number = {v: i for i, v in enumerate(names)}
            # len(names) stands for the inputs, which have a register already
            below = [(i, [number.get(x, len(names)) for x in needs(made[v][1])]) for i, v in enumerate(names)]
            ready = in_turn(list(range(len(names))), [(i, sorted(n for n in ns if n < len(names))) for i, ns in below])
            size = {names[i]: h for i, h in zip(ready, heights([below[i] for i in ready]))}
        before = {v: first(args) for v, (_, args) in made.items()}
        places = [*(to for _, _, to in into), *(a for _, args in made.values() for a in args if isinstance(a, Place))]
        if self.order and all(a.at == b.at or not self.meets(a, b) for a in places for b in places) and all(
                len({p.after for p in places if p.box[:9] != STORE and p.at == to.at}) < 2 for _, _, to in into) and all(
                p.after == 0 for p in places if p.box[:9] != STORE):
            self.order.shuffle(into)             # they are all apart
        reads = [(x, a) for x, (_, args) in made.items() for a in args if isinstance(a, Place)]
        ends = [Var() for _ in into]
        for done, (what, v, to) in zip(ends, into):
            made[done] = (what, [v, to])
            before[done] = list(needs([v, to]))
        # a store comes after the ones before it that it may overlap, and after everything that may read what was there,
        # and what is read later comes after the store
        steps = [*((d, to, 2 * to.after + 1, 1) for d, (_, _, to) in zip(ends, into)), *((x, a, 2 * a.after, 0) for x, a in reads)]
        for (x, *_), sooner in zip(steps, firsts([(self.bytes_of(p), (when, puts)) for _, p, when, puts in steps], [(list(p), n) for p, n in self.groups])):
            before[x] = [*before[x], *(steps[k][0] for k in sooner)]
        # the high half of a product stands for both
        whole = {v: partner[v] if made[v][0] == 'x86_mul64' and v in partner else v for v in made}
        names = list(made)
        number = {v: i for i, v in enumerate(names)}
        order = in_turn([number[whole[v]] for v in [*ends, *b.after()] if v in made],
                        [(number[v], [number[whole[x]] for x in xs if x in made]) for v, xs in before.items()])
        if (ends or b.after() & made.keys()) and not order:
            raise Unsupported('a value is needed before it can be worked out')
        b.ops = []
        for v in (names[i] for i in order):
            b.ops.append((made[v][0], v, made[v][1]))
            if v in partner:
                b.ops.append(('low_half', partner[v], [v]))

    def bytes_of(self, p: Place) -> Bytes:
        """These bytes as in places.py: the arguments that are pointers have their numbers, and any other value a negative one."""
        base = self.numbers.setdefault(p.base, -1 - len(self.numbers))
        return (base, p.offset), int(p.box.removeprefix('x86_load').removeprefix('x86_store')) // 8

    def meets(self, a: Place, b: Place) -> bool:
        """Whether two places may have a byte in common."""
        return not known_apart(self.bytes_of(a), self.bytes_of(b), self.groups)

    def changed(self, b: Block, stores: list[tuple[str, Value, Value]], since: dict[Value, int], uses: dict[Var, int],
                place: Callable[[str, Value, int], Place]) -> list[tuple[str, Value, Place]]:
        """How to write each store: `x86_store64`, or in one step with the load and what is done to it."""
        made = {out: (box, args) for box, out, args in b.ops}
        found: list[tuple[str, Value, Place]] = []
        goes = [place(store, address, i) for i, (store, _, address) in enumerate(stores)]
        for i, ((store, v, _), to) in enumerate(zip(stores, goes)):
            box, args = made.get(v, ('', []))
            what = f'{store} {box} x86_load64'
            k = next((k for k, x in enumerate(args) if isinstance(x, Var) and uses.get(x) == uses[v] == 1 and x in made
                      and made[x][0] == 'x86_load64' and place('x86_load64', made[x][1][0], 0).at == to.at
                      and not any(self.meets(goes[j], to) for j in range(since[made[x][1][1]], i))), None)
            if k is None or tuple(sorted(what.split())) not in self.rules.of:
                found.append((store, v, to))
                continue
            b.ops = [op for op in b.ops if op[1] not in (v, args[k])]
            found.append((what, args[1 - k], to))
        return found

    def stored(self, b: Block, made: dict[Var, tuple[str, list[Value]]], given: Value) -> tuple[list[tuple[str, Value, Value]], dict[Value, int]]:
        """The stores, in their order: which box, what and where. And how many of them were done in every memory
        that something is read from. Takes memory out of the block."""
        found: list[tuple[str, Value, Value]] = []
        memory = b.leaves if b.leaves is not None else b.result[1] if isinstance(b.result, tuple) else b.result
        chain: list[Value] = []
        while isinstance(memory, Var) and memory in made and made[memory][0].startswith(STORE):
            chain.insert(0, memory)
            v, at, memory = made[memory][1]
            found.insert(0, (made[chain[0]][0], v, at))
        since: dict[Value, int] = {given: 0}
        if chain and memory is not given:
            raise Unsupported('the memory that comes back is not the one that was given')
        if memory is given:
            if b.leaves is None:
                b.result = b.result[0] if isinstance(b.result, tuple) else None
            since.update({m: i for i, m in enumerate(chain, 1)})
        for box, out, args in b.ops:
            if box.startswith('x86_load') and args[1] not in since or box.startswith(STORE) and out not in since:
                raise Unsupported('this function still uses its own stack, which cannot be written as assembly yet')
        b.ops = [op for op in b.ops if not op[0].startswith(STORE)]
        for out in chain:
            del made[out]
        return found, since

    def fuse(self, b: Block) -> None:
        """Compare and choose, or add the carry flag, in one go, when the comparison is used for nothing else."""
        uses, after = how_often(v for _, _, args in b.ops for v in args if isinstance(v, Var)), b.after()
        for op in list(b.ops):
            box, out, args = op
            if box in WITH_CARRY:
                made = next((o for o in b.ops if o[1] is args[2] and o[0] in CARRIES), None)
                if made and args[2] not in after and uses[args[2]] == 1:
                    b.ops[b.ops.index(op)] = (f'{box} {made[0]}', out, [*args[:2], *made[2]])
                    b.ops.remove(made)
        for op in list(b.ops):
            box, out, args = op
            if box == 'x86_equal' and args[1] == 0 and args[0] not in after and uses[args[0]] == 1 and (
                    made := next((o for o in b.ops if o[1] is args[0] and len(o[2]) == 2 and o[0] in self.rules.single and self.rules.get(o[0]).flag), None)):
                b.ops[b.ops.index(op)] = ('not ' + made[0], out, made[2])
                b.ops.remove(made)
        for op in list(b.ops):
            box, out, args = op
            made = next((o for o in b.ops if box == 'x86_choose' and o[1] is args[0] and o[0] != 'x86_choose' and len(o[2]) == 2
                         and o[0] in self.rules.single and self.rules.get(o[0]).flag), None)
            if made and args[0] not in after and uses[args[0]] == 1:
                b.ops[b.ops.index(op)] = ('choose ' + made[0], out, [*made[2], *args[1:]])
                b.ops.remove(made)

    def drop_inputs(self) -> None:
        """Without the inputs of loops that only decide what they are themselves the next time, and what is worked out for them."""
        used: dict[str, set[int]] = {n: set() for n in self.blocks}

        def live(b: Block) -> set[Var]:
            """What the tests and the answer need, before the block."""
            if b.branch:
                now = needs(list(b.branch[1:3])) | live(b.branch[3]) | live(b.branch[4])
            elif b.jump:
                now = needs([v for i, v in enumerate(b.jump[1]) if i in used[b.jump[0]]])
            else:
                now = b.after()
            for k in range(len(b.ops) - 1, -1, -1):
                if b.ops[k][1] in now:
                    now |= needs(b.ops[k][2])
            return now
        more = True
        while more:
            found = {n: {i for i, v in enumerate(b.inputs) if v in live(b)} for n, b in self.blocks.items()}
            more, used = found != used, found
        for b in self.every_block():
            if b.jump:
                b.jump = (b.jump[0], [v for i, v in enumerate(b.jump[1]) if i in used[b.jump[0]]])
        for n, b in self.blocks.items():
            b.inputs = [v for i, v in enumerate(b.inputs) if i in used[n]]
        used = {n: set(range(len(b.inputs))) for n, b in self.blocks.items()}
        for b in self.every_block() if self.blocks else []:
            now = live(Block(branch=b.branch, jump=b.jump, result=b.result))
            kept: list[tuple[str, Var, list[Value]]] = []
            for op in reversed(b.ops):
                if op[1] in now:
                    now |= needs(op[2])
                    kept.append(op)
            b.ops = kept[::-1]

    def every_block(self) -> list[Block]:
        out, todo = [], [self.main, *self.blocks.values()]
        while todo:
            b = todo.pop()
            out.append(b)
            if b.branch:
                todo += b.branch[3:]
        return out

    def frugal(self) -> bool:
        """Put the operations of each block in an order in which fewer numbers are needed at the same time, and say whether that is another one."""
        changed = False
        number: dict[Var, int] = {}

        def of(vs: Iterable[Var]) -> Any:
            return as_list(sorted(number.setdefault(v, len(number) + 1) for v in vs))
        for b in self.every_block():
            order = items(placing.frugal(as_list((i, (items(of([out]))[0], of(needs(args)))) for i, (_, out, args) in enumerate(b.ops)), of(b.after())))
            changed = changed or order != sorted(order)
            b.ops = [b.ops[i] for i in order]
        return changed

    def most(self) -> int:
        """The most numbers that are needed at the same time."""
        return max(len(vs) for b in self.every_block() for vs in b.needed())

    def block(self, name: str, given: list[Value]) -> Block:
        g = self.parts[name].body
        b = Block()
        value: dict[int, Value] = dict(zip(g.inputs(), given))
        done: dict[Any, Var] = {}
        for e in topological(g):
            box = str(g.edge_data(e).value)
            src = [value[v] for v in g.source(e)]
            if box == 'x86_not':
                box, src = 'x86_equal', [src[0], 0]
            out = list(g.target(e))
            c = constant(box)
            if box.startswith('p.'):
                _, k, *at = box.split('.')
                value[out[0]] = p = self.pointers[int(k)]
                if not at:
                    continue
                box, src = 'x86_add64', [p, int(at[0].replace('m', '-'))]
            if box == 'del':
                continue
            if box == 'copy':
                value.update({v: src[0] for v in out})
            elif box.startswith('quote.'):
                value[out[0]] = box
            elif isinstance(c, int):
                value[out[0]] = signed(c, WORD)
            elif box == 'cons':
                value[out[0]] = (src[0], src[1])
            elif box in ('fst', 'snd') and isinstance(src[0], tuple):
                value[out[0]] = src[0][box == 'snd']
            elif box == 'x86_apart' and isinstance(src[0], Var):
                self.away.add(src[0])
                value[out[0]] = src[0]
            elif box in ('x86_low64', 'x86_apart', 'x86_memory', 'x86_kept') or box.startswith('x86_when_'):
                value[out[0]] = src[box in SECOND]       # which it is, in the branches where it is used
            elif box == 'ite':
                value[out[0]] = src
            elif box == 'run' and isinstance(src[0], list):
                test, yes, no = src[0]
                self.end(b, test, *(self.block(str(q)[len('quote.'):], [src[1]]) for q in (yes, no)))
                return b
            elif box in self.loops:
                b.jump = (box, src)
                return b
            elif box in self.rules.single and (self.reads or not box.startswith(('x86_load', 'x86_store'))):
                # work out the same thing only once
                key = (box, *src)
                if key not in done:
                    done[key] = Var()
                    b.ops.append((box, done[key], src))
                value[out[0]] = done[key]
            else:
                what = 'code that still uses memory' if box.startswith(('x86_load', 'x86_store')) else f'the box {box}'
                raise Unsupported(f'{what} cannot be written as assembly yet')
        b.result = value[g.outputs()[0]]
        return b

    def end(self, b: Block, test: Value, yes: Block, no: Block) -> None:
        """Compare and jump in one go, when the test is used for nothing else."""
        box, left, right = 'x86_equal', test, 0
        made = next((op for op in b.ops if op[1] is test and len(op[2]) == 2 and self.rules.get(op[0]).flag and op[0] != 'x86_choose'), None)
        if made and test not in yes.before() | no.before() and not any(test in op[2] for op in b.ops):
            b.ops.remove(made)
            box, _, (left, right) = made
        else:
            yes, no = no, yes
        b.branch = (box, left, right, yes, no)


class Choices(dict[int, int]):
    """The choices of one try, made when placing.py asks for them: 2 * how many before + 0 for a number below 2 ** 53, + 1 for 0 or 4."""

    def __init__(self, pick: Random) -> None:
        self.pick = pick

    def __bool__(self) -> bool:
        return True

    def get(self, key: int, default: Any = None) -> int:
        if key not in self:
            self[key] = self.pick.choice((0, 0, 4)) if key % 2 else int(self.pick.random() * 2**53)
        return self[key]


class Emitter:
    """Writes the program. placing.py says which registers it uses, and here is what the operations are called."""

    def __init__(self, program: Program) -> None:
        self.p, self.rules = program, program.rules
        self.number: dict[Var, int] = {}
        self.says: dict[int, Callable[[str, int, Any], str]] = {}     # an operation -> the text of its instructions
        self.sets: dict[int, str] = {}                                # an operation that gives 0 or 1 -> its condition
        self.compares: list[tuple[Choice, str]] = []                  # an instruction that compares, and the condition to test then
        self.jumps: dict[int, list[str]] = {}                         # a test -> its condition, and the one after `testq` if that says enough
        self.loops = {n: k for k, n in enumerate(program.blocks, 1)}
        main = program.main
        if len(main.inputs) > len(ARGUMENTS):
            raise Unsupported('more than six arguments are not supported')
        self.main = self.values(main.inputs), self.block(main)
        self.others = as_list((self.loops[n], (self.values(b.inputs), self.block(b))) for n, b in program.blocks.items())

    # --- the program as numbers
    def of(self, vs: Iterable[Var]) -> Any:
        return as_list(sorted(self.number.setdefault(v, len(self.number) + 1) for v in vs) if isinstance(vs, (set, frozenset)) else
                       [self.number.setdefault(v, len(self.number) + 1) for v in vs])

    def value(self, v: Value) -> Any:
        if isinstance(v, Place):
            return 'm', (('v', self.number[v.base]), ('n', v.offset))
        if isinstance(v, Var):
            return 'v', self.number.setdefault(v, len(self.number) + 1)
        if not isinstance(v, int):
            raise Unsupported('a pair is left in the program')
        return 'n', v

    def values(self, vs: Iterable[Value]) -> Any:
        return as_list(map(self.value, vs))

    def block(self, b: Block) -> Any:
        after = b.needed()
        ops = []
        for (box, out, args), now, later in zip(b.ops, after, after[1:]):
            if out in later or box.startswith(STORE):
                i = len(self.says) + 1
                self.says[i] = lambda word, r, x: ''
                kind, given, rest = self.operation(i, box, args)
                outs = 0 if box.startswith(STORE) else (self.value(out)[1], 0)
                ops.append((i, (kind, ((self.values(given), rest), (outs, (self.of(needs(args)), (self.of(now), self.of(later))))))))
        if b.jump:
            return as_list(ops), ('goes', (self.loops[b.jump[0]], self.values(b.jump[1])))
        if not b.branch:
            return as_list(ops), ('gives', 0 if b.result is None else self.value(b.result))
        box, left, right, yes, no = b.branch
        i = len(self.jumps) + 1
        self.jumps[i] = []
        compared = self.compare(box, left, right)
        self.jumps[i].append(self.flag(compared))
        both = None
        if (box == 'x86_equal' and isinstance(right, int) and right == 0 and isinstance(left, Var)
                and left not in yes.before() | no.before() and b.ops and b.ops[-1][1] is left and b.ops[-1][0] == 'x86_and'):
            both = self.rules.of.get(('n.0', 'x86_and', box))
        if both:
            self.jumps[i].append(both.flag)
        ways: list[Any] = []
        early = []
        for arm, other in ((yes, no), (no, yes)):
            ways.append(0)
            if arm.jump and not arm.ops:
                loop, args = arm.jump
                ways[-1] = self.loops[loop], (self.values(args), 0)
                others = (needs([left, right]) | other.before()) - {v for v in args if isinstance(v, Var)}
                early.append((self.loops[loop], (self.values(args), self.of(others))))
        return as_list(ops), ('asks', (i, (compared, (self.block(yes), (self.block(no), (self.of(after[-1]), (as_list(early), (
            (self.number[left], ops[-1][0]) if both else 0, (ways[0], (ways[1], self.of(yes.before() | no.before())))))))))))

    def compare(self, box: str, a: Value, b: Value) -> Any:
        """A comparison, as placing.py takes it."""
        c = self.rules.get(box)
        if c.turns and isinstance(a, int):
            a, b = b, a
        kind = 2 if box == 'x86_carry64' else 0
        flag = c.flag
        if not kind and isinstance(b, int) and b == 0 and (zero := self.rules.of.get(tuple(sorted((box, 'n.0'))))):
            c, kind, flag = zero, 1, zero.flag
        self.compares.append((c, flag))
        return len(self.compares) - 1, (kind, (self.value(a), self.value(b)))

    def flag(self, compared: Any) -> str:
        return self.compares[compared[0]][1]

    def operation(self, i: int, box: str, args: list[Value]) -> tuple[str, list[Value], Any]:
        """Which kind of operation it is, what it works on, and the rest that placing.py has to know. Puts its text in `says`."""
        rules = self.rules

        def says(text: Callable[[str, int, Any], str]) -> None:
            self.says[i] = text

        def widen(c: Choice) -> Any:
            return as_list(keeps(n) for n in c.names[1:])

        def simple(name: str, short: bool, extra: str = '', c: Optional[Choice] = None, wide: bool = False) -> None:
            """`name extra, source, register`"""
            def text(word: str, r: int, x: Any) -> str:
                if word == 'widen':
                    assert c
                    return f'{c.names[x]} {register(r, 32)}, {register(r)}'
                bits = 32 if short else WORD
                return f'{name} ' + ', '.join([*([extra] if extra else []), *([shown(x, bits)] if x else []), register(r, bits)])
            says(text)
        if box == 'constant':
            return 'big', args, 0
        if box == 'low_half':
            return 'low', [], 0                  # the mulq just before left it there
        if box.startswith('choose '):
            left, right, a, b = args
            compared = self.compare(box.split()[1], left, right)
            flag, opposite = self.flag(compared), rules.opposite(self.flag(compared))
            says(lambda word, r, x: f'cmov{flag if x[0] else opposite} {register(x[1])}, {register(r)}')
            return 'pick', [a, b], compared
        if box.startswith('not '):
            compared = self.compare(box[4:], *args)
            self.sets[i] = rules.opposite(self.flag(compared))
            return 'flag', [], compared
        if box.startswith(WITH_CARRY):
            box, *how = box.split()
            a, b, *carry = args
            simple(rules.get(box).name.removesuffix('.c'), False)
            borrows = box == 'x86_borrows64'
            if borrows:
                self.sets[i] = rules.get(box).flag
            zero = isinstance(a, int) and isinstance(b, int) and a == b == 0
            return 'carry', [a, b], (2 if borrows else 0 if zero else 1 if box == 'x86_adc64' else 3,
                                     ('from', self.compare(how[0], carry[0], carry[1])) if how else ('bit', self.value(carry[0])))
        if box.startswith(STORE):
            v, to = args
            bits = int(box.split()[0][len(STORE):])
            if bits < WORD and isinstance(v, int):
                v = signed(v, bits)
            name = rules.get(*box.split()).name.split('.')[0]
            says(lambda word, r, x: f'{name} {shown(x[0], bits)}, {shown(x[1])}')
            return 'store', [v, to], keeps(name)
        place = next((v for v in args if isinstance(v, Place)), None)
        if place and box.startswith('zero_'):
            c = rules.get(place.box, place.box.replace('load', 'zero'))
        elif place and not box.startswith('x86_load'):
            c = rules.get(place.box, box)
        else:
            c = rules.get(box)
        if len(args) == 2 and isinstance(args[0], int):
            args = args[::-1] if rules.times(box, args[0]) else args
        if len(args) == 2 and (better := rules.times(box, args[1])):
            c = better
            args = [args[0], c.number]
        name = c.name.split('.')[0]
        short = name.endswith('l')
        if name == 'leaq':
            scale = c.name.split('.')[1]
            says(lambda word, r, x: f'{name} ({register(x[0])},{register(x[0])},{scale}), {register(r)}')
            return 'times', args[:1], 0
        if name == 'negq':
            simple(name, False)
            return 'neg', args[:1], 0
        if c.name in ('mulq.1', 'imulq.1'):
            if all(isinstance(v, int) for v in args):
                raise Unsupported('a product of two constants is left')
            says(lambda word, r, x: f'{name} {register(x)}')
            return 'mul', args, REGISTER[('rax', 'rdx')[c.answer]]
        if name[:-1] in ('popcnt', 'tzcnt', 'lzcnt', 'blsr', 'blsi', 'blsmsk'):
            simple(name, short, c=c)
            return 'count', args[:1], widen(c)
        if name[:-1] in ('bswap', 'bsf', 'bsr'):
            simple(name, short, c=c)
            return ('swap', args[-1:], widen(c)) if name[:-1] == 'bswap' else ('over', [args[0], args[-1]], widen(c))
        if name == 'andnq':
            says(lambda word, r, x: f'{name} {register(x[0])}, {register(x[1])}, {register(r)}')
            return 'andn', args, 0
        if c.names[-1] != 'set' and name in ('addq', 'subq', 'imulq', 'andq', 'orq', 'xorq', 'addl', 'subl', 'imull', 'btsq', 'btrq', 'btcq', 'btsl', 'btrl', 'btcl'):
            minus = box == 'x86_sub64'
            simple(name, short, c=c)
            whole = self.says[i]

            def text(word: str, r: int, x: Any) -> str:
                if word != 'lea':
                    return whole(word, r, x)
                a, (kind, b) = x
                return f'leaq ({register(a)},{register(b)}), {register(r)}' if kind == 'r' else f'leaq {-b if minus else b}({register(a)}), {register(r)}'
            says(text)
            return 'two', args, (int(c.turns), (int((box,) in rules.apart), (int(minus), (int(name == 'addq'), (int(name in SETS_FLAGS), widen(c))))))
        if c.name.endswith('.load'):
            simple(name, short)
            return 'load', args[:1], (keeps(name), int(name == 'movq'))
        if name[:4] in ('shld', 'shrd'):
            a, b, by = args if name[:4] == 'shld' else (args[1], args[0], args[2])        # a is the destination
            if not isinstance(by, int):
                raise Unsupported('a shift by an unknown number of places cannot be written as assembly yet')
            simple(name, short, f'${by % (32 if short else WORD)}', c)
            return 'over', [b, a], widen(c)
        if name[:3] in ('shl', 'shr', 'sar', 'rol', 'ror'):
            a, by = args
            if not isinstance(by, int):
                raise Unsupported('a shift by an unknown number of places cannot be written as assembly yet')
            as_lea = rules.apart.get(tuple(sorted((box, atom(by)))))
            count = by % (32 if short else WORD)
            simple(name, short, f'${count}', c)
            shift = self.says[i]
            times = '' if as_lea in (None, 'leaq.twice') else str(as_lea).split('_')[1]
            says(lambda word, r, x: shift(word, r, x) if word != 'lea' else
                 f'leaq 0(,{register(x[0])},{times}), {register(r)}' if times else f'leaq ({register(x[0])},{register(x[0])}), {register(r)}')
            return 'shift', [a], (int(as_lea is not None), (int(name in SETS_FLAGS and count != 0), widen(c)))
        if name.startswith('mov'):
            size = name[-2] if len(name) > len('movl') else name[-1]         # movzbl reads a byte
            part = {'b': 8, 'w': 16, 'l': 32}[size]
            says(lambda word, r, x: f'{name} {shown(x, part)}, {register(r, 32 if short else WORD)}')
            return 'part', args[:1], keeps(name)
        if c.names[-1][:-1] in ('idiv', 'div'):          # rdx is the upper half of what is divided: the sign of rax, or 0
            last = c.names[-1]
            before = c.name if len(c.names) > 1 else 'xorl %edx, %edx'
            says(lambda word, r, x: before if word == 'sign' else f'{last} {register(x, 32 if last[-1] == "l" else WORD)}')
            return 'div', args, REGISTER[('rax', 'rdx')[c.answer]]
        if c.names[-1] == 'set':
            compared = self.compare(box, args[0], args[1])
            self.sets[i] = self.flag(compared)
            return 'flag', [], compared
        if c.names != ['testq', 'cmovq']:
            raise Unsupported(f'writing {" and ".join(c.names)} for the box {box} is not supported')
        says(lambda word, r, x: f'cmov{c.flag} {register(x[1])}, {register(r)}')
        return 'pickby', args, 0

    # --- writing it
    def lines(self, registers: Any, choices: Any, limit: int = 0) -> list[Line]:
        """One try. Nothing if there are not enough registers."""
        return items(placing.function(self.main, self.others, (int(choices != 0), (choices, (registers, limit)))))

    def again(self, registers: Any, choices: dict[int, int], limit: int = 0) -> list[Line]:
        """The same try once more, in Python and in Chyp."""
        return items(placing.written(self.main, self.others, registers, as_list(sorted(choices.items())), limit))

    def text(self, lines: list[Line]) -> str:
        name = self.p.name
        saved, start, needing = saving(lines)
        told: list[str] = []
        for i, l in enumerate(reversed(lines)):
            if i == start:
                told += [f'pushq {register(r)}' for r in saved]
            if i in needing and l[1][1][0] == 'ret':
                told += [f'popq {register(r)}' for r in reversed(saved)]
            told.append(self.line(l))
        body = ''.join((t if t.endswith(':') else '\t' + t.replace(' ', '\t', 1)) + '\n' for t in told)
        return (f'\t.text\n\t.globl\t{name}\n\t.type\t{name}, @function\n{name}:\n{body}'
                f'\t.size\t{name}, .-{name}\n\t.section\t.note.GNU-stack,"",@progbits\n')

    def line(self, l: Line) -> str:
        _, (r, (word, x)) = l
        if word in ('mov', 'swap'):
            return plain(l)
        if word == 'label':
            return f'.L{x}:'
        if word == 'jump':
            return f'jmp .L{x}'
        if word in ('if', 'unless'):
            flag = self.jumps[x[0]][x[1][0]]
            return f'j{flag if word == "if" else self.rules.opposite(flag)} .L{x[1][1]}'
        if word == 'ret':
            return 'ret'
        if word == 'set':
            return f'set{self.sets[x]} {register(r, 8)}'
        if word == 'wide':
            return f'movzbl {register(r, 8)}, {register(r, 32)}'
        if word == 'test':
            return f'testq {shown(x[1])}, {shown(x[0])}'
        if word == 'carry':
            return f'{self.compares[x[0]][0].name.split(".")[0]} {shown(x[1])}, {register(r)}'
        if word == 'zero':
            return f'{self.compares[x[0]][0].name} {register(x[1])}, {register(x[1])}'
        if word == 'cmp':
            c, (left, right) = self.compares[x[0]][0], x[1]
            bits = 32 if c.name.endswith('l') else WORD
            return f'{c.name} {shown(right, bits)}, {register(left, bits)}'
        if word == 'sign':
            return self.says[x](word, r, 0)
        if word == 'bit':
            return f'{self.rules.get("x86_bt64").name} $0, {register(x)}'
        return self.says[x[0]](word, r, x[1][0] if word == 'sum' else x[1])


def given_back(lines: list[Line]) -> list[int]:
    """The registers in use that a C function has to give back as they were. They are put on the stack first."""
    return sorted({r for _, (r, _) in lines if len(FREE) < r < STACK})


def goes_to(lines: list[Line]) -> list[list[int]]:
    """Where each of these lines may go on, the first line first."""
    words = [l[1][1] for l in lines]
    labels = {x: i for i, (word, x) in enumerate(words) if word == 'label'}
    return [[] if word == 'ret' else [labels[x]] if word == 'jump' else [i + 1, labels[x[1][1]]] if word in ('if', 'unless') else [i + 1]
            for i, (word, x) in enumerate(words)]


def saving(lines: list[Line]) -> tuple[list[int], int, set[int]]:
    """The registers to put on the stack, before which line, and the lines from there on, which give them back before they return. The first line
    is 0 here. That is not always the start: where a test leads to a part that needs these registers and one that does not, only the first
    saves them. No way leads into that part but through its start, and only there are numbers on the stack."""
    saved = given_back(lines)
    if not saved:
        return [], 0, set()
    lines = lines[::-1]
    after = goes_to(lines)
    uses = {i for i, (_, (r, _)) in enumerate(lines) if len(FREE) < r < STACK or r >= STACK}
    best = 0, set(range(len(lines)))
    for i, (_, (_, (word, _))) in enumerate(lines[:-1]):
        if word not in ('if', 'unless', 'label'):
            continue
        part: set[int] = set()
        todo = [i + 1]
        while todo:
            if (k := todo.pop()) not in part:
                part.add(k)
                todo += after[k]
        if uses <= part and i not in part and len(part) < len(best[1]) and all(
                (j, k) == (i, i + 1) for j, ks in enumerate(after) if j not in part for k in ks if k in part):
            best = i + 1, part
    return saved, *best


def keeps(name: str) -> int:
    return 2 if name in KEEPS_FLAGS else 0


def price(lines: list[Line]) -> int:
    """`cost` of these lines, the last one first, and of putting registers on the stack and back."""
    saved, _, needing = saving(lines)
    saves = len(saved) * (1 + sum(word == 'ret' for i, (_, (_, (word, _))) in enumerate(reversed(lines)) if i in needing))
    lines = lines[::-1]
    labels = {x: i for i, (_, (_, (word, x))) in enumerate(lines) if word == 'label'}
    return saves + weight(tuple((3 if word == 'swap' else int(word != 'label'),
                         labels[x] if word == 'jump' else labels[x[1][1]] if word in ('if', 'unless') else -1) for _, (_, (word, x)) in lines))


def on_stack(parts: list[Part], rules: Picks, pointers: Sequence[int] = ()) -> int:
    """How many stores to the function's own stack are left out without a proof, in a function with a loop."""
    return Program(parts, rules, True, fit=False, pointers=pointers, away=True).left_out


TRIES = 1000
ORDERS = 40
BELOW = 128 // SLOT             # numbers fit in the 128 bytes below rsp that a C function may use as they are
LIMITS = range(11, 16)          # how many registers may be in use before a number goes to the stack


def assembly(parts: list[Part], rules: Picks, reads: bool = False, pointers: Sequence[int] = (), apart: Sequence[Apart] = (),
             away: bool = False) -> str:
    """The program, with the registers that need the fewest instructions among many tries.
    Which register holds a value changes nothing in the diagram: it is where a wire is drawn."""
    programs = [Program(parts, rules, reads, pointers=pointers, apart=apart, away=away)]
    if reads:
        # sharing constants and the order of the steps decide how many registers are in use
        programs += [Program(parts, rules, reads, share, order=Random(k) if k else None, tall=k % 2 == 0, pointers=pointers, apart=apart, away=away)
                     for share in (True, False) for k in range(ORDERS)]
        programs.insert(1, Program(parts, rules, reads, share=False, pointers=pointers, apart=apart, away=away))
    emitters = []
    for k, program in enumerate(programs):
        try:
            emitters.append((Emitter(program), TRIES if k < 2 else TRIES // 20))
        except Unsupported:                      # this cannot be written at all
            if not reads:
                raise
    if not reads and emitters:                   # the same steps in another order
        program = Program(parts, rules, pointers=pointers, apart=apart, away=away)
        if program.frugal():
            emitters.append((Emitter(program), TRIES))
    # first with the registers that a C function may use. Only if they are not enough, also those that it has to give back, and the stack
    for all_of_them in (False, True):
        best: Optional[tuple[int, Emitter, Any, dict[int, int], int]] = None
        for emitter, tries in emitters:
            if not all_of_them and emitter.p.most() > len(FREE):
                continue
            for seed in range(-1, tries):
                pick = Random(seed)
                names = pick.sample(FREE, len(FREE)) if seed >= 0 else FREE
                limit = 0
                if all_of_them:
                    names = [*names, *(pick.sample(KEEPS, len(KEEPS)) if seed >= 0 else KEEPS)]
                    limit = pick.choice(LIMITS) if seed >= 0 else LIMITS[-1]
                registers = as_list(map(REGISTER.get, names))
                choices = Choices(pick) if seed >= 0 else {}
                lines = emitter.lines(registers, choices if seed >= 0 else 0, limit)
                if any(r >= STACK + BELOW for _, (r, _) in lines):
                    continue
                if lines:
                    if best is None or price(lines) < best[0]:
                        best = price(lines), emitter, registers, choices, limit
                elif seed < 0 and not reads and not all_of_them:         # it ran out of registers
                    break
        if best:
            _, emitter, registers, choices, limit = best
            return emitter.text(emitter.again(registers, choices, limit))
    raise Unsupported('this needs more registers than there are, and more places on the stack than are supported')


@lru_cache(1 << 16)
def weight(lines: tuple[tuple[int, int], ...]) -> int:
    return weigh(list(lines))


def cost(text: str) -> int:
    """How many instructions there are, where one in a loop counts as ten, and an exchange takes as long as three moves."""
    lines = [l.split() for l in text.splitlines() if l.strip()]
    labels = {l[0][:-1]: i for i, l in enumerate(lines) if l[0].endswith(':')}
    return weight(tuple((3 if l[0] == 'xchgq' else int(l[0][0] != '.' and l[0][-1] != ':'), labels[l[1]] if l[0][0] == 'j' and l[0][-1] != ':' else -1) for l in lines))


# ------------------------------------------------------------ do two programs do the same steps?

LOW_BITS = {'x86_store8': 8, 'x86_store16': 16, 'x86_store32': 32}         # all that they look at in what they store
LAST_32 = ('x86_low32', 'x86_zero32', 'x86_sar32', 'x86_shr32', 'x86_store32')          # look at 32 bits of their first input
BY_BITS = ('x86_mul64', 'x86_and', 'x86_or', 'x86_xor')         # the last 32 bits come from those of the inputs, as in sums. Not x86_not: it is x == 0
SIGNED_32 = ('x86_low8', 'x86_zero8', 'x86_low16', 'x86_zero16', 'x86_low32', 'x86_sar32', 'x86_shr32', 'x86_load32')       # x86_low32 changes nothing
DIVISIONS_32 = ('x86_quot32', 'x86_rest32', 'x86_uquot32', 'x86_urest32')
BOTH_32 = (*DIVISIONS_32, 'x86_equal32', 'x86_less32', 'x86_below32')                 # look at 32 bits of both inputs
ZEROS_32 = ('x86_zero8', 'x86_zero16', 'x86_zero32', *DIVISIONS_32)       # the upper half is 0
Sum = dict[str, int]                 # how often each value is in it. '' stands for 1


def naming(rules: Picks) -> Callable[[str, list[str]], str]:
    """A function that gives a value a name, from its box and the names of the inputs. Two values have one name only if they are
    equal, whatever the inputs are. Every value here is a register, which has WORD bits."""
    terms: dict[str, list[str]] = {}         # what an xor puts together, however it is grouped
    sums: dict[str, Sum] = {}                # what is added up in a value, however it is grouped
    last: dict[str, str] = {}                # a value that has the same last 32 bits, and is made without cutting
    short: set[str] = set()                  # what x86_low32 does not change
    zeros: set[str] = set()                  # what x86_zero32 does not change

    def number(x: str) -> bool:
        return x.lstrip('-').isdigit()

    def sum_of(x: str) -> Sum:
        return {'': int(x)} if number(x) else sums.get(x, {x: 1})

    def added(parts: Iterable[tuple[Sum, int]], bits: int = WORD) -> str:
        """The name of a sum of sums, each taken so many times."""
        total: Sum = {}
        for part, times in parts:
            for x, n in part.items():
                total[x] = total.get(x, 0) + n * times
        total = {x: k for x, n in sorted(total.items()) if (k := signed(n, bits))}
        if not set(total) - {''}:
            return str(total.get('', 0))
        if len(total) == 1 and 1 in total.values():
            return next(iter(total))
        out = hashlib.sha256(repr(total).encode()).hexdigest()
        sums[out] = total
        return out

    def last_32(x: str) -> str:
        if number(x) or x in sums:
            return added([(sum_of(last_32(y)) if y else {'': 1}, n) for y, n in sum_of(x).items()], 32)
        return last.get(x, x)

    def digest(box: str, args: list[str]) -> str:
        if box == 'x86_low32' and args[0] in short:
            return args[0]
        if box == 'x86_zero32' and args[0] in zeros:
            return args[0]
        if box in LAST_32:
            args = [last_32(args[0]), *args[1:]]
        if box in BOTH_32:
            args = [last_32(x) for x in args]
        if box in ('x86_low32', 'x86_zero32') and number(args[0]):
            return args[0] if box == 'x86_low32' else str(int(args[0]) % 2**32)
        small = box == 'x86_and' and any(number(x) and 0 <= int(x) < 2**31 for x in args)
        if small:                            # only the last 31 bits are kept, so cutting before or after changes nothing
            args = [last_32(x) for x in args]
        out = whole(box, args)
        if small:
            short.add(out)
        if box in ('x86_low32', 'x86_zero32'):
            last[out] = args[0]
        elif box in BY_BITS and out not in sums and (cut := [last_32(x) for x in args]) != args:
            last[out] = digest(box, cut)
        if box in SIGNED_32:
            short.add(out)
        if box in ZEROS_32:
            zeros.add(out)
        return out

    def whole(box: str, args: list[str]) -> str:
        if box in ('x86_and', 'x86_or') and args[0] == args[1]:
            return args[0]                   # and_same, or_same
        if box == 'x86_xor':
            # equal terms cancel, and constants become one
            args = [str(x) for _, x in left_over([(0, int(t)) if number(t) else (1, t) for a in args for t in terms.get(a, [a])])]
        if box in LOW_BITS and number(args[0]):
            args = [str(int(args[0]) % 2 ** LOW_BITS[box]), *args[1:]]
        if box == 'x86_adc64':
            args = sorted([args[0], args[2]]) + [args[1]]
        if box in WIDE:
            return digest('x86_low32', [digest(WIDE[box], args)])
        if box in ('x86_add64', 'x86_sub64'):
            return added([(sum_of(args[0]), 1), (sum_of(args[1]), 1 if box == 'x86_add64' else -1)])
        if box == 'x86_mul64' and any(map(number, args)):
            by, x = args if number(args[0]) else args[::-1]
            return added([(sum_of(x), int(by))])
        if box in ('x86_shl64', 'x86_shl32') and number(args[1]):
            bits = int(box[-2:])
            found = added([(sum_of(args[0]), 2 ** (int(args[1]) % bits))])
            return found if bits == WORD else digest('x86_low32', [found])
        if box == 'x86_equal' and all(not number(x) or signed(int(x), WORD) == int(x) for x in args):
            # two are equal when their difference is 0, and `subq` sets the flags like `cmpq`
            args = [min(added([(sum_of(args[0]), n), (sum_of(args[1]), -n)]) for n in (1, -1)), '0']
        turns = box in rules.single and rules.single[box].turns or box == 'x86_carry64'
        out = hashlib.sha256(' '.join([box, *(sorted(args) if turns else args)]).encode()).hexdigest()
        if box == 'x86_xor':
            terms[out] = args
            if len(args) == 1:
                return args[0]
        return out
    return digest


def matches(left: Sequence[str], right: Sequence[str], used: tuple[int, ...] = ()) -> Iterator[tuple[int, ...]]:
    """Every order of `right` that makes it `left`. A loop may have 15 inputs, so not every order is tried."""
    if len(used) == len(left):
        yield used
        return
    for i, x in enumerate(right):
        if x == left[len(used)] and i not in used:
            yield from matches(left, right, (*used, i))


def same_program(first: list[Part], second: list[Part], rules: Picks, reads: bool = False,
                 pointers: Sequence[int] = (), away: bool = False) -> bool:
    """Whether they compute the same values, take the same tests and go round the
    same loops, up to the order of operands and of a loop's inputs."""
    p, q = [Program(parts, rules, reads, fit=False, pointers=pointers, away=away) for parts in (first, second)]
    pairs: dict[tuple[str, str], tuple[int, ...]] = {}

    digest = naming(rules)

    def same(a: Block, b: Block, x: dict[Var, str], y: dict[Var, str]) -> bool:
        def of(v: Value, known: dict[Var, str]) -> str:
            if isinstance(v, tuple):
                return ' and '.join(of(x, known) for x in v)
            return known.get(v, 'memory') if isinstance(v, Var) else str(v)
        for block, known in ((a, x), (b, y)):
            for box, out, args in block.ops:
                known[out] = digest(box, [of(v, known) for v in args])
        if a.branch and b.branch:
            if digest(a.branch[0], [of(v, x) for v in a.branch[1:3]]) != digest(b.branch[0], [of(v, y) for v in b.branch[1:3]]):
                return False
            return same(a.branch[3], b.branch[3], dict(x), dict(y)) and same(a.branch[4], b.branch[4], dict(x), dict(y))
        if a.jump and b.jump:
            left, right = [of(v, x) for v in a.jump[1]], [of(v, y) for v in b.jump[1]]
            key = (a.jump[0], b.jump[0])
            if len(left) != len(right):
                return False
            if key in pairs:
                return left == [right[i] for i in pairs[key]]
            for order in matches(left, right):
                saved = dict(pairs)
                pairs[key] = order
                m, n = p.blocks[key[0]], q.blocks[key[1]]
                marks = [f'{key} {i}' for i in range(len(left))]
                if same(m, n, dict(zip(m.inputs, marks)), {n.inputs[i]: s for i, s in zip(order, marks)}):
                    return True
                pairs.clear()
                pairs.update(saved)
            return False
        if a.branch or b.branch or a.jump or b.jump:
            return False
        return of(a.result, x) == of(b.result, y)
    both = min(len(p.main.inputs), len(q.main.inputs))
    if any(v in r.main.before() for r in (p, q) for v in r.main.inputs[both:]):
        return False                     # the last arguments may be missing only where they are not used
    marks = [f'input {i}' for i in range(max(len(p.main.inputs), len(q.main.inputs)))]
    return same(p.main, q.main, dict(zip(p.main.inputs, marks)), dict(zip(q.main.inputs, marks)))
