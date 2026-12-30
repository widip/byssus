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
from itertools import permutations
from random import Random
from typing import Any, Callable, Optional, Sequence

from ..diagram import Unsupported, atom
from ..kernel.graph import Graph
from ..loader import Loaded, constant, load, topological
from ..rewriter import Part
from ..specialize import PRELUDE
from ..numbers import signed
from .decide import WIDE
from .said import Apart
from .moves import in_order
from .places import Bytes, firsts, known_apart
from .plan import after_each, free, heights, homes, in_turn, swapped
from .registers import ARGUMENTS
from .users import how_often, several
from .alike import left_over, weigh

SECOND = ('x86_when_less_2', 'x86_when_not_less_2')
STORE = 'x86_store'
FREE = ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11']     # a C function may use these
LOW32 = {'rax': 'eax', 'rcx': 'ecx', 'rdx': 'edx', 'rsi': 'esi', 'rdi': 'edi', **{f'r{i}': f'r{i}d' for i in range(8, 12)}}
LOW16 = {r: n[1:] if n[0] == 'e' else r + 'w' for r, n in LOW32.items()}
LOW8 = {'rax': 'al', 'rcx': 'cl', 'rdx': 'dl', 'rsi': 'sil', 'rdi': 'dil', **{f'r{i}': f'r{i}b' for i in range(8, 12)}}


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
                # in front of another box, these only say what size the number on the wire has
                key = tuple(sorted([b for b in left if b not in ('x86_low64', 'x86_low32')] or left))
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
                 apart: Sequence[Apart] = ()) -> None:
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
        self.main = self.fresh(self.name)
        if reads:
            if self.loops:
                raise Unsupported('loops that stay cannot be written yet in a function that reads memory')
            self.memory = self.main.inputs.pop(0)
            if fit:
                self.reading_all(self.main)
        self.blocks = {n: self.fresh(n) for n in self.loops}
        self.drop_inputs()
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

    def reading_all(self, b: Block) -> None:
        """The branches first: afterwards they do not ask for memory any more."""
        if b.branch:
            for arm in b.branch[3:]:
                self.reading_all(arm)
        self.reading(b)

    def reading(self, b: Block) -> None:
        """Fit loads and products to the processor's instructions."""
        made = {out: (box, args) for box, out, args in b.ops}
        stores, since = self.stored(b, made)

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

    def stored(self, b: Block, made: dict[Var, tuple[str, list[Value]]]) -> tuple[list[tuple[str, Value, Value]], dict[Value, int]]:
        """The stores, in their order: which box, what and where. And how many of them were done in every memory
        that something is read from. Takes memory out of the block."""
        found: list[tuple[str, Value, Value]] = []
        memory = b.result[1] if isinstance(b.result, tuple) else b.result
        chain: list[Value] = []
        while isinstance(memory, Var) and memory in made and made[memory][0].startswith(STORE):
            chain.insert(0, memory)
            v, at, memory = made[memory][1]
            found.insert(0, (made[chain[0]][0], v, at))
        since: dict[Value, int] = {self.memory: 0}
        if chain and memory is not self.memory:
            raise Unsupported('the memory that comes back is not the one that was given')
        if memory is self.memory:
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
                value[out[0]] = signed(c, 64)
            elif box == 'cons':
                value[out[0]] = (src[0], src[1])
            elif box in ('fst', 'snd') and isinstance(src[0], tuple):
                value[out[0]] = src[0][box == 'snd']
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


class Emitter:
    """Writes the program once. With `pick`, it chooses other registers where it has a choice."""

    def __init__(self, program: Program, pick: Optional[Random] = None) -> None:
        self.p, self.rules = program, program.rules
        self.pick = pick
        self.free = pick.sample(FREE, len(FREE)) if pick else FREE
        self.lines: list[str] = []
        self.at: dict[str, tuple[str, list[str]]] = {}        # loop -> its label and input registers
        self.labels = 1
        self.sum: tuple[int, set[Value]] = (0, set())         # the last sum: the line after it, and what it adds

    def run(self) -> str:
        name, main = self.p.name, self.p.main
        if len(main.inputs) > len(ARGUMENTS):
            raise Unsupported('more than six arguments are not supported')
        self.block(main, dict(zip(main.inputs, ARGUMENTS)))
        body = ''.join(l + '\n' for l in self.lines)
        return (f'\t.text\n\t.globl\t{name}\n\t.type\t{name}, @function\n{name}:\n{body}'
                f'\t.size\t{name}, .-{name}\n\t.section\t.note.GNU-stack,"",@progbits\n')

    def put(self, line: str) -> None:
        self.lines.append('\t' + line.replace(' ', '\t', 1))

    def label(self) -> str:
        self.labels += 1
        return f'.L{self.labels}'

    # --- registers. `where` says which one holds each value
    def fresh(self, where: dict[Var, str], live: set[Var]) -> str:
        busy = {r for v, r in where.items() if v in live}
        if r := free([r for r in self.free if r in busy], self.free):
            return r
        raise Unsupported('this needs more registers than a C function may use freely')

    def operand(self, v: Value, where: dict[Var, str], live: set[Var]) -> str:
        """A register, a place in memory, or a constant that fits in an instruction."""
        if isinstance(v, Place):
            return f'{v.offset or ""}(%{where[v.base]})'
        if isinstance(v, int) and -2**31 <= v < 2**31:
            return f'${v}'
        return '%' + self.held(v, where, live)

    def held(self, v: Value, where: dict[Var, str], live: set[Var]) -> str:
        if isinstance(v, Var):
            return where[v]
        if not isinstance(v, int):
            raise Unsupported('a pair is left in the program')
        r = self.fresh(where, live)
        where[key := Var()] = r
        live.add(key)
        self.put(f'movabsq ${v}, %{r}' if not -2**31 <= v < 2**31 else f'movq ${v}, %{r}')
        return r

    # --- code
    def block(self, b: Block, where: dict[Var, str]) -> None:
        after = b.needed()
        for (box, out, args), now, later in zip(b.ops, after, after[1:]):
            if out in later or box.startswith(STORE):
                where[out] = self.op(box, args, where, set(now), later)
        live = after[-1]
        if b.jump:
            self.go(b.jump[0], b.jump[1], where)
        elif b.branch:
            self.test(b, where, live)
        else:
            v = b.result
            if v is not None and (not isinstance(v, Var) or where[v] != 'rax'):
                self.put(f'movq {self.operand(v, where, live)}, %rax')
            self.put('ret')

    def op(self, box: str, args: list[Value], where: dict[Var, str], now: set[Var], later: set[Var]) -> str:
        def own(v: Value) -> str:
            """A register with v's value that may be overwritten."""
            if isinstance(v, Var) and v not in later:
                return where[v]
            if isinstance(v, int) and not -2**31 <= v < 2**31:
                return self.held(v, where, now)
            source = self.operand(v, where, now)
            r = self.fresh(where, now)
            self.put(f'movq {source}, %{r}')
            if isinstance(v, Var) and box != 'x86_choose' and self.pick and self.pick.random() < 0.5:
                old, where[v] = where[v], r          # the copy is what is kept
                return old
            now.add(key := Var())
            where[key] = r
            return r

        if box == 'constant':
            busy = {where[v] for v in later if v in where}
            r = free([r for r in FREE if r in busy], FREE[::-1]) or self.fresh(where, later)
            self.put(f'movabsq ${args[0]}, %{r}')
            return r
        if box == 'low_half':
            return 'rax'                  # the mulq just before left it there
        if box.startswith('choose '):
            left, right, a, b = args
            swap = self.pick is not None and self.pick.random() < 0.5
            if swap:
                a, b = b, a                       # start with the other one, and move on the opposite condition
            for v in (left, right, b):
                now = now | needs([v])
            if a is b:
                later = later | needs([a])
            other = self.held(b, where, now)
            r = own(a)
            flag = self.compare(box.split()[1], left, right, where, now | {k for k, x in where.items() if x in (r, other)})
            self.put(f'cmov{flag if swap else self.rules.opposite(flag)} %{other}, %{r}')
            return r
        if box.startswith('not '):
            flag = self.rules.opposite(self.compare(box[4:], *args, where, now))
            return self.set(flag, where, now)
        if box.startswith(WITH_CARRY):
            box, *how = box.split()
            name = self.rules.get(box).name.removesuffix('.c')
            a, b, *carry = args
            for v in (b, *carry):
                now = now | needs([v])
            if a == b == 0 and box != 'x86_borrows64':
                self.carry(how, carry, where, now)
                r = self.fresh(where, {v for v in now if v in later})
                self.put(f'{name} %{r}, %{r}')
                return r
            if box == 'x86_adc64' and self.turned(a, b, where, later):
                a, b = b, a
            other = self.operand(b, where, now)
            last = a in later or a is b or any(a is v for v in carry)
            r = own(a) if not isinstance(a, Var) or not last or a in later else where[a]
            if other == '%' + r and a is not b:
                raise Unsupported('two numbers in one register')
            self.carry(how, carry, where, now | {k for k, x in where.items() if x == r})
            self.put(f'{name} {other}, %{r}')
            if box == 'x86_borrows64':
                self.put(f'set{self.rules.get(box).flag} %{LOW8[r]}')
                self.put(f'movzbl %{LOW8[r]}, %{LOW32[r]}')
            return r
        if box.startswith(STORE):
            v, to = args
            bits = int(box.split()[0][len(STORE):])
            if bits < 64 and isinstance(v, int):
                v = signed(v, bits)
            source = self.operand(v, where, now)
            if bits < 64 and source[0] == '%':
                source = '%' + {8: LOW8, 16: LOW16, 32: LOW32}[bits][source[1:]]
            self.put(f'{self.rules.get(*box.split()).name.split(".")[0]} {source}, {self.operand(to, where, now)}')
            return ''
        place = next((v for v in args if isinstance(v, Place)), None)
        if place and box.startswith('zero_'):
            c = self.rules.get(place.box, place.box.replace('load', 'zero'))
        elif place and not box.startswith('x86_load'):
            c = self.rules.get(place.box, box)
        else:
            c = self.rules.get(box)
        if len(args) == 2 and isinstance(args[0], int):
            args = args[::-1] if self.rules.times(box, args[0]) else args
        if len(args) == 2 and (better := self.rules.times(box, args[1])):
            c = better
            args = [args[0], c.number]
        name = c.name.split('.')[0]
        if name == 'leaq':
            a = where[args[0]]
            r = self.other(args[0], where, now, later)
            self.put(f'{name} (%{a},%{a},{c.name.split(".")[1]}), %{r}')
            return r
        if name == 'negq':
            r = own(args[0])
            self.put(f'{name} %{r}')
            return r
        if c.name in ('mulq.1', 'imulq.1'):
            return self.product(c, args, where, now, later)
        if name[:-1] in ('popcnt', 'tzcnt', 'lzcnt', 'blsr', 'blsi', 'blsmsk'):
            source, r = self.held(args[0], where, now), self.other(args[0], where, now, later)
            short = name.endswith('l')
            self.put(f'{name} %{LOW32[source] if short else source}, %{LOW32[r] if short else r}')
            self.widen(c, r)
            return r
        if name[:-1] in ('bswap', 'bsf', 'bsr'):
            source = '' if name[:-1] == 'bswap' else self.held(args[0], where, now)
            r = own(args[-1])
            low = LOW32 if name.endswith('l') else {}
            self.put(f'{name} %{low.get(r, r)}' if not source else f'{name} %{low.get(source, source)}, %{low.get(r, r)}')
            self.widen(c, r)
            return r
        if name == 'andnq':
            a, b = [self.held(v, where, now) for v in args]
            r = self.fresh(where, {v for v in now if v in later})
            self.put(f'{name} %{b}, %{a}, %{r}')
            return r
        if c.names[-1] != 'set' and name in ('addq', 'subq', 'imulq', 'andq', 'orq', 'xorq', 'addl', 'subl', 'imull', 'btsq', 'btrq', 'btcq', 'btsl', 'btrl', 'btcl'):
            a, b = args
            if c.turns and self.turned(a, b, where, later):
                a, b = b, a
            small = isinstance(b, int) and -2**31 <= b < 2**31
            minus = box == 'x86_sub64'
            if ((box,) in self.rules.apart and isinstance(a, Var) and (isinstance(b, Var) and a is not b and not minus or small and b != -2**31)
                    and (self.pick.random() < (0.7 if a in later else 0.3) if self.pick else a in later)):
                # no copy of a is needed when the answer goes to a register of its own
                r = self.fresh(where, now | later)
                self.put(f'leaq {-b if minus else b}(%{where[a]}), %{r}' if small else f'leaq (%{where[a]},%{where[b]}), %{r}')
                return r
            if a is not b and isinstance(b, Var) and not (isinstance(a, Var) and a not in later):
                now = now | {b}
            r = own(a)
            other = '%' + r if a is b else self.operand(b, where, now)
            if name.endswith('l') and other[0] == '%':
                other = '%' + LOW32[other[1:]]
            self.put(f'{name} {other}, %{LOW32[r] if name.endswith("l") else r}')
            if name == 'addq':
                self.sum = len(self.lines), {*args}
            self.widen(c, r)
            return r
        if c.name.endswith('.load'):
            r = self.fresh(where, later)
            self.put(f'{name} {self.operand(args[0], where, now)}, %{LOW32[r] if name.endswith("l") else r}')
            return r
        if name[:4] in ('shld', 'shrd'):
            a, b, by = args if name[:4] == 'shld' else (args[1], args[0], args[2])        # a is the destination
            if not isinstance(by, int):
                raise Unsupported('a shift by an unknown number of places cannot be written as assembly yet')
            source, short = self.held(b, where, now), name.endswith('l')
            r = own(a)
            self.put(f'{name} ${by % (32 if short else 64)}, %{LOW32[source] if short else source}, %{LOW32[r] if short else r}')
            self.widen(c, r)
            return r
        if name[:3] in ('shl', 'shr', 'sar', 'rol', 'ror'):
            if not isinstance(args[1], int):
                raise Unsupported('a shift by an unknown number of places cannot be written as assembly yet')
            a, by = args
            if (isinstance(a, Var) and (as_lea := self.rules.apart.get(tuple(sorted((box, atom(by))))))
                    and (self.pick.random() < (0.7 if a in later else 0.3) if self.pick else a in later)):
                r = self.fresh(where, now | later)
                self.put(f'leaq (%{where[a]},%{where[a]}), %{r}' if as_lea == 'leaq.twice' else f'leaq 0(,%{where[a]},{as_lea.split("_")[1]}), %{r}')
                return r
            r = own(a)
            short = name.endswith('l')
            self.put(f'{name} ${args[1] % (32 if short else 64)}, %{LOW32[r] if short else r}')
            self.widen(c, r)
            return r
        if name.startswith('mov'):
            source = self.held(args[0], where, now)
            stay = args[0] not in later and not (self.pick and self.pick.random() < 0.3)
            r = source if stay else self.fresh(where, now)
            size = name[-2] if len(name) > len('movl') else name[-1]         # movzbl reads a byte
            part = {'b': LOW8, 'w': LOW16, 'l': LOW32}[size][source]
            self.put(f'{name} %{part}, %{LOW32[r] if name.endswith("l") else r}')
            return r
        if name == 'cqto':
            return self.divide(c, args, where, now, later)
        if c.names[-1] == 'set':
            return self.set(self.compare(box, args[0], args[1], where, now), where, now)
        if c.names != ['testq', 'cmovq']:
            raise Unsupported(f'writing {" and ".join(c.names)} for the box {box} is not supported')
        test, a, b = args
        t, other = self.held(test, where, now), self.held(b, where, now)
        if isinstance(a, Var) and (a is b or a is test):
            later = later | {a}
        r = own(a)
        self.put(f'{name} %{t}, %{t}')
        self.put(f'cmov{c.flag} %{other}, %{r}')
        return r

    def set(self, flag: str, where: dict[Var, str], now: set[Var]) -> str:
        r = self.fresh(where, now)
        self.put(f'set{flag} %{LOW8[r]}')
        self.put(f'movzbl %{LOW8[r]}, %{LOW32[r]}')
        return r

    def other(self, v: Var, where: dict[Var, str], now: set[Var], later: set[Var]) -> str:
        """A register for a result that leaves v as it is: v's own, if v is not needed again."""
        if v not in later and not (self.pick and self.pick.random() < 0.5):
            return where[v]
        return self.fresh(where, now | later)

    def widen(self, c: Choice, r: str) -> None:
        for name in c.names[1:]:
            self.put(f'{name} %{LOW32[r]}, %{r}')

    def clear(self, where: dict[Var, str], now: set[Var], keep: set[Var]) -> dict[str, str]:
        """Move what is still needed out of rax and rdx. Gives the new places."""
        moved = [v for r in ('rax', 'rdx') for v in where if v in now and v in keep and where[v] == r]
        registers = FREE[3:] + ['rcx']
        busy = {where[v] for v in now}
        new = several(len(moved), [r for r in registers if r in busy], registers)
        if len(new) < len(moved):
            raise Unsupported('this needs more registers than a C function may use freely')
        found = {}
        for v, r in zip(moved, new):
            self.put(f'movq %{where[v]}, %{r}')
            found[where[v]], where[v] = r, r
        return found

    def product(self, c: Choice, args: list[Value], where: dict[Var, str], now: set[Var], later: set[Var]) -> str:
        """mulq multiplies rax by a register, and overwrites rax and rdx."""
        a, b = args
        if isinstance(a, int) or not isinstance(b, int) and where[b] == 'rax':
            a, b = b, a
        if isinstance(a, int):
            raise Unsupported('a product of two constants is left')
        by = self.held(b, where, now)
        moved = self.clear(where, now, later)
        by = moved.get(by, by)
        if where[a] != 'rax':
            if by == 'rax':
                by = where[a]                # either of the two can be the one in rax
            else:
                self.put(f'movq %{where[a]}, %rax')
        self.put(f'{c.name.split(".")[0]} %{by}')
        return ('rax', 'rdx')[c.answer]

    def divide(self, c: Choice, args: list[Value], where: dict[Var, str], now: set[Var], later: set[Var]) -> str:
        """idivq wants its input in rax, and overwrites rax and rdx."""
        for i, v in enumerate(args):
            if isinstance(v, int):               # constants need a register too
                r = self.held(v, where, now)
                args = [*args[:i], next(k for k in now if where[k] == r), *args[i + 1:]]
        a, b = args
        self.clear(where, now, later | {b})
        if where[a] != 'rax':
            self.put(f'movq %{where[a]}, %rax')
        self.put(c.name)
        self.put(f'{c.names[1]} %{where[b]}')
        return ('rax', 'rdx')[c.answer]

    def turned(self, a: Value, b: Value, where: dict[Var, str], later: set[Var]) -> bool:
        """Whether b is the better one to write over."""
        if not isinstance(b, Var):
            return False
        if isinstance(a, int):
            return swapped(0, 1)
        second = self.score(b, where, later)
        return swapped(1 + self.score(a, where, later), 1 + second)

    def score(self, v: Value, where: dict[Var, str], later: set[Var]) -> int:
        """Which operand's register to reuse: one that is free after this, best of all rax."""
        other = self.pick.choice((0, 0, 4)) if self.pick else 0
        return (v not in later) * 2 + (where[v] == 'rax') + other

    def carry(self, how: list[str], args: list[Value], where: dict[Var, str], live: set[Var]) -> None:
        """Put this in the carry flag."""
        if how:
            self.compare(how[0], args[0], args[1], where, live)
        else:
            self.put(f'{self.rules.get("x86_bt64").name} $0, %{self.held(args[0], where, live)}')

    def compare(self, box: str, a: Value, b: Value, where: dict[Var, str], live: set[Var]) -> str:
        """Compare two values, and say which condition to test."""
        c = self.rules.get(box)
        if c.turns and isinstance(a, int):
            a, b = b, a
        if box == 'x86_carry64':
            at, added = self.sum
            if added == {a, b} and all(l.split()[0] in KEEPS_FLAGS for l in self.lines[at:]):
                return c.flag                   # the sum itself has just been worked out
            r = self.fresh(where, live)
            self.put(f'movq {self.operand(a, where, live)}, %{r}')
            live = live | {key := Var()}
            where[key] = r
            self.put(f'{c.name.split(".")[0]} {self.operand(b, where, live)}, %{r}')
            return c.flag
        left = self.held(a, where, live)
        if isinstance(b, int) and b == 0 and (zero := self.rules.of.get(tuple(sorted((box, 'n.0'))))):
            if not self.told(left):
                self.put(f'{zero.name} %{left}, %{left}')
            return zero.flag
        right = self.operand(b, where, live)
        if c.name.endswith('l'):
            left, right = LOW32[left], '%' + LOW32[right[1:]] if right[0] == '%' else right
        self.put(f'{c.name} {right}, %{left}')
        return c.flag

    def told(self, r: str) -> bool:
        """Whether the flags already say if this register is 0 or negative, since the instruction that wrote it."""
        for line in reversed(self.lines):
            name, *rest = line.split()
            to = rest[-1] if rest else ''
            if name in SETS_FLAGS:
                return to == '%' + r and not rest[0].startswith('$0')
            if name not in KEEPS_FLAGS or to in ('%' + r, '%' + LOW32[r]):
                return False
        return False

    def test(self, b: Block, where: dict[Var, str], live: set[Var]) -> None:
        assert b.branch
        box, left, right, yes, no = b.branch
        if not self.pick or self.pick.random() < 0.8:
            self.ready(b, where, live)
        last = self.lines[-1].split() if self.lines else []
        if (box == 'x86_equal' and isinstance(right, int) and right == 0 and isinstance(left, Var)
                and left not in yes.before() | no.before() and b.ops and b.ops[-1][1] is left
                and (both := self.rules.of.get(('n.0', 'x86_and', box)))
                and last[:1] == [self.rules.get('x86_and').name] and last[-1] == '%' + where[left]):
            # only whether it is 0 matters: `testq` compares without a copy
            self.lines.pop()
            source = last[-1]
            if self.lines and self.lines[-1].split()[0] == 'movq' and self.lines[-1].split()[-1] == source:
                source = self.lines.pop().split()[1].rstrip(',')
            # the other operand may be the same register: `andq %rcx, %rcx`
            mask = source if last[1].rstrip(',') == last[-1] else last[1].rstrip(',')
            self.put(f'{both.name} {mask}, {source}')
            flag = both.flag
        else:
            flag = self.compare(box, left, right, where, set(live))
        for arm, other, jump in ((yes, no, flag), (no, yes, self.rules.opposite(flag))):
            if arm.jump and not arm.ops and arm.jump[0] in self.at:
                label, regs = self.at[arm.jump[0]]
                if regs == [None if isinstance(v, int) else where[v] for v in arm.jump[1]]:
                    self.put(f'j{jump} {label}')          # nothing to move: go round the loop directly
                    self.block(other, dict(where))
                    return
        there = self.label()
        self.put(f'j{flag} {there}')
        self.block(no, dict(where))
        self.lines.append(there + ':')
        self.block(yes, dict(where))

    def ready(self, b: Block, where: dict[Var, str], live: set[Var]) -> None:
        """Before the test at the end of a loop, move what the next round needs to its place, if the test and the way out
        find what they need there too. Then one jump goes round."""
        assert b.branch
        _, left, right, yes, no = b.branch
        for arm, other in ((yes, no), (no, yes)):
            if not arm.jump or arm.ops or arm.jump[0] not in self.at:
                continue
            regs, args = self.at[arm.jump[0]][1], arm.jump[1]
            there = {v: r for r, v in zip(regs, args) if isinstance(v, Var)}
            others = (needs([left, right]) | other.before()) - there.keys()
            if any(where[v] in regs for v in others):
                continue
            self.move([(r, v if isinstance(v, int) else where[v]) for r, v in zip(regs, args)])
            where.update(there)
            return

    def go(self, loop: str, args: list[Value], where: dict[Var, str]) -> None:
        first = loop not in self.at
        if first:
            live = {v for v in args if isinstance(v, Var)}
            taken = {where[v] for v in live}
            stay = [not self.pick or self.pick.random() < 0.7 for _ in args]
            regs = homes([where[v] if s and isinstance(v, Var) else 0 for v, s in zip(args, stay)], [r for r in self.free if r not in taken])
            if args and not regs:
                raise Unsupported('this needs more registers than a C function may use freely')
            self.at[loop] = (self.label(), regs)
        label, regs = self.at[loop]
        self.move([(r, v if isinstance(v, int) else where[v]) for r, v in zip(regs, args)])
        if not first:
            self.put(f'jmp {label}')
            return
        self.lines.append(label + ':')
        b = self.p.blocks[loop]
        self.block(b, dict(zip(b.inputs, regs)))

    def move(self, moves: list[tuple[str, Any]]) -> None:
        """Set several registers at once."""
        for line in in_order(moves):
            self.put(line)


TRIES = 1000
ORDERS = 40


def assembly(parts: list[Part], rules: Picks, reads: bool = False, pointers: Sequence[int] = (), apart: Sequence[Apart] = ()) -> str:
    """The program, with the registers that need the fewest instructions among many tries.
    Which register holds a value changes nothing in the diagram: it is where a wire is drawn."""
    programs = [Program(parts, rules, reads, pointers=pointers, apart=apart)]
    if reads:
        # sharing constants and the order of the steps decide how many registers are in use
        programs += [Program(parts, rules, reads, share, order=Random(k) if k else None, tall=k % 2 == 0, pointers=pointers, apart=apart)
                     for share in (True, False) for k in range(ORDERS)]
        programs.insert(1, Program(parts, rules, reads, share=False, pointers=pointers, apart=apart))
    best = ''
    for k, program in enumerate(programs):
        for seed in range(-1, TRIES if k < 2 else TRIES // 20):
            try:
                other = Emitter(program, Random(seed) if seed >= 0 else None).run()
            except Unsupported:              # it ran out of registers, or this cannot be written at all
                if seed < 0 and not reads:
                    raise
                continue
            if not best or cost(other) < cost(best):
                best = other
    if best:
        return best
    raise Unsupported('this needs more registers than a C function may use freely')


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


def same_program(first: list[Part], second: list[Part], rules: Picks, reads: bool = False,
                 pointers: Sequence[int] = ()) -> bool:
    """Whether they compute the same values, take the same tests and go round the
    same loops, up to the order of operands and of a loop's inputs."""
    p, q = [Program(parts, rules, reads, fit=False, pointers=pointers) for parts in (first, second)]
    pairs: dict[tuple[str, str], tuple[int, ...]] = {}

    terms: dict[str, list[str]] = {}         # what an xor puts together, however it is grouped

    differ: dict[str, list[str]] = {}        # two values that are equal when this is 0

    def digest(box: str, args: list[str]) -> str:
        if box in ('x86_and', 'x86_or') and args[0] == args[1]:
            return args[0]                   # and_same, or_same: here every value is a register, which has 64 bits
        if box == 'x86_xor':
            # equal terms cancel, and constants become one
            args = [str(x) for _, x in left_over([(0, int(t)) if t.lstrip('-').isdigit() else (1, t) for a in args for t in terms.get(a, [a])])]
        if box in LOW_BITS and args[0].lstrip('-').isdigit():
            args = [str(int(args[0]) % 2 ** LOW_BITS[box]), *args[1:]]
        if box == 'x86_adc64':
            args = sorted([args[0], args[2]]) + [args[1]]
        if box == 'x86_equal' and '0' in args and (two := differ.get(args[args[0] == '0'])):
            args = two                       # a difference is 0 when the two are equal, and `subq` sets the flags like `cmpq`
        apart = args
        if box in WIDE:
            return digest('x86_low32', [digest(WIDE[box], args)])
        if box == 'x86_sub64' and args[0] == '0':
            box, args = 'x86_mul64', [args[1], '-1']
        if box == 'x86_sub64' and args[1].lstrip('-').isdigit():
            box, args = 'x86_add64', [args[0], str(signed(-int(args[1]), 64))]          # as `leaq -5(%rax)` does
            apart = [args[0], str(signed(-int(args[1]), 64))]
        elif box == 'x86_add64' and args[1].lstrip('-').isdigit():
            apart = [args[0], str(signed(-int(args[1]), 64))]
        turns = box in rules.single and rules.single[box].turns or box == 'x86_carry64'
        out = hashlib.sha256(' '.join([box, *(sorted(args) if turns else args)]).encode()).hexdigest()
        if box == 'x86_sub64' or box == 'x86_add64' and apart is not args:
            differ[out] = apart
        if box == 'x86_xor':
            terms[out] = args
            if len(args) == 1:
                return args[0]
        return out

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
            for order in permutations(range(len(right))):
                if left != [right[i] for i in order]:
                    continue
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
