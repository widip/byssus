"""Compile chyp programs to x86-64 assembly, for Linux or for a machine without an operating system.

`main` and everything it uses is followed from the diagrams. Quoted programs, and
pairs whose form is known while compiling, are taken apart here, and only whole
numbers are left for registers. A value whose form is only known when the program
runs is two numbers, as heap.chyp says, and its pairs are in memory. What the program
does with them is cut into pieces: a piece ends where the program tests something,
starts a loop, or returns.

A piece is a chyp diagram of numbers. The rules of x86/pick_checked.chyp rewrite it, with
the chyp kernel's matcher, until every box is an instruction. This file then
chooses registers and writes the text; which instruction does what is in x86/pick_checked.chyp
and native.chyp, and how a program starts, reads and prints is in process.chyp. What that needs
from the system is in system.chyp, and what another system than Linux does for it in x86/system/<system>.chyp.
"""
from __future__ import annotations

import os
import re
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any, Iterable, Optional

from ..diagram import Diagram, Unsupported
from ..ends import erasable, not_to_be_left_out
from ..kernel.graph import Graph
from ..loader import LIBRARY, Loaded, ProgramError, Translator, components, constant, home, prim_name, topological
from ..rewriter import names
from ..runtime import Runtime, at_length
from ..partly import fill, pack, pack_shape, shape, unpack
from ..numbers import power_of_two
from ..shapes import ANY_SHAPE, ATOMS, CELL_SHAPE, PROGRAMS, ROW_SHAPE, join, kinds, programs, size, small
from ..values import Name
from .known import NO_SIZE, as_number, as_pairs, extent, is_pair, known_as, lighter, rows_read
from .convention import ARGUMENTS
from .moves import WORD
from .pieces import CALLS, CLIB, DEVICES, PLACES, Held, Hints, Piece, outside
from ..needed import alive
from .users import reached

if TYPE_CHECKING:
    from .select import Picker

TOO_BIG = 3                                      # the trouble, as in native.chyp
TOO_DEEP = 4                                     # as in process.chyp
TROUBLES = set(range(1, 10))                     # all that process.chyp has a message for
NOT_EQUAL = 7                                    # as in native.chyp
UNKNOWN = 6                                      # as in process.chyp
CELL = 32                                        # bytes of a pair, as in heap.chyp
NUMBER, PAIR, SYMBOL, NAME = 0, 1, 2, 3          # kinds of values, as in heap.chyp
MOST = 10_000                                    # pieces
FEW = 4                                          # numbers of an array that are kept in registers
OFTEN = 50_000                                   # how many times a piece is drawn, with those that are drawn again
LARGEST = 200                                    # parts of a value that are followed while compiling
MANY = (12, 8, 5)                                # numbers handed to a piece, before pairs go to memory: the first that works
ARGS = [*ARGUMENTS, 'r10', 'r11']                 # as in C, and two more for our own functions
RESULTS = ['rax', 'rcx', 'rsi', 'rdi', 'r8', 'r9']
LINUX = 'linux'                                  # the system, if nothing else is asked for
ARRAYS = ('array.sized', 'array.size', 'array.at', 'array.in', 'array.stored', 'array.scan', 'array.outer', 'array.matmul', 'array.fold', 'array.fold.rows', 'heap.array.row')      # opened only for what is not such an array
# How the interpreter does calls and operations in a program that is running: what `heap.run` in interpreter.chyp gives to `heap.run.with`
HOW = ('pair', ('quote', 'heap.run.enter'), ('pair', ('quote', 'heap.run.do'), ('quote', 'heap.run.nothing')))
# numbers may be grouped in any way with these, and the start changes nothing: rows_flat in the library, theorems/arrays/loops
GROUPED = {('quote', 'array.plus'): ('k', 0), ('quote', 'array.product'): ('k', 1)}
KEPT = ('worked.out', 'write', 'write.some', 'write.text', 'write.symbol', 'read', 'exit', 'fits', 'truth', 'heap.words', 'heap.enter', 'jit.room', 'jit.taken', 'jit.byte',
        'jit.put.word', 'jit.letters', 'jit.file', 'jit.process', 'jit.fetch', 'jit.close', 'jit.name', 'jit.address', 'jit.interpreter', 'answers.save', 'answers.load',
        *PLACES)      # boxes that are not opened
COUNTING = ('keep', 'drop', 'keep.pair', 'drop.pair', 'open', 'open.first', 'open.second')      # in heap.chyp: who uses a pair
NUMBERS = ('add', 'sub', 'mul', 'div', 'mod')
WORDS = ('band', 'bor', 'bxor')
SHIFTS = ('shl', 'shr')
FLAGGED = ('add.flags', 'sub.flags', 'adc.flags', 'sbb.flags', 'same.flags')      # of machine/flags.chyp
PURE = ('div', 'mod', *WORDS, 'wrap', 'fits')        # one box is enough for the same inputs. A comparison is cheaper to make again than to keep
Value = tuple            # ('w', wire), ('k', number), ('pair', a, b), ('quote', name), ('sym', text), ('mem', wire), ...
#                          ('cell', address) is a pair in memory, and ('any', kind, word) may be anything.
#                          ('array', size, program) is an array, see array_native.chyp. Where its numbers are in
#                          memory, the program is ('row', address). An array of FEW numbers or less, whose size
#                          is known while compiling, has the size ('size', n), and is not put in memory: where
#                          another array would be, its program is ('table', number, ...)


class TooMany(Unsupported):
    """There are not enough registers. With more of the pairs in memory there may be."""


class Unknown(Exception):
    """What a function gives is not known yet, because it is still being compiled."""

    def __init__(self, function: 'Function') -> None:
        self.function = function
        self.in_turns = False                    # whether another function was given up for this


class Ended(Exception):
    """The piece that is being drawn ends here."""


# ------------------------------------------------------------ values that are partly known



GROWS = 'this program grows without end while compiling: a program or a pair that it builds gets larger on every round'


@dataclass
class Function:
    name: str
    label: str
    inputs: list[str]
    pieces: dict[Any, Piece] = field(default_factory=dict)
    first: Any = None
    result: Any = None                           # its shape
    boxes: set[str] = field(default_factory=set)         # its instructions, without those that nobody needs: known when all functions are compiled
    stops: bool = False                          # whether it may give up, with the reason in TROUBLE
    left: Optional[set[Any]] = None              # the pieces that the program can get to, if some are behind a number that never fits
    short: set[Any] = field(default_factory=set)             # those of them that such a number ends
    asked: bool = False                          # whether code that is not known calls it, and looks at TROUBLE then
    recurs: bool = False                         # whether it is called again before it is finished
    wider: bool = False                          # its result, or a loop, turned out to have less of a known form
    uses: dict[Any, Any] = field(default_factory=dict)       # the functions that it calls -> what they were taken to give
    calls: dict[Any, str] = field(default_factory=dict)      # and the names that it calls them by
    forms: dict[Any, Any] = field(default_factory=dict)      # program -> the form that its loop works on


LAST: list[tuple[dict[str, Any], tuple[dict[str, set[int]], set[str]]]] = []      # definitions, and what `endings` said about them


def drawing(g: Graph) -> tuple[Any, ...]:
    """All that a diagram says, with the numbers of its boxes: two that give the same are the same."""
    return (tuple(g.inputs()), tuple(g.outputs()),
            tuple((e, str(g.edge_data(e).value), tuple(g.source(e)), tuple(g.target(e))) for e in g.edges()))


@dataclass
class Alone:
    """A definition that is compiled as a function for programs in C and other languages, without a `main`."""
    name: str
    symbol: str                                  # its name there
    wrapped: bool = False                        # whether something has to be done before it and after it, see `head_alone` in program.py


class Compiler:
    def __init__(self, progs: list[Loaded], picker: Picker, renamed: dict[str, str], origin: dict[str, str],
                 stack: set[str], many: int = MANY[0], system: str = LINUX, alone: Optional[Alone] = None) -> None:
        """Several files together. `renamed` says which definitions others took the place of,
        and `origin` what the new ones were made from. Those in `stack` could not be made loops. `asked` gets the
        others that call themselves before their last step: they use the stack too, and build.py looks later if they can be loops.
        The defs of the system, such as qemu.write, take the place of those that they are named after."""
        self.system = system
        self.alone = alone
        self.root = alone.name if alone else 'main'
        self.replaced: set[str] = set()
        self.effects = False                     # whether there are system calls that take the memory, see `exit`
        self.libraries: dict[str, str] = {}      # function of a C library -> the library
        self.unnoticed = False                   # whether it writes with a library that does not look if that worked
        self.stack = set(stack)
        self.asked: list[str] = []
        self.many = many
        self.defs: dict[str, Graph] = {}
        self.where: dict[str, tuple[str, int]] = {}
        for p in progs:
            self.defs.update(p.defs)
            self.where.update(p.state.where)
        for n in [n for n in self.defs if system != LINUX and n.startswith(system + '.')]:
            if (old := n[len(system) + 1:]) in self.defs:
                self.defs[old], self.where[old] = self.defs[n], self.where[n]
                self.replaced.add(old)
        self.renamed = renamed
        self.rt = Runtime(progs[0])
        uses = {n: {self.renamed.get(t, t) for l in names(g) for t in self.targets(n, l)} for n, g in self.defs.items()}
        _, self.cyclic = components(uses)
        self.origin = origin
        self.functions: dict[Any, Function] = {}
        self.labels: set[str] = set()
        self.open: list[Any] = []                # functions that are being compiled
        self.likely: dict[Any, Any] = {}         # functions that call each other in turns -> what the pieces of them that end the recursion give
        self.guessed: list[Any] = []             # those that were compiled with that
        self.before: dict[Any, str] = {}         # functions that were forgotten -> their names
        self.guess = False                       # whether a function that is not compiled yet may be taken to give that
        self.picker = picker
        self.easy: dict[str, bool] = {}
        self.reasons: dict[str, set[int]] = {}   # label of a function -> why it may stop, once all of them are compiled
        self.hopeless: set[str] = set()          # labels of functions that always stop: they never come back with an answer
        self.behind: dict[Any, Function] = {}    # functions that nothing calls any more, because of those
        self.wipes: dict[str, set[str]] = {}     # functions that give nothing -> the registers that they change
        self.starts = ''                         # the label of the function that Linux gets to
        self.hints: dict[str, Hints] = {}        # label of a function -> what its writer says about it
        self.texts: dict[str, str] = {}
        self.count = 0
        self.text_out = ""
        self.symbols: dict[str, str] = {}
        self.cells: dict[Any, str] = {}          # pairs that are written in the file -> their labels
        self.data: dict[Any, str] = {}           # the same for the pairs that `worked.out` gives, each as kind and word of its two parts
        self.known: dict[str, tuple[int, int | str]] = {}
        self.bodies = self.root in self.defs and self.reads_programs()
        self.stays, self.endless = self.endings()
        self.running: set[str] = set()           # calls of functions that are not known to end
        self.troubles: Optional[set[int]] = None  # why the program may stop, once all of it is compiled
        self.quoted: dict[str, tuple[str, str]] = {}      # programs in memory -> labels of the pair, and of the name in it

    def targets(self, name: str, label: str) -> list[str]:
        """The definitions that a box in `name` leads to. Those that are instructions are not opened."""
        if self.kept(label) or label.startswith('x86'):
            return []
        if label in self.defs:
            return ['native_' + label] if self.stand_in(name, label) else [label]
        c = constant(label)
        if isinstance(c, Name):
            return [c.name] if c.name in self.defs else []
        return ['native_' + label] if (label in NUMBERS or self.stand_in(name, label)) and not self.special(name) else []

    def stand_in(self, name: str, box: str) -> bool:
        """Whether native.chyp has another way to do this box of machine/, with numbers of 64 bits on the way."""
        return box in (*SHIFTS, 'wrap', *FLAGGED) and 'native_' + box in self.defs and not self.special(name)

    def endings(self) -> tuple[dict[str, set[int]], set[str]]:
        """The boxes in each definition that have to run although their result is erased, and the definitions that are not
        known to end. The boxes of the heap end, except for the interpreter.
        A program is compiled in several attempts, most of them with the same definitions, so the last answer is kept."""
        key = {n: drawing(g) for n, g in self.defs.items()}
        if not LAST or LAST[0][0] != key:
            LAST[:] = [(key, self.look_for_endings())]
        stays, endless = LAST[0][1]
        return {n: set(es) for n, es in stays.items()}, set(endless)

    def look_for_endings(self) -> tuple[dict[str, set[int]], set[str]]:
        tr = Translator.of(self.defs, strangers=True)
        codes = {}
        for n, g in self.defs.items():
            try:
                codes[n] = tr.translate(n, g)
            except (ProgramError, KeyError):
                pass
        bad, needs = erasable(codes, {})
        stays, more, _ = not_to_be_left_out(tr, codes)
        return stays, {n for n in self.defs if n.startswith('heap.run') or
                       (n in bad or n in more or needs.get(n) or n not in codes) and not n.startswith(('heap.', 'native_'))}

    def may_not_end(self, p: Value) -> bool:
        return p[1] in self.endless if p[0] == 'quote' else p[0] == 'any' or any(self.may_not_end(q) for q in p[1:] if q[0] in ('any', *PROGRAMS))

    def kept(self, box: str) -> bool:
        return (box in KEPT or outside(box)) and box not in self.replaced

    def special(self, name: str) -> bool:
        """Definitions that say themselves where a number has to fit in 64 bits."""
        return name in self.replaced or name.startswith(('native_', 'heap.', self.system + '.')) and not name.startswith('heap.run')

    def reached(self) -> set[str]:
        """The definitions that `main` leads to, or the one that is compiled alone."""
        seen, todo = {self.root}, [self.root]
        while todo:
            n = todo.pop()
            new = {t for l in names(self.defs[n]) for t in self.targets(n, l)} - seen
            seen |= new
            todo += new
        return seen

    def reads_programs(self) -> bool:
        """Whether anything that is reached, other than the interpreter, asks for the program of a definition."""
        return any('body' in names(self.defs[n]) and not n.startswith('heap.') for n in self.reached())

    def found_troubles(self) -> set[int]:
        """The reasons that the program may have to stop. If one is only known when it runs, that is all of them."""
        return self.troubles_of(self.functions.values())

    def troubles_of(self, functions: Iterable[Function]) -> set[int]:
        found: set[int] = set()
        for f in functions:
            if f.recurs:
                found.add(TOO_DEEP)
            for k, p in f.pieces.items():
                if p.end == 'stop' and (f.left is None or k in f.left):
                    found |= {p.trouble} if p.trouble is not None else TROUBLES
            for box in f.boxes:
                found |= {TOO_BIG} if box.endswith('.jo') else {NOT_EQUAL} if box.endswith('.jne') else set()
        return found

    def is_trouble(self, k: int) -> Optional[bool]:
        """The answer of `trouble.is` k, if it is known. process.chyp asks for the lowest first, so the trouble is k or more."""
        if self.troubles is None:
            return None
        return False if k not in self.troubles else True if k >= max(self.troubles) else None

    def value(self, v: Any) -> tuple[int, int | str]:
        """Kind and word of a value that is written in the file."""
        if isinstance(v, int):
            if not -2**63 <= v < 2**63:
                raise Unsupported(f'{v} does not fit in 64 bits')
            return NUMBER, v
        if isinstance(v, Name):
            return NAME, self.address('named.' + self.renamed.get(v.name, v.name))
        if isinstance(v, str):
            return SYMBOL, self.symbol(v)
        if v not in self.cells:
            self.cells[v] = f'.Lpair{len(self.cells) + 1}'
        return PAIR, self.cells[v]

    def worked_out(self, name: str) -> tuple[int, int | str]:
        """Kind and word of what a definition gives for 0. It is run now, and equal pairs in it are written once."""
        if name not in self.known:
            seen: dict[int, tuple[int, int | str]] = {}
            whole = at_length(self.rt.prog, name, 0)
            todo = [whole]
            while todo:                          # not by calls: a long list is deep
                v = todo[-1]
                if not isinstance(v, tuple) or id(v) in seen:
                    todo.pop()
                elif inner := [x for x in v if isinstance(x, tuple) and id(x) not in seen]:
                    todo += inner
                else:
                    row = tuple(seen[id(x)] if isinstance(x, tuple) else self.value(x) for x in v)
                    seen[id(v)] = PAIR, self.data.setdefault(row, f'.Ldata{len(self.data) + 1}')
                    todo.pop()
            self.known[name] = seen[id(whole)] if isinstance(whole, tuple) else self.value(whole)
        return self.known[name]

    # --- functions
    def function(self, program: Value, given: Value) -> tuple[Function, list[Value]]:
        leaves: list[Value] = []
        key = (shape(program, leaves), shape(given, leaves))
        if self.open:
            self.functions[self.open[-1]].uses.setdefault(key, None)
        if key in self.functions:
            f = self.functions[key]
            if key in self.open:
                if program[0] == 'quote' and program[1] not in self.stack | self.origin.keys() and not self.library(program[1]):
                    self.stack.add(program[1])
                    self.asked.append(program[1])
                f.recurs = f.stops = True        # it may get too deep
            return f, leaves
        name = self.title(program)
        entry = program[0] == 'entry'
        label = self.before.get(key, '')             # one that was forgotten has the name again that others may call it by
        if not label or label in self.labels:
            label = self.label('run.' + self.spoken(program[1]) if entry else self.spoken(name))
        self.labels.add(label)
        f = self.functions[key] = Function(name, label, kinds(key[0]) + kinds(key[1]))
        if entry:
            f.result, f.recurs, f.stops, f.asked = ANY_SHAPE, True, True, True      # nobody knows what will call it
        self.open.append(key)
        f.first = key
        todo: list[Any] = [key]
        later: list[Any] = []
        in_turns = False
        waits: Optional[Unknown] = None          # for a function that called this one
        tried = -1
        while todo or later:
            if not todo:
                if f.result is None and in_turns and tried < len(self.likely) and not self.guess:
                    # find out what it gives, with what is known about the others, and then start again
                    tried = len(self.likely)
                    self.guess, uses, calls = True, dict(f.uses), dict(f.calls)
                    try:
                        result = self.first_result(f, later)
                    finally:
                        self.guess, f.uses, f.calls = False, uses, calls
                        for k in self.guessed:           # what was compiled on the way calls functions that are not there
                            if k in self.functions and k not in self.open:
                                self.forget(k)
                        self.guessed.clear()
                    if result is not None:
                        self.forget(key)
                        self.functions[key] = f
                        self.labels.add(f.label)
                        f.result, f.pieces, f.uses, f.calls, todo, later = result, {}, {}, {}, [key], []
                        continue
                    todo, later = later, []      # perhaps more is known about the others now
                    if tried < len(self.likely):
                        continue
                    todo, later = [], todo
                if f.result is None and in_turns:
                    f.result = ANY_SHAPE         # the others that it calls in turns are not known before it is
                elif f.result is None:
                    raise Unsupported(f'{f.name} never gives an answer: it always calls itself first')
                todo, later = later, []
            k = todo.pop()
            if k in f.pieces:
                continue
            self.count += 1
            if self.count > OFTEN or sum(len(g.pieces) for g in self.functions.values()) > MOST:
                raise Unsupported(GROWS)
            try:
                piece = Drawing(self, f, k).piece
            except Unknown as e:
                if e.function is f:
                    in_turns |= e.in_turns
                    later.append(k)              # the pieces that end the recursion tell what it gives
                    continue
                waits = e                        # the other pieces may tell what this one gives
                continue
            if f.wider:                          # start again: what was compiled expects another form
                f.wider = False
                self.forget(key)
                self.functions[key] = f
                self.labels.add(f.label)
                f.pieces, f.uses, f.calls, todo, later = {}, {}, {}, [key], []
                continue
            f.pieces[k] = piece
            todo += [t for t, _ in reversed(piece.to)]
            if not todo and waits:
                later = []
        self.open.pop()
        if waits:
            if f.result is not None:
                self.likely[key] = f.result
            self.forget(key)
            waits.in_turns = True
            raise waits
        return f, leaves

    def first_result(self, f: Function, start: list[Any]) -> Any:
        """What this function gives, from the first of its pieces that tells."""
        todo, seen = list(start), set(f.pieces)
        while todo:
            k = todo.pop()
            if k in seen:
                continue
            seen.add(k)
            try:
                piece = Drawing(self, f, k).piece
            except Unknown:
                continue
            f.wider = False
            if f.result is not None:
                return f.result
            todo += [t for t, _ in reversed(piece.to)]
        return None

    def forget(self, key: Any) -> None:
        """Drop a function, and those that were compiled with what was known about its result."""
        names = list(self.functions)
        number = {k: i for i, k in enumerate(names)}
        users: list[tuple[int, list[int]]] = [(i, []) for i in range(len(names))]
        for k, f in self.functions.items():
            for used in f.uses:
                if k not in self.open and used in number:
                    users[number[used]][1].append(number[k])
        for i in reached([number[key]], users):
            self.before[names[i]] = label = self.functions.pop(names[i]).label
            self.labels.discard(label)

    def library(self, name: str) -> bool:
        return os.path.basename(home(self.where.get(name, ('', 0))[0])) == LIBRARY

    def entry(self, name: str) -> Function:
        """The function behind a quoted program that is in memory: it takes and gives any value."""
        return self.function(('entry', name), ('any', ('w', 0), ('w', 0)))[0]

    def spot(self, name: str) -> str:
        """Where a definition is, to put in front of a message."""
        return '{}:{}: '.format(*self.where[name]) if name in self.where else ''

    def title(self, program: Value) -> str:
        if program[0] == 'quote':
            return str(program[1])
        if program[0] == 'entry':
            return f'quote.{program[1]}'
        if program[0] == 'row':
            return 'heap.array.word'
        if program[0] == 'ite':
            return f'{self.title(program[2])}.or.{self.title(program[3])}'
        return self.title(program[1])

    def label(self, name: str) -> str:
        base = label = re.sub(r'[^\w.]', '_', name)
        k = 2
        while label in self.labels:
            label, k = f'{base}.{k}', k + 1
        self.labels.add(label)
        return label

    def spoken(self, name: str) -> str:
        """The name that the programmer gave it."""
        return self.origin.get(name, name)

    def text(self, s: str) -> str:
        return self.texts.setdefault(s, f'.Ltext{len(self.texts) + 1}')

    def symbol(self, s: str) -> str:
        return self.symbols.setdefault(s, f'.Lsymbol{len(self.symbols) + 1}')

    def address(self, box: str) -> str:
        """The label that a box of ADDRESSES stands for."""
        kind, name = box.split('.', 1)
        if kind in ('text', 'symbol', 'pair'):
            return '.L' + name
        if kind == 'code':
            return name
        if name not in self.quoted:
            self.quoted[name] = self.label('quote.' + self.spoken(name)), self.label('name.' + self.spoken(name))
        return self.quoted[name][kind == 'named']

    def simple(self, name: str) -> bool:
        """Whether a definition is only a row of instructions, and not worth a call: no loops,
        and nowhere a choice between two programs. `must.equal` is a comparison and a jump."""
        if name not in self.easy:
            have = names(self.defs[name])
            self.easy[name] = name not in self.cyclic and not have['run'] and not have['checked'] and not have['stop'] and all(
                self.simple(self.renamed.get(t, t)) for l in have
                if not isinstance(constant(l), Name) and l != 'must.equal' and not (l == 'wrap' and self.cuts(self.defs[name])) for t in self.targets(name, l))
        return self.easy[name]

    def cuts(self, g: Graph) -> bool:
        """Whether every `wrap` here is one instruction, as its size is a number that the processor has. See `one`."""
        sizes = {v: constant(str(g.edge_data(e).value)) for e in g.edges() for v in g.target(e)}
        return all(sizes.get(g.source(e)[0]) in (8, 16, 32, WORD) for e in g.edges() if str(g.edge_data(e).value) == 'wrap')


class Drawing:
    """Draws one piece: follows the definitions until a test, a loop or the end."""

    def __init__(self, c: Compiler, f: Function, key: Any) -> None:
        self.c, self.f = c, f
        self.entered = False
        self.key = key
        self.parts: dict[tuple[Value, int], Value] = {}          # what was looked up in memory already
        self.boxes: dict[tuple[Any, ...], list[Value]] = {}      # those of PURE, with their inputs -> what they give
        self.sums: dict[Value, tuple[Any, ...]] = {}             # a number -> the sum, difference or product that it is
        self.makers: dict[Value, tuple[str, list[Value]]] = {}   # a number -> the sum, difference or product that made it
        self.exact: dict[Value, tuple[str, list[Value]]] = {}    # a number that was checked -> the box that made it, and of what: see `cut`
        self.dividends: dict[tuple[Value, Value, str], Value] = {}   # a number and its divisor, see `divided`
        self.pairps: dict[int, Value] = {}       # the answer of a pairp -> the kind it looked at
        self.held: dict[int, tuple[Value, list[int], bool, Optional[int]]] = {}         # as Held, for the wires of words
        program, given = key
        ks = kinds(program) + kinds(given)
        self.d = Diagram(len(ks))
        self.piece = Piece(c.title(fill(program, [('w', 0)] * len(kinds(program)))), ks)
        leaves: list[Value] = [('w' if k == 'number' else k, w) for k, w in zip(ks, self.d.inputs)]
        p, x = fill(program, leaves), fill(given, leaves)
        self.hold(p)
        self.hold(x)
        try:
            if p[0] == 'entry':
                self.jump(('quote', p[1]), x)
            form = f.forms.get(key[0], given)
            if key == f.first and form != given and join(form, given) == form:
                self.jump(p, x)                  # into the loop
            result = self.run(p, x, True)
            self.finish('ret', result)
        except Ended:
            pass
        self.piece.picked, self.piece.steps = c.picker.pick(self.piece.drawn)
        f.stops |= any(n.endswith(('.jo', '.jne')) for n in names(self.piece.picked))

    # --- how a piece ends
    def finish(self, end: str, value: Value) -> None:
        leaves: list[Value] = []
        s = shape(value, leaves)
        if end == 'ret':
            old = self.f.result
            new = s if old is None else join(old, s)
            if new is None:
                name = 'main' if self.f.name == 'enter' else self.f.name         # `enter` ends with what main gives
                raise Unsupported(f'{self.c.spot(name)}{name} gives a program or the world in one case and something else in another. '
                                  'Both programs that an `ite` picks from have to end in the same way')
            new = small(new, len(RESULTS))
            self.f.wider |= old not in (None, new)
            self.f.result = new
            if new != s:
                leaves = []
                shape(self.convert(value, new), leaves)
        if end == 'stop' and value[0] == 'k':
            self.piece.trouble = int(value[1])
        self.close(end, [self.wire(v) for v in leaves], [])

    def close(self, end: str, outputs: list[int], to: list[tuple[Any, int]]) -> None:
        self.piece.end, self.piece.to = end, to
        # what is known about pairs in memory goes along as more outputs, so that it is still there when instructions are picked
        need = self.d.needed(outputs)
        more: dict[int, int] = {}

        def output(w: int) -> int:
            return more.setdefault(w, len(outputs) + len(more))
        for w, (kind, inside, owned, part) in self.held.items():
            if w in need or owned and w in self.d.inputs:
                self.piece.pairs.append(Held(output(w), kind[1] if kind[0] == 'k' else [output(int(kind[1]))],
                                             [output(v) for v in inside], owned, part))
        self.piece.drawn = self.d.graph(outputs + list(more))
        self.piece.outputs = len(outputs)
        raise Ended()

    def jump(self, program: Value, given: Value) -> None:
        given = self.ahead(program, given)
        leaves: list[Value] = []
        key = (shape(program, leaves), shape(given, leaves))
        self.close('jump', [self.wire(v) for v in leaves], [(key, len(leaves))])

    def ahead(self, program: Value, x: Value, plain: Optional[Value] = None) -> Value:
        """What is handed to the next piece, in the form that a loop there works on. `plain` is x without what a test
        tells about it: what is put in memory for the next piece is put there before the jump, so also if the test fails."""
        plain = x if plain is None else plain
        ps, s = shape(program, []), shape(x, [])
        form = self.f.forms.get(ps)
        if form and join(form, s) == form:
            return self.carried(plain, x, form)
        before = [*self.f.pieces, self.f.first, self.key]
        y = self.widened(program, x, before, self.c.many, plain)
        t = shape(y, [])
        less = self.c.cyclic.intersection(programs(ps)) and any(p == ps and u != t and join(u, t) == t for p, u in before)
        if t != s or less:                       # start again, now that this is known
            self.f.forms[ps], self.f.wider = t, True
        return y

    def widened(self, program: Value, x: Value, before: list[Any], limit: int, plain: Optional[Value] = None) -> Value:
        """If a recursion runs the same program on something larger than before, only what both have in
        common is kept known, so that this comes to an end. The rest goes in memory. And if one form covers
        the other, one version of the program is enough."""
        ps = shape(program, [])
        s = old = shape(x, [])
        if size(ps) + size(s) > LARGEST:
            raise Unsupported(GROWS)
        if self.c.cyclic.intersection(programs(ps)) and (ps, s) not in before:
            for p, t in before:
                new = join(s, t) if p == ps else None
                if new and (size(s) > size(t) or new in (s, t)):
                    s = new
        s = small(s, limit - len(kinds(ps)))
        return self.carried(x if plain is None else plain, x, s)

    def carried(self, plain: Value, x: Value, s: Any) -> Value:
        """x in the form s, made from `plain`, which is the same value with nothing known from a test."""
        if shape(x, []) == s:
            return x
        if x[0] == s[0] and (x[0] in ('pair', 'pev', 'comp', 'ite') or x[0] == 'array' and s[2][0] not in ('row', 'table')):
            return (x[0], *(self.carried(p, y, t) for p, y, t in zip(plain[1:], x[1:], s[1:])))
        return self.convert(plain, s)

    # --- values whose form is only known when the program runs. What the numbers mean is in heap.chyp
    def heap(self) -> Value:
        """The memory with the pairs. They never change, so it does not matter when it is looked at."""
        return ('mem', self.d.box('heap', [], 1)[0])

    def hold(self, v: Value, inside: Optional[list[Value]] = None, part: Optional[int] = None) -> Value:
        """Remember which wires of a value may lead to pairs in memory. Without `inside` they belong to this piece now."""
        if v[0] in ('any', 'cell'):
            kind = v[1] if v[0] == 'any' else ('k', PAIR)
            word = v[-1]
            old = self.held.get(word[1])
            if word[0] == 'w' and (inside is not None or kind[0] != 'k' or kind[1] == PAIR):
                words = [x[-1][1] for x in inside or [] if x[0] in ('any', 'cell') and x[-1][0] == 'w']
                if old is None:
                    self.held[word[1]] = kind, [w for w in words if w != word[1]], inside is None, part
        elif v[0] not in ('w', 'k', 'mem', 'out', *ATOMS):
            for x in v[1:]:
                self.hold(x, inside)
        return v

    def convert(self, v: Value, s: Any) -> Value:
        """The same value, with less of its form known."""
        if s == ANY_SHAPE:
            return self.any(v)
        if s == CELL_SHAPE and v[0] in PROGRAMS:
            return ('cell', self.any(v)[2])
        if s == CELL_SHAPE and v[0] == 'pair':
            a, b = self.any(v[1]), self.any(v[2])
            made = self.apart(('quote', 'heap.pair'), pack([*a[1:], *b[1:], self.heap()]))
            return self.hold(('cell', made[1]))
        if v[0] == 'array' and s == ROW_SHAPE:
            return self.row(v)
        if v[0] == 'array' and s[2][0] == 'table':
            return self.stored(v)
        if v[0] in ('pair', 'pev', 'comp', 'ite', 'array'):
            return (v[0], *(self.convert(x, y) for x, y in zip(v[1:], s[1:])))
        return v

    def any(self, v: Value) -> Value:
        if v[0] == 'any':
            return v
        if v[0] in ('w', 'k'):
            return ('any', ('k', NUMBER), v)
        if v[0] == 'sym':
            return ('any', ('k', SYMBOL), ('w', self.d.box('symbol.' + self.c.symbol(v[1])[2:], [])[0]))
        if v[0] in ('pair', 'cell'):
            return ('any', ('k', PAIR), self.convert(v, CELL_SHAPE)[1])
        if v[0] == 'quote':
            return ('any', ('k', PAIR), ('w', self.d.box('quoted.' + v[1], [])[0]))
        if v[0] in ('pev', 'comp'):
            return self.any(self.opened(v))
        if v[0] == 'array':                      # the list that it is: array.sized itself makes it
            if v[1][0] == 'size':
                numbers = self.stored(v)[2][1:]
                return self.any(pack([*numbers, ('k', 0)]))
            if v[1] == NO_SIZE:
                raise Unsupported(f'{self.piece.name} makes a list of an array whose size is not known there')
            return self.any(self.apart(('quote', 'array.sized'), ('pair', v[1], v[2])))
        if v[0] == 'ite':
            return self.choose(v[1], self.any(v[2]), self.any(v[3]))
        raise Unsupported(f'{self.piece.name} puts the world in a pair that is only known when the program runs')

    def array(self, box: str, a: list[Value], last: bool) -> Optional[Value]:
        """What a box of ARRAYS gives, if that can be said without making a list."""
        v = a[0]
        if box == 'array.sized':
            n = self.number(v)
            if n[0] == 'k' and n[1] <= FEW:      # at once, since a place that is known now may not be known later
                return self.stored(('array', ('size', max(n[1], 0)), a[1]))
            return ('array', n, lighter(a[1]))
        if box == 'array.stored':
            return self.stored(v)
        if box == 'array.scan':
            return self.scan(v, a[1])
        if box == 'array.outer':
            return self.outer(v, a[1], a[2])
        if box == 'array.matmul':
            return self.matmul(a[:3], a[3], a[4])
        if box == 'array.fold':
            return self.fold(v, a[1], a[2], last)
        if box == 'array.fold.rows':
            return self.rows(*a)
        if v[0] != 'array':
            return None
        if box == 'array.size':
            return extent(v)
        if box == 'heap.array.row':
            return self.row(v)[2][1]
        i = self.number(a[1])
        if box == 'array.at' and v[2][0] == 'row':
            return self.of('array.at', v[2][1], v[1], i, self.heap())[0]
        program = v[2]
        if box == 'array.at':
            program = ('ite', self.call('array.inside', [extent(v), i], False)[0], program, ('quote', 'array.nothing'))
        return self.number(self.run(program, i, False))

    def stored(self, v: Value) -> Value:
        """The array with its numbers worked out: in memory, or as a table if there are only a few."""
        if v[0] == 'array' and v[1][0] == 'size':
            if v[2][0] == 'table':
                return v
            return ('array', v[1], ('table', *(self.number(self.run(v[2], ('k', i), False)) for i in range(v[1][1]))))
        return self.row(v)

    def row(self, v: Value) -> Value:
        """The array with its numbers in memory."""
        if v[0] == 'array':
            if v[1][0] == 'size':
                v = ('array', extent(v), v[2])
            if v[2][0] == 'row':
                return v
            if v[2][0] == 'pev' and v[2][1] == ('quote', 'array.put.at') and v[2][2][0] == 'pair' and v[2][2][2][0] == 'pair':
                _, b, (_, i, n) = v[2][2]
                if b[0] == 'array' and i[0] in ('w', 'k'):       # one other number: the rest is there already
                    b = self.row(('array', v[1], b[2]))
                    return ('array', v[1], self.apart(('quote', 'heap.array.put'), pack([b, i, self.number(n), self.heap()]))[1][2])
            if found := self.taken(v):
                at, size, inside = found
                return ('array', v[1], ('row', self.apart(('quote', 'heap.array.store.parts'), pack([v[1], at, size, inside, self.heap()]))[1]))
            store: Value = ('quote', 'heap.array.store')
            # with room for two more. What this puts in memory first is an operand too
            x = self.widened(store, pack([v[1], v[2], self.heap()]), [], len(ARGS) - 2)
            size, program = x[1], x[2][1]
            if over := rows_read(program)[:2]:
                store, x = ('quote', 'heap.array.store.over'), pack([size, program, over[0], over[-1], x[2][2]])
            made = self.apart(store, x)
        else:
            size = self.call('array.size', [v], False)[0]
            made = self.apart(('quote', 'heap.array.of'), pack([size, v, self.heap()]))
        return ('array', size, ('row', made[1]))

    def taken(self, v: Value) -> Optional[tuple[Value, Value, Value]]:
        """For what array.take gives, if its numbers are in a row: where it starts, how many there are, and the program for a
        number that is there."""
        if v[0] == 'array' and v[1][0] != 'size' and v[2][0] == 'pev' and v[2][1] == ('quote', 'array.take.at') and v[2][2][0] == 'pair':
            _, start, b = v[2][2]
            p = b[2] if b[0] == 'array' else b
            while p[0] == 'pev' and p[1] in (('quote', 'array.drop.at'), ('quote', 'array.reverse.at')) and p[2][0] == 'pair' and p[2][2][0] == 'array':
                p = p[2][2][2]                   # these only say where to read, so a row of a matrix is a row too
            if b[0] == 'array' and p[0] == 'row' and b[1] != NO_SIZE:
                return start, extent(b), lighter(('pev', ('quote', 'array.drop.at'), v[2][2]))
        return None

    def fold(self, program: Value, start: Value, v: Value, last: bool) -> Optional[Value]:
        """array.fold of what array.scan, array.outer or array.fold.rows gives, in one pass, and of what array.take gives, as three loops."""
        if v[0] == 'later' and v[1] == 'rows':
            return self.fold_rows(program, start, v, last)
        if v[0] == 'later':
            _, kind, inner, b, *more = v
            args = [extent(b), program, start, inner, lighter(b[2]), *(('array', extent(c), self.row(c)[2]) for c in more)]
            if len(kinds(shape(pack(args), []))) > len(ARGS):
                return self.one('', 'array.fold', [program, start, self.now(v)], last, 1)[0]
            return self.call(f'heap.array.{kind}.fold', args, last)[0]
        if not (found := self.taken(v)):
            return None
        at, size, inside = found
        zeros: Value = ('array', NO_SIZE, ('quote', 'array.nothing'))
        return self.follow('heap.array.fold.parts', [v[1], at, size, program, ('array', NO_SIZE, inside), zeros, start], last)[0]

    def now(self, v: Value) -> Value:
        """What array.scan, array.outer and array.fold.rows give is only worked out when something else than array.fold needs it."""
        if v[0] != 'later':
            return v
        return {'scan': self.scan, 'outer': self.outer, 'rows': self.rows}[v[1]](*v[2:], now=True)

    def scan(self, program: Value, v: Value, now: bool = False) -> Value:
        """All running totals of an array, or the same with another program than add."""
        if v[0] != 'array' or v[1][0] == 'size':
            v = self.stored(v)
        if v[1][0] == 'size':
            numbers: list[Value] = []
            for n in v[2][1:]:
                numbers.append(self.number(self.run(program, ('pair', numbers[-1], n), False)) if numbers else n)
            return ('array', v[1], ('table', *numbers))
        if not now:
            return ('later', 'scan', program, v)
        scan: Value = ('quote', 'heap.array.scan')
        x = self.widened(scan, pack([v[1], program, v[2], self.heap()]), [], len(ARGS) - 2)
        size, (_, program, (_, one, mem)) = x[1], x[2]
        if over := rows_read(('pev', ('quote', 'array.map.at'), ('pair', program, ('array', size, one))))[:2]:
            scan, x = ('quote', 'heap.array.scan.over'), pack([size, program, one, over[0], over[-1], mem])
        return ('array', size, ('row', self.apart(scan, x)[1]))

    def outer(self, program: Value, b: Value, c: Value, now: bool = False) -> Value:
        """The program on each number of b with each of c."""
        b, c = [self.stored(v) if v[0] != 'array' or v[1][0] == 'size' else v for v in (b, c)]
        rows, columns = extent(b), extent(c)
        n = self.one('', 'mul', [rows, columns], False, 1)[0]
        if b[1][0] == c[1][0] == 'size' and n[1] <= FEW:
            few = [self.number(self.run(program, ('pair', x, y), False)) for x in self.numbers(b) for y in self.numbers(c)]
            return ('array', ('size', len(few)), ('table', *few))
        if not now:
            return ('later', 'outer', program, b, c)
        # each row needs all that is known of the program and of b. The loop has room for one number of each
        if len(kinds(shape(program, []))) > 1:
            program = self.convert(program, CELL_SHAPE)
        if b[1][0] == 'size' or len(kinds(shape(b[2], []))) > 1:
            b = self.row(b)
        x = pack([n, rows, columns, program, lighter(b[2]), ('array', NO_SIZE, self.row(c)[2]), self.heap()])
        return ('array', n, ('row', self.apart(('quote', 'heap.array.outer'), x)[1]))

    def rows(self, program: Value, start: Value, sizes: Value, b: Value, now: bool = False) -> Value:
        """array.fold of each row of b. The sizes say how many numbers a row has."""
        sizes, b = [self.row(v) if v[0] != 'array' or v[1][0] == 'size' else v for v in (sizes, b)]
        if not now:
            return ('later', 'rows', program, start, sizes, b)
        n, *args = self.rows_loop([], program, start, sizes, b)
        return ('array', n, ('row', self.apart(('quote', 'heap.array.rows'), pack([n, *args, self.heap()]))[1]))

    def rows_loop(self, more: list[Value], program: Value, start: Value, sizes: Value, b: Value) -> list[Value]:
        """How many rows, what stays the same, sizes and b, for a loop that begins with three more numbers, and these as well."""
        def wide() -> bool:
            return len(kinds(shape(pack([*more, *args]), []))) > len(ARGS) - 3
        args = [extent(sizes), pack([program, start, extent(b)]), ('array', NO_SIZE, lighter(sizes[2])), ('array', NO_SIZE, lighter(b[2]))]
        if wide():
            args[2:] = [('array', NO_SIZE, self.row(v)[2]) for v in (sizes, b)]
        if wide():                               # with pairs in memory for the program, its start and the size of b
            args[1] = self.convert(args[1], CELL_SHAPE)
        return args

    def fold_rows(self, program: Value, so_far: Value, v: Value, last: bool) -> Value:
        """array.fold of what array.fold.rows gives: nothing goes to memory. If the numbers may be grouped in any way, it is one loop over
        all rows together."""
        inner, start, sizes, b = v[2:]
        args = self.rows_loop([program], inner, start, sizes, b)
        if program == inner and GROUPED.get(program) == start and self.c.library(program[1]):
            return self.call('heap.array.rows.fold', [self.number(so_far), args[1], args[0], *args[2:]], last)[0]
        return self.call('array.rows', [program, so_far, args[1], args[0], *args[2:]], last)[0]

    def matmul(self, counts: list[Value], b: Value, c: Value) -> Value:
        """The products of the matrices in b with those in c, in a row of its own."""
        k, p, q = [self.call('array.count', [self.number(n)], False)[0] for n in counts]
        b, c = self.row(b), self.row(c)
        sizes = [k, p, q, extent(b), extent(c)]
        known = all(v[0] == 'k' for v in sizes)              # otherwise a function: it divides, so nothing is lost by calling it
        rows = self.call('array.matmul.rows', sizes, False)[0] if known else self.apart(('quote', 'array.matmul.rows'), pack(sizes))
        n = self.one('', 'mul', [self.one('', 'mul', [k, q], False, 1)[0], rows], False, 1)[0]
        x = pack([n, k, rows, p, q, ('array', NO_SIZE, b[2]), ('array', NO_SIZE, c[2]), self.heap()])
        return ('array', n, ('row', self.apart(('quote', 'heap.array.matmul'), x)[1]))

    def numbers(self, v: Value) -> list[Value]:
        """All numbers of an array, if its size is known and small."""
        n = v[1][1]
        return [self.number(self.run(v[2], ('k', i), False)) for i in range(n)]

    def opened(self, v: Value) -> Value:
        """A program as the pairs that it is, as in the Python runtime."""
        return as_pairs(v) or ('cell', self.any(v)[2])

    def of(self, name: str, *args: Value) -> list[Value]:
        """What a definition of heap.chyp gives."""
        return [self.now(v) for v in self.follow('heap.' + name, list(args), False)]

    def number(self, v: Value) -> Value:
        """What arithmetic sees: something that is not a number counts as 0."""
        if v[0] == 'any':
            return v[2] if v[1] == ('k', NUMBER) else self.of('number', *v[1:])[0]
        return as_number(v)

    def truth(self, v: Value) -> Value:
        """A number that is 0 only for the number 0."""
        if v[0] == 'any':
            return self.of('truth', *v[1:])[0]
        if v[0] == 'array':
            return extent(v)                # the empty array is 0
        return v if v[0] in ('w', 'k') else ('k', 1)

    def pairp(self, v: Value) -> Value:
        if v[0] in ('mem', 'out'):
            raise Unsupported(f'{self.piece.name} asks whether the world is a pair')
        if v[0] == 'array':
            return self.call('array.inside', [extent(v), ('k', 0)], False)[0]
        if v[0] != 'any':
            return ('k', int(is_pair(v)))
        t = self.of('pairp', *v[1:])[0]
        if t[0] == 'w':
            self.pairps[t[1]] = v[1]
        return t

    def letters(self, p: str, a: list[Value]) -> Value:
        """How many bytes the text of a symbol has, or one of them."""
        more = [self.number(v) for v in a[1:]]
        if a[0][0] in ('w', 'k', 'pair', 'cell', 'array', *PROGRAMS):
            return ('k', 0)
        if a[0][0] == 'sym' and all(v[0] == 'k' for v in more):
            given = (a[0][1], more[0][1]) if more else a[0][1]
            return ('k', self.c.rt.op(p, given))
        return self.of(p, *self.any(a[0])[1:], *more, self.heap())[0]

    def enter(self, name: Value, x: Value) -> None:
        """The last step: go to the code of a program that is only known now. What is not a name goes to
        code that gives 0."""
        nothing = ('w', self.d.box('named.heap.nothing.runs', [])[0])
        at = self.choose(self.same(name[1], ('k', NAME)), name[2], nothing)
        self.leave([self.of('code', at, self.heap())[0], *x[1:]])

    def body(self, v: Value) -> Value:
        """The program of a definition, as a value: it is written in the file, and its address is before the name."""
        if v[0] != 'any':
            return ('k', 0)
        if not self.c.bodies:                    # only the interpreter gets here
            self.finish('stop', ('k', UNKNOWN))
        name = self.same(v[1], ('k', NAME))
        at = self.choose(name, v[2], ('w', self.d.box('named.heap.nothing.runs', [])[0]))
        return ('any', self.choose(name, ('k', PAIR), ('k', NUMBER)),
                self.choose(name, self.of('body', at, self.heap())[0], ('k', 0)))

    def leave(self, values: list[Value], label: str = '') -> None:
        """Go to another function instead of returning: the one with this label, or at the address that is
        the first of the values. It gives any value."""
        old = self.f.result
        self.f.result = ANY_SHAPE if old is None else join(old, ANY_SHAPE)
        if self.f.result is None:
            raise Unsupported(f'{self.f.name} gives the world, and runs a program that comes out of memory as its last step')
        self.f.wider |= old not in (None, self.f.result)
        self.f.stops = True
        self.piece.goto = label
        self.close('leave', [self.wire(v) for v in values], [])

    # --- numbers
    def wire(self, v: Value) -> int:
        v = self.number(v)
        if v[0] == 'k':
            return self.d.value(v[1])
        if v[0] in ('w', 'mem', 'out'):
            return int(v[1])
        raise Unsupported(f'{self.piece.name} uses something as a number that is none: {v[0]}')

    def box(self, label: str, args: list[Value], outs: int = 1) -> list[Value]:
        # the same box of the same numbers is there already
        same = (label, *(self.sums.get(a, a) for a in args))
        if label not in PURE or same not in self.boxes:
            self.boxes[same] = [('w', w) for w in self.d.box(label, [self.wire(a) for a in args], outs)]
        if label in ('add', 'sub', 'mul'):       # what is asked of the answer, `fits` or `wrap`, is one instruction with it
            self.sums[self.boxes[same][0]] = same
            self.makers[self.boxes[same][0]] = label, args
        if label in WORDS and any(a in self.exact for a in args):
            self.exact[self.boxes[same][0]] = label, args
        return self.boxes[same]

    def cut(self, v: Value) -> Value:
        """n.64 * id ; wrap. The overflow is wanted here, so a sum, difference or product that goes in is not checked, and neither are the ones that it is
        made of: cut_add, cut_sub, cut_sub_r and cut_mul in machine/cuts.chyp and sizes.chyp. If something else needs the same number, that one is still checked."""
        if v[0] == 'k':
            return ('k', self.c.rt.op('wrap', (WORD, v[1])))
        if v not in self.exact:
            return v                             # every other number here fits
        label, args = self.exact[v]
        if label in WORDS:                       # cut_and, cut_or and cut_xor: of numbers that fit they give one that fits
            return self.box(label, [self.cut(a) for a in args])[0]
        return self.box('wrap', [('k', WORD), *self.box(label, [self.cut(a) for a in args])])[0]

    def divided(self, p: str, x: Value, by: Value) -> list[Value]:
        """x is in a register, so it has 64 bits: that is what the rules of x86/arithmetic/floor.chyp ask. For each divisor
        it is said once, so that `both_10` in dividing.py finds a quotient and what is left of the same number. A power of 2
        needs no division for either of them."""
        key = x, by, p if power_of_two(by[1]) >= 0 else ''
        if key not in self.dividends:
            self.dividends[key] = ('w', self.d.box('x86_low64', [self.wire(x)])[0])
        return self.box(p, [self.dividends[key], by])

    # --- running a program that is known
    def run(self, p: Value, x: Value, last: bool) -> Value:
        """Run it on x. As the last step, that may end the piece instead."""
        if p[0] == 'quote':
            name = p[1]
            n = len(self.c.defs[name].inputs())
            args = []
            for _ in range(n - 1):
                args.append(self.part(x, 0))
                x = self.part(x, 1)
            return pack([self.now(v) for v in self.call(name, [*args, x][:n], last)])
        if p[0] == 'table':
            i, found = self.number(x), ('k', 0)
            if i[0] == 'k':
                return p[1 + i[1]] if 0 <= i[1] < len(p) - 1 else ('k', 0)
            for j, n in enumerate(p[1:]):        # there is a number at i, so the first one needs no test
                found = self.choose(self.same(i, ('k', j)), n, found) if j else n
            return found
        if p[0] == 'row':
            return self.of('array.word', p[1], self.number(x), self.heap())[0]
        if p[0] == 'pev':
            return self.run(p[1], ('pair', p[2], x), last)
        if p[0] == 'comp':
            return self.run(p[2], self.run(p[1], x, False), last)
        if p[0] == 'ite':
            t = self.truth(p[1])
            if t[0] == 'k':
                return self.run(p[2] if t[1] else p[3], x, last)
            if not last:
                return self.apart(('ite', t, *p[2:]), x)
            leaves: list[Value] = []
            to = []
            for q, kind in zip(p[2:], (self.pairps.get(t[1]), None)):
                before = len(leaves)
                q = known_as(q, kind) if kind else q
                given = self.ahead(q, known_as(x, kind) if kind else x, x)
                key = (shape(q, leaves), shape(given, leaves))
                to.append((key, len(leaves) - before))
            test = self.d.box('truth', [self.wire(t)])
            self.close('branch', test + [self.wire(v) for v in leaves], to)
        if p[0] in ('mem', 'out'):
            raise Unsupported(f'{self.piece.name} runs the world')
        if p[0] in ('w', 'k', 'sym'):
            return ('k', 0)                      # what is not a program gives 0
        given = ('pair', self.any(p), self.any(x))
        if last:
            f, leaves = self.c.function(('quote', 'heap.run.with'), ('pair', HOW, given))
            # The interpreter with another `how` goes to the one of the running program too. A jump to its own start would forget which code
            # HOW stands for, and then a call would be looked up for ever
            if f is not self.f:
                self.leave(leaves, f.label)
        return self.call('heap.run', list(given[1:]), last)[0]

    def apart(self, p: Value, x: Value, checked: bool = False) -> Value:
        """Compile it as a function of its own, and call that."""
        x = self.widened(p, x, list(self.c.functions), len(ARGS))
        leaves = []
        key = (shape(p, leaves), shape(x, leaves))
        if self.c.guess and key in self.c.likely and key not in self.c.functions:
            self.c.guessed.append(self.f.first)
            f = Function(self.c.title(p), 'likely', [])
            f.result, f.first = self.c.likely[key], key
        else:
            f, leaves = self.c.function(p, x)
        if f.result is None and f in [self.c.functions[k] for k in self.c.open]:
            raise Unknown(f)
        if f.result is None:
            if {b.end for b in f.pieces.values() if not b.to} != {'stop'}:
                raise Unsupported(f'{f.name} never gives an answer')
            f.result = shape(('w', 0), [])       # it always stops, and what it would give doesn't matter
        self.f.stops |= f.stops and not checked
        self.f.uses[f.first], self.f.calls[f.first] = f.result, f.label
        ks = kinds(f.result)
        box = f'{"checked" if checked else "call"}.{f.label}'
        CALLS[box] = ['number'] * checked + ks
        outs = self.d.box(box, [self.wire(v) for v in leaves], len(CALLS[box]))
        if self.c.may_not_end(p):
            self.d.stay.update(outs)
            self.c.running.add(box)
        trouble, wires = outs[:checked], outs[checked:]
        result = fill(f.result, [('w' if k == 'number' else k, w) for k, w in zip(ks, wires)])
        self.hold(result)                        # after `checked` too: if it stops, the result is 0
        if checked:
            return ('pair', ('w', trouble[0]) if f.stops else ('k', 0), result)
        return result

    def call(self, name: str, args: list[Value], last: bool) -> list[Value]:
        if name == 'heap.run':                   # one function is enough for this and the calls inside the interpreter
            name, args = 'heap.run.with', [HOW, *args]
        outs = len(self.c.defs[name].outputs())
        if name in self.c.cyclic:
            q: Value = ('quote', name)
            if last and outs == 1:
                if self.piece.name == name and not self.entered:
                    self.entered = True          # this piece is that definition
                    return self.follow(name, args, True)
                self.jump(q, pack(args))
            return self.wires_of(self.apart(q, pack(args)), outs)
        if name == self.piece.name or name.startswith('native_') and any(a[0] == 'k' for a in args):
            return self.follow(name, args, last)
        if last and outs == 1 and not name.startswith('native_'):
            self.jump(('quote', name), pack(args))       # a piece of its own is easier to read
        if not self.c.simple(name) and not (name.startswith('array.') and self.c.library(name)):      # those are only a few boxes
            return self.wires_of(self.apart(('quote', name), pack(args)), outs)
        return self.follow(name, args, last)

    def wires_of(self, v: Value, n: int) -> list[Value]:
        """The n outputs of a definition, also when all that is known about them is that they are a pair in memory."""
        out = []
        for _ in range(n - 1):
            out.append(v[1] if v[0] == 'pair' else self.part(v, 0))
            v = v[2] if v[0] == 'pair' else self.part(v, 1)
        return [*out, v]

    def follow(self, name: str, args: list[Value], last: bool) -> list[Value]:
        """The definition itself, box by box."""
        g = self.c.defs[name]
        value = dict(zip(g.inputs(), args))
        stays = self.c.stays.get(name, set())
        for e in self.order(g, stays):
            box, src, out = str(g.edge_data(e).value), [value[v] for v in g.source(e)], list(g.target(e))
            if box == 'array.sum' and src[0][0] == 'later' and self.c.library('array.sum'):
                box, src = 'array.fold', [('quote', 'array.plus'), ('k', 0), src[0]]
            if box != 'array.fold':
                src = [self.now(v) for v in src]
            if box == 'copy':
                if src[0][0] == 'array' and not self.c.library(name):
                    src = [self.stored(src[0])]  # what a program uses twice is worked out once
                got = [src[0], src[0]]
            else:
                got = self.one(name, box, src, last and out == list(g.outputs()), len(out))
                if e in stays:                   # it may never end, so it can't be left out
                    got = [self.now(v) for v in got]
            value.update(zip(out, got))
        return [value[v] for v in g.outputs()]

    def order(self, g: Graph, stays: set[int]) -> list[int]:
        """The boxes that something needs, or that may never end, and the one that gives the outputs last."""
        edges = topological(g)
        needed = alive([(list(g.target(e)), (list(g.source(e)), int(e in stays))) for e in edges], list(g.outputs()))
        live = [e for e, n in zip(edges, needed) if n]
        return sorted(live, key=lambda e: list(g.target(e)) == list(g.outputs()))

    def one(self, name: str, box: str, a: list[Value], last: bool, outs: int) -> list[Value]:
        """What one box gives."""
        defs = self.c.defs
        if outside(box):
            if self.c.system != LINUX:
                where = 'from a C library' if box.startswith(CLIB) else 'a system call of Linux'
                raise Unsupported(f'{name} uses {box}, {where}, and this program is for {self.c.system}')
            self.c.effects = True
            if box.startswith(CLIB):
                _, library, function = box.split('.')
                self.c.libraries[function] = library
            n, mem = self.d.box(box, [*(self.wire(self.number(v)) for v in a[:-1]), self.world(a[-1], 'mem')], 2)
            return [('w', n), ('mem', mem)]
        if self.c.kept(box):
            return unpack(self.kept(box, a), 2) if box in ('read', 'write.some') else [self.kept(box, a)]
        if box == 'must.equal' and all(v[0] in ('w', 'k') for v in a) and not a[0][0] == a[1][0] == 'k':
            return self.box(box, a)
        if box == 'trouble.is' and (known := self.c.is_trouble(int(a[1][1]))) is not None:
            return [('k', int(known))]
        if box in ARRAYS and (done := self.array(box, a, last)):
            return [done]
        if box in DEVICES:
            got = self.d.box(box, [*map(self.wire, a[:-1]), self.world(a[-1], 'out')], outs)
            return [*(('w', w) for w in got[:-1]), ('out', got[-1])]
        if box == 'x86.hlt':
            self.close('halt', [self.world(a[0], 'out')], [])
        if box.startswith('x86.') and box.endswith(('.store', '.store.at', '.store.by8')):
            return [('mem', self.d.box(box, [*map(self.wire, a[:-1]), self.world(a[-1], 'mem')])[0])]
        if box.startswith('x86.'):
            return self.box(box, a, outs)
        if box in FLAGGED and self.c.stand_in(name, box):
            if a[0] == ('k', WORD):              # they cut both numbers first
                a = [a[0], *(self.cut(self.number(v)) for v in a[1:3]), *a[3:]]
            return self.call('native_' + box, a, last)
        if box in defs:
            return self.call(self.c.renamed.get(box, box), a, last)
        c = constant(box)
        if isinstance(c, Name):
            if c.name not in defs:
                raise Unsupported(f'{name}: {c.name} has no definition')
            return [('quote', self.c.renamed.get(c.name, c.name))]
        if c is not None:
            return [('k', c) if isinstance(c, int) else ('sym', c)]
        p = prim_name(box)
        if p == 'cons':
            return [('pair', a[0], a[1])]
        if p in ('fst', 'snd'):
            return [self.part(a[0], int(p == 'snd'))]
        if p == 'pairp':
            return [self.pairp(a[0])]
        if p in ('symsize', 'symbyte'):
            return [self.letters(p, a)]
        if p == 'dyn':
            return [a[0]]
        if p in ('pev', 'comp'):
            return [(p, a[0], a[1])]
        if p == 'run':
            return [self.run(a[0], a[1], last)]
        if p == 'ite':
            return [self.choose(*a)]
        if p == 'checked':
            result = self.apart(a[0], ('pair', a[1], a[2]), checked=True)
            if self.f.first[0] == ('quote', 'start') and not (result[2][0] == result[2][2][0] == 'pair' and [v[0] for v in result[2][2][1:]] == ['mem', 'out']):
                raise Unsupported(f'{self.c.spot("main")}main has to give (status . world), so that the system gets an exit status: end with `exit.zero`, which is `n.0 * id ; cons`, '
                                  'after a box that gives only the world, such as `app.print` or `put.line`, and with nothing after `print` or `print.text`, which give the status too')
            return [result]
        if p == 'stop':
            self.f.stops = True
            self.finish('stop', self.number(a[0]))
        if p == 'assoc':
            return self.call('heap.assoc', a, last)
        if p == 'body':
            return [self.body(a[0])]
        if p == 'eq':
            return [self.same(a[0], a[1])]
        if p in ('peek', 'poke'):
            return [self.memory(p, a)]
        if p in NUMBERS or p in WORDS or p in SHIFTS or p == 'lt':
            a = [self.number(v) for v in a]
        if p == 'add' and ('k', 0) in a:         # as array.number writes it
            return [a[a[0] == ('k', 0)]]
        # these give a number that is there already, which has 64 bits, so there is nothing to check
        if p == 'mul' and ('k', 1) in a:
            return [a[a[0] == ('k', 1)]]
        if (p, a[-1]) in (('sub', ('k', 0)), ('div', ('k', 1))):
            return [a[0]]
        if p == 'mul' and ('k', 0) in a or (p, a[-1]) == ('mod', ('k', 1)):
            return [('k', 0)]
        if (p in NUMBERS or p in WORDS or p in SHIFTS or p == 'lt') and a[0][0] == a[1][0] == 'k' and -2**63 <= (
                n := self.c.rt.op(p, (a[0][1], a[1][1]))) < 2**63:
            return [('k', n)]                    # as the Python runtime works it out
        if p in ('div', 'mod') and a[1][0] == 'k' and self.c.picker.knows(p, a[1][1]):
            return self.divided(p, *a) if self.c.picker.dividing.works else self.box(p, a)
        if box == 'add' and name == 'counted.more' and self.c.library(name):
            # this only runs after a test that the number is less than another, so one more still fits: less_fits in machine/limits.chyp
            return self.box('wrap', [('k', 64), *self.box('add', a)])
        if p == 'wrap' and a[0][0] == 'k' and not self.c.special(name):          # the lower part of a number, such as an `int` of C
            if a[0][1] == WORD:
                return [self.cut(self.number(a[1]))]
            if a[0][1] in (8, 16, 32):
                return self.box(p, [a[0], self.cut(self.number(a[1]))])
            if 0 < a[0][1] < WORD:
                a = [a[0], self.cut(self.number(a[1]))]
        if p == 'wrap' and self.c.stand_in(name, p):
            return self.call('native_wrap', [self.number(v) for v in a], last)
        if p == 'wrap' and a[0] == ('k', WORD) and a[1] not in self.sums and a[1][0] in ('k', 'w'):
            return [a[1]]                        # the sum was worked out already, as x - 0 is x. It is in a register, so it has 64 bits
        if p == 'shl' and not self.c.special(name) and a[1][0] == 'k' and 0 < a[1][1] < WORD - 1:
            p, a = 'mul', [a[0], ('k', 1 << a[1][1])]          # shl_power in machine/derived: so `cut` sees a product
        if p in NUMBERS and not self.c.special(name) or p in SHIFTS and 'native_' + p in defs:
            return self.call('native_' + p, a, last)
        if p in NUMBERS or p in WORDS or p == 'lt' or p == 'wrap' and self.c.special(name):
            return self.box(p, a)
        if p is None:
            raise Unsupported(f'{name}: {box} has no definition')
        raise Unsupported(f'{name}: the box {box} is not supported in a native program yet')

    def part(self, v: Value, k: int) -> Value:
        if v[0] in PROGRAMS:
            v = self.opened(v)
        if v[0] == 'array':
            v = self.any(v)
        if v[0] == 'pair':
            return v[1 + k]
        if v[0] == 'any' and v[1][0] == 'k':
            v = ('cell', v[2]) if v[1][1] == PAIR else ('k', 0)
        if v[0] in ('any', 'cell'):
            if (v, k) not in self.parts:         # looking once is enough
                at = v[1] if v[0] == 'cell' else self.of('parts', *v[1:])[0]
                self.hold(('any', ('k', NUMBER), at), [v])
                self.parts[v, k] = self.hold(('any', *self.of(('first', 'second')[k], at, self.heap())), [v], k)
            return self.parts[v, k]
        if v[0] in ('w', 'k', 'sym'):
            return ('k', 0)                      # what fst and snd give for something that is no pair
        raise Unsupported(f'{self.piece.name} takes the world apart')

    def choose(self, test: Value, a: Value, b: Value) -> Value:
        test = self.truth(test)
        if test[0] == 'k':
            return a if test[1] else b
        if a == b:
            return a
        if a[0] == b[0] == 'pair':
            return ('pair', self.choose(test, a[1], b[1]), self.choose(test, a[2], b[2]))
        if a[0] in ('w', 'k') and b[0] in ('w', 'k'):
            t = self.d.box('truth', [self.wire(test)])[0]
            return ('w', self.d.box('ite', [t, self.wire(a), self.wire(b)])[0])
        if a[0] in PROGRAMS and b[0] in PROGRAMS:
            return ('ite', test, a, b)
        if a[0] == b[0] == 'array':
            a, b = self.stored(a), self.stored(b)
            if a[1] == b[1] and a[1][0] == 'size':
                return ('array', a[1], ('table', *(self.choose(test, x, y) for x, y in zip(a[2][1:], b[2][1:]))))
            a, b = self.row(a), self.row(b)
            return ('array', self.choose(test, a[1], b[1]), ('row', self.choose(test, a[2][1], b[2][1])))
        if a[0] == b[0] == 'cell':
            return self.hold(('cell', self.choose(test, a[1], b[1])), [a, b])
        if any(v[0] in ('mem', 'out') for v in (a, b)):
            raise Unsupported(f'{self.piece.name} picks between the world and something else')
        a, b = self.any(a), self.any(b)
        return self.hold(('any', self.choose(test, a[1], b[1]), self.choose(test, a[2], b[2])), [a, b])

    def same(self, a: Value, b: Value) -> Value:
        """1 if two values are equal."""
        if a[0] in ('w', 'k') and b[0] in ('w', 'k'):
            if a == b or a[0] == b[0] == 'k':
                return ('k', int(a == b))
            return self.box('eq', [a, b])[0]
        if any(v[0] in ('mem', 'out') for v in (a, b)):
            raise Unsupported(f'{self.piece.name} compares the world')
        if a[0] == b[0] == 'quote':
            return ('k', int(a == b))
        a, b = [self.opened(v) if v[0] in PROGRAMS else self.any(v) if v[0] == 'array' else v for v in (a, b)]
        if a[0] == b[0] == 'sym':
            return ('k', int(a == b))
        if 'pair' in (a[0], b[0]):
            one, two = (a, b) if a[0] == 'pair' else (b, a)
            tests = [self.pairp(two)]
            for i in (0, 1):
                if tests[-1] == ('k', 0):
                    return ('k', 0)
                tests.append(self.same(one[1 + i], self.part(two, i)))
            if tests[-1] == ('k', 0):
                return ('k', 0)
            tests = [t for t in tests if t[0] != 'k'] or [('k', 1)]
            while len(tests) > 1:
                tests[:2] = self.box('band', tests[:2])
            return tests[0]
        if {a[0], b[0]} <= {'any', 'cell'}:
            return self.call('heap.equal', [self.any(a), self.any(b)], False)[0]
        return self.words(a, b)

    def words(self, a: Value, b: Value) -> Value:
        return self.of('same', *self.any(a)[1:], *self.any(b)[1:])[0]

    # --- memory and the system
    def memory(self, p: str, a: list[Value]) -> Value:
        def pairs(v: Value) -> int:
            return self.d.box('cons', [pairs(v[1]), pairs(v[2])])[0] if v[0] == 'pair' else self.wire(v)
        w = self.d.box(p, [pairs(a[0]), self.world(a[1], 'mem')])[0]
        return ('w' if p == 'peek' else 'mem', w)

    def world(self, v: Value, kind: str) -> int:
        if v[0] != kind:
            if self.c.alone:
                raise Unsupported(f'{self.piece.name} reads, prints or uses memory, so it needs the world, and only a program with a `main` gets one')
            n = len(self.c.defs['main'].inputs())
            start = f'. main takes argc, argv, world, and here it has {n} input{"s" * (n != 1)}: start it with `no.arguments` or `app.arguments`' if n != 3 else ''
            raise Unsupported(f'{self.c.spot("main") if start else ""}{self.piece.name} uses something else as the world{start}')
        return int(v[1])

    def worked_out(self, program: Value) -> Value:
        if program[0] != 'quote':
            raise Unsupported(f'{self.piece.name}: worked.out needs a definition that is known while compiling, as in `quote.f ; worked.out`')
        kind, word = self.c.worked_out(self.c.spoken(program[1]))
        if kind == NUMBER:
            return ('k', word)
        if kind == PAIR:
            return ('any', ('k', PAIR), ('w', self.d.box('pair.' + str(word)[2:], [])[0]))
        raise Unsupported(f'{self.piece.name}: {program[1]} gives a symbol or a name, and `worked.out` is for numbers and pairs')

    def kept(self, box: str, a: list[Value]) -> Value:
        if box == 'worked.out':
            return self.worked_out(a[0])
        if box == 'fits' and a[0][0] == 'k':
            return a[0]
        if box == 'heap.words':
            return self.words(a[0], a[1])
        if box == 'heap.enter':
            self.enter(self.any(a[0]), self.any(a[1]))
        if box in ('fits', 'truth') or box in PLACES:
            [v] = self.box(box, a)
            if box == 'fits' and a[0] in self.makers:
                self.exact[v] = self.makers[a[0]]
            return v
        if box.startswith('jit.'):
            return self.machine(box, a)
        if box == 'answers.save':                # its kind and word as numbers, so the value still belongs to this piece
            return self.apart(('quote', 'heap.answers.put'), pack([self.number(a[0]), *self.any(a[1])[1:], ('mem', self.world(a[2], 'mem'))]))
        if box == 'answers.load':
            found = self.apart(('quote', 'heap.answers.get'), pack([self.number(a[0]), ('mem', self.world(a[1], 'mem'))]))
            return self.hold(('any', *found[1:]))
        mem, out = [self.world(self.part(a[-1], i), k) for i, k in enumerate(('mem', 'out'))]
        if box == 'exit':
            # a system call that takes the memory may be the last thing that the program does, so the memory is needed until the end
            self.close('exit', [self.wire(a[0]), out, *([mem] if self.c.effects else [])], [])
        if box == 'read':                        # file 0, and one byte. What is not 1 is the end, or an error
            n, mem, out = self.d.box('syscall.read', [self.d.value(0), self.wire(a[0]), self.d.value(1), mem, out], 3)
            return ('pair', self.follow('read.came', [('w', n)], False)[0], ('pair', ('mem', mem), ('out', out)))
        if box == 'write.text':
            if a[1][0] != 'sym':
                raise Unsupported(f'{self.piece.name}: write.text needs a text that is known while compiling')
            text = a[1][1].replace('_', ' ') + '\n'
            args = [self.wire(a[0]), self.d.box('text.' + self.c.text(text)[2:], [])[0], self.d.value(len(text.encode()))]
        elif box == 'write.symbol':
            _, kind, word = self.any(a[1])
            # what is not a symbol or a name has no text, and its length is found where there are only zeros
            at = self.choose(self.of('texts', kind)[0], word, self.of('nothing')[0])
            args = [self.wire(a[0]), self.wire(at), self.wire(self.of('length', at, self.heap())[0])]
        else:
            args = [self.wire(v) for v in a[:3]]
        if 'write' in self.c.replaced:
            return self.call('write', [*(('w', w) for w in args), ('pair', ('mem', mem), ('out', out))], False)[0]
        if 'write.linux' not in self.c.defs:     # a copy of the library from before it: a write that fails is not noticed, as then
            self.c.unnoticed = True
        elif box != 'write.some' and a[0] != ('k', 2):       # errors go to file 2: there is no other place for what can't be written there
            file = a[0] if a[0][0] == 'k' else ('w', args[0])
            return self.call('write.linux', [file, *(('w', w) for w in args[1:]), ('pair', ('mem', mem), ('out', out))], False)[0]
        n, out = self.d.box('syscall.write', [*args, mem, out], 2)
        world = ('pair', ('mem', mem), ('out', out))
        return ('pair', ('w', n), world) if box == 'write.some' else world

    def machine(self, box: str, a: list[Value]) -> Value:
        """The boxes of jit.chyp for memory with machine code."""
        if box == 'jit.letters':
            a = [a[0], self.any(a[1])[2]]        # only for symbols
        if box not in ('jit.name', 'jit.address', 'jit.interpreter'):
            return self.apart(('quote', box.replace('jit.', 'heap.')), pack([*map(self.number, a), self.heap()]))[1]
        if box == 'jit.name':
            return ('any', ('k', NAME), self.number(a[0]))
        if box == 'jit.address':
            return self.apart(('quote', 'heap.for.ever'), ('pair', self.any(a[0])[2], self.heap()))[1]
        # jit.interpreter: machine code goes there with the kind and word of a program, and those of its input
        f, _ = self.c.function(('quote', 'heap.run.with'), ('pair', HOW, ('pair', *[('any', ('w', 0), ('w', 0))] * 2)))
        f.stops = f.asked = True
        self.f.uses[f.first] = ANY_SHAPE
        return self.box('code.' + f.label, [])[0]


def pair_count(name: str) -> Any:
    """The same for those of COUNTING."""
    return ('quote', 'heap.' + name), pack_shape(['number'] * (2 if name in ('keep', 'drop') else 1) + ['mem'])


