"""Read a chyp file and translate its definitions to program bodies (code data)."""
from __future__ import annotations

import copy
import gc
import hashlib
import os
import re
from contextlib import contextmanager
from dataclasses import dataclass, field
from itertools import chain
from typing import Any, Callable, Collection, Iterator, NamedTuple, Optional

from lark import UnexpectedInput, v_args

from . import ready
from .backed import as_list, backed, inside, items
from .coding import code
from .kernel import parser as kparser
from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .kernel.parts import ApplyTacticPart, ImportPart, Part, ProofQedPart, ProofStartPart, ProofStepPart, RewritePart, TheoremPart
from .kernel.rule import Rule
from .kernel.state import State, module_filename
from .kernel import checker
from .values import Name

LIBRARY = 'lib'       # the folder of a program directory that has copies of the prelude

# arity of every generator the runtime implements itself
PRIMS: dict[str, tuple[int, int]] = {
    'copy': (1, 2), 'del': (1, 0), 'run': (2, 1), 'pev': (2, 1), 'comp': (2, 1),
    'ite': (3, 1), 'body': (1, 1), 'dyn': (1, 1), 'cons': (2, 1), 'fst': (1, 1),
    'snd': (1, 1), 'pairp': (1, 1), 'eq': (2, 1), 'lt': (2, 1), 'add': (2, 1),
    'sub': (2, 1), 'mul': (2, 1), 'div': (2, 1), 'mod': (2, 1), 'assoc': (2, 1),
    # process.chyp
    'stop': (1, 1), 'checked': (3, 1),
    # bits.chyp
    'band': (2, 1), 'bor': (2, 1), 'bxor': (2, 1), 'shl': (2, 1), 'shr': (2, 1), 'wrap': (2, 1),
    'peek': (2, 1), 'poke': (2, 1),
    # string.chyp
    'symsize': (1, 1), 'symbyte': (2, 1),
}


class ProgramError(Exception):
    """A mistake in the user's chyp program."""


STATEMENT = re.compile(r'^(?=[a-z])', re.M)
PROOF = re.compile(r'rewrite\s+([\w.]+)\s*:')
ANOTHER = re.compile(r'\b(gen|let|def|rule|rewrite|theorem|lemma|proposition|import|show)\s+[-\w]')      # a second statement in the same piece
proofs_of: dict[str, tuple[float, dict[str, Piece]]] = {}      # imported file -> when it was written, and its proofs that were left out
trees: dict[bytes, tuple[Any, dict[str, Piece]]] = {}         # text of a file -> its tree without proofs, and those proofs. Copies of the library share it
hashes: dict[str, tuple[tuple[int, int, int], bytes]] = {}  # file -> when it was written, its size and which one it is, and the hash of its text
MANY = 200                                                   # of each that are remembered
RULES = 40_000                                               # and so many rules in all


def text_hash(path: str) -> bytes:
    s = os.stat(path)
    now = s.st_mtime_ns, s.st_size, s.st_ino
    if path not in hashes or hashes[path][0] != now:
        with open(path, 'rb') as f:
            hashes[path] = now, hashlib.sha256(f.read()).digest()
    return hashes[path][1]


class Piece(NamedTuple):
    """A part of a file, and how much there is before it. `whole` puts blanks there, so that every line has its number: as long as the file,
    so it is made only when it is read."""
    before: int
    lines: int
    text: str

    def whole(self) -> str:
        return ' ' * (self.before - self.lines) + '\n' * self.lines + self.text


def without_proofs(text: str) -> tuple[str, dict[str, Piece]]:
    """The text with only the last step of each `rewrite`, since that is what the rule says, and the whole text of those that got shorter.
    Everything stays in its line and column."""
    out, left_out, at, lines = [], {}, 0, 0
    for piece in STATEMENT.split(text):
        name = PROOF.match(piece)
        if name:
            plain = re.sub('#.*', lambda m: ' ' * len(m[0]), piece)
            first, last = plain.find('='), plain.rfind('=')
            if first < last and not re.search('<=|~>|==', plain) and len(ANOTHER.findall(plain)) == 1:
                left_out[name[1]] = Piece(at, lines, piece)
                piece = piece[:first] + re.sub(r'\S', ' ', piece[first:last]) + piece[last:]
        out.append(piece)
        at, lines = at + len(piece), lines + piece.count('\n')
    return ''.join(out), left_out


class Before:
    """What there is after a file has imported some files of the library, and nothing else, so that the next file that begins in the same way starts
    from here. It holds while each of those files is at the same place, seen from the folder of the file that imports, and has the same text.

    Diagrams are shared, as they are inside one state: whoever changes one copies it first."""
    SHARED = 'graphs', 'rules', 'rule_sequence', 'proofs', 'defs', 'theorems'
    OWN = 'where', 'first'

    def __init__(self, st: ProgramState) -> None:
        self.read = [(name, path, text_hash(path)) for name, path in st.reading.items()]
        self.shared = {f: dict(getattr(st, f)) for f in (*self.SHARED, *self.OWN, 'left_out')}
        self.asked, self.stated, self.sequence, self.proving = st.asked, list(st.stated), st.sequence, st.proving
        self.proofs = {n: [copy.copy(p) for p in ps] for n, ps in st.imported_proofs.items()}
        self.alone: Optional[Alone] = None

    def again(self, st: ProgramState) -> Optional[dict[str, str]]:
        """Where these files are for another program, or nothing if one is not the same."""
        moved: dict[str, str] = {}
        for name, path, text in self.read:
            now = st.module_path(name)
            try:
                if text_hash(now) != text or moved.setdefault(path, now) != now:
                    return None
            except OSError:
                return None
        return moved

    def give(self, st: ProgramState, moved: dict[str, str]) -> None:
        for f in self.SHARED:
            setattr(st, f, dict(self.shared[f]))
        same = all(a == b for a, b in moved.items())
        for f in self.OWN:
            setattr(st, f, dict(self.shared[f]) if same else {n: (moved[path], line) for n, (path, line) in self.shared[f].items()})
        st.left_out = {n: (moved[path], text) for n, (path, text) in self.shared['left_out'].items()}
        st.stated, st.imported_proofs = list(self.stated), {n: [copy.copy(p) for p in ps] for n, ps in self.proofs.items()}
        st.sequence, st.proving = self.sequence, self.proving
        st.reading = {name: moved[path] for name, path, _ in self.read}
        st.imported |= {(os.path.realpath(path), '') for path in st.reading.values()}


def forget(kept: dict[Any, Any], rules: Callable[[Any], int]) -> None:
    """The oldest go when too much is remembered. A file with long proofs has 100 times the rules of a small one, so the rules are counted, not the files."""
    size = sum(map(rules, kept.values()))
    while len(kept) > MANY or size > RULES and len(kept) > 1:
        size -= rules(kept.pop(next(iter(kept))))


befores: dict[tuple[str, ...], list[Before]] = {}          # by the names that were imported
IMPORT = re.compile(r'import\s+([\w.]+)[ \t]*(?:\n|$)')


class Beginning:
    """The imports of library files that a file begins with, all together, so that they can be kept for the next process."""

    def __init__(self, file: str) -> None:
        self.file = file
        self.names: list[str] = []
        self.done = 0                             # how many of them were read or given
        self.parts: list[bool] = []               # for each one if the state got a part for it: not if another one had imported it
        self.all: Optional[tuple[Before, tuple[str, ...], list[bool]]] = None       # what there is after them
        self.new = True
        try:
            with open(file) as f:
                text = f.read()
        except OSError:
            return
        for piece in STATEMENT.split(text):
            m = IMPORT.match(re.sub('#.*', '', piece).strip())
            if m and m[1].startswith(LIBRARY + '.'):
                self.names.append(m[1])
            elif re.sub('#.*', '', piece).strip():
                break

    def place(self, st: ProgramState) -> str:
        return ready.place('library', (self.names, [text_hash(st.module_path(n)) for n in self.names]))

    def kept(self, st: ProgramState) -> Optional[dict[str, str]]:
        """Look for what there is after these imports, and give where the files are."""
        if not self.names or not ready.using:
            return None
        try:
            path = self.place(st)
        except OSError:
            return None
        self.all = beginnings.get(path) or ready.get(path)
        moved = self.all[0].again(st) if self.all else None
        if moved is None or not set(moved.values()).isdisjoint(st.file_stack):
            self.all = None
            return None
        self.new, self.parts = False, self.all[2]
        beginnings.pop(path, None)                # the newest is the last one
        beginnings[path] = self.all
        forget(beginnings, lambda b: len(b[0].shared['rules']))
        return moved

    def keep(self, st: ProgramState) -> None:
        if self.new and self.all and ready.using:
            self.new = False
            try:
                ready.put(self.place(st), self.all)
            except OSError:
                pass


beginnings: dict[str, tuple[Before, tuple[str, ...], list[bool]]] = {}          # those that this process has used


class ProgramState(State):
    """The chyp kernel's state, which also remembers definitions.

    A `theorem` can't be used as a rule, as in Chyp: Chyp crashes, and this says so. Two things are different.
    Importing the same file again does nothing, where Chyp reports its rules as defined twice. And `import lib.x` in a file of the library
    also finds `x` there, so that the file can be checked alone.
    """

    def __init__(self, file_name: str = '') -> None:
        super().__init__('', file_name)
        self.defs: dict[str, Graph] = {}
        self.imported: set[tuple[str, str]] = set()
        self.where: dict[str, tuple[str, int]] = {}
        self.texts: dict[str, list[str]] = {}     # file -> its lines, for messages
        self.first: dict[str, tuple[str, int]] = {}      # any name -> where it is for the first time
        self.stated: list[str] = []       # names of `rule` statements, in order
        self.theorems: dict[str, Rule] = {}       # what each `theorem` says. No rule: Chyp can't use them in a proof
        self.imported_proofs: dict[str, list[Part]] = {}      # theorem of an imported file -> its proof
        self.left_out: dict[str, tuple[str, Piece]] = {}        # a `rewrite` of an imported file whose steps were not read -> file, text
        self.at_once = False                                  # `check`: a proof that was left out is checked when it is read, and only what is needed later is kept
        self.found: dict[str, list[StepReport]] = {}          # what the kernel said about those
        self.forgotten: dict[str, tuple[str, Piece]] = {}       # theorem -> file, text, where the diagrams of its steps were forgotten
        self.read_again: tuple[str, list[Part]] = '', []      # the last one of those that was read again
        self.proving = ''                 # the one that is being read
        self.whole: Optional[list[tuple[str, Any, Any]]] = None      # where a proof is read that was left out: the name and the sides of each `rewrite` there
        self.file_stack = [file_name]
        self.home = home(file_name)
        self.only_imports = True          # so far
        self.tangled = False              # files import each other, or under other names
        self.before: Optional[Before] = None      # what those imports gave, if it is all that the file has imported
        self.asked: tuple[str, ...] = ()          # the names of those imports
        self.beginning: Optional[Beginning] = None
        self.reading: dict[str, str] = {}         # the files that they ask for, those that these files import too: name and place

    def add_part(self, p: Part) -> None:
        """The kernel only keeps the parts of the top file. Proofs in imported files are kept on the side."""
        super().add_part(p)
        if not isinstance(p, ImportPart):
            self.only_imports = False
        if isinstance(p, (RewritePart, ApplyTacticPart)):
            for name in map(rule_in, p.tactic_args):
                if name in self.theorems and name not in self.rules:
                    self.errors.append((self._file(), p.line, f'{name} is a theorem, and Chyp only takes a `rule` or a `rewrite` after `by`. '
                                        f'Write it as `rewrite {name} : ...`'))
        if self.import_depth > 0 and isinstance(p, (TheoremPart, ProofStartPart, ProofQedPart, ProofStepPart)):
            if p.name:
                self.proving = p.name
            self.imported_proofs.setdefault(self.proving, []).append(p)

    def steps_of(self, name: str) -> list[Part]:
        """The proof of a theorem of an imported file. Its steps are read now if they were left out: most files use few of the library's proofs."""
        if name in self.left_out:
            path, piece = self.left_out.pop(name)
            self.read_proof(name, path, piece)
            if self.at_once:
                self.found[name] = check_imported(self, [name])
                self.forgotten[name] = path, piece
                for p in self.imported_proofs[name]:
                    lighten(p)
        return self.imported_proofs.get(name, [])

    def read_proof(self, name: str, path: str, piece: Piece) -> None:
        """Read the text that was cut, with the steps. They have to prove what the rest of the text was taken for, and they get the number that they have
        in their file: what comes after that, the kernel doesn't let them use, and not the theorem itself."""
        self.imported_proofs[name] = []
        sequence, self.sequence = self.sequence, self.rule_sequence.get(name, 0) - 1
        before, self.import_depth = len(self.errors), self.import_depth + 1
        self.file_stack.append(path)
        try:
            tree, self.whole = kparser.GRAMMAR.parse(piece.whole()), []
            self.transform(tree)
            rule = self.rules.get(name)
            said, self.whole = self.whole, None
            if not rule or self.sequence != self.rule_sequence[name] or len(tree.children) != 1 or len(said) != 1 or said[0][0] != name or not all(
                    isinstance(g, Graph) and find_iso(g, side) for g, side in zip(said[0][1:], (rule.lhs, rule.rhs))):
                self.errors.append((path, piece.lines + 1, f'the proof of {name} was not understood: begin each statement in a line of its own, without blanks before it'))
        except UnexpectedInput as e:
            self.errors.append((path, e.line, f'Parse error in the proof of {name}'))
        finally:
            self.whole, self.sequence = None, sequence
            self.file_stack.pop()
            self.import_depth -= 1
        again = f"Rule '{name}' already defined"          # it is: this only adds the steps
        self.errors[before:] = [(path, line, msg) for _, line, msg in self.errors[before:] if not msg.startswith(again)]

    def sides(self, p: Part) -> list[Graph]:
        """The two diagrams of a step. The proof is read once more if they were forgotten."""
        name = p.name or ''
        if isinstance(p, RewritePart) and p.lhs is None and p.rhs is None and name in self.forgotten:
            if self.read_again[0] != name:
                light, errors = self.imported_proofs[name], list(self.errors)
                self.read_proof(name, *self.forgotten[name])
                self.read_again = name, self.imported_proofs[name]
                self.imported_proofs[name], self.errors[:] = light, errors
            p = self.read_again[1][next(i for i, q in enumerate(self.imported_proofs[name]) if q is p)]
        return [g for g in (getattr(p, 'lhs', None), getattr(p, 'rhs', None)) if g is not None]

    def shorten(self, path: str) -> dict[str, tuple[str, Piece]]:
        """Give the kernel the tree of this file without the steps of its proofs, which are returned."""
        when = os.path.getmtime(path)
        if path not in proofs_of or proofs_of[path][0] != when:
            left_out: dict[str, Piece] = {}
            mark = text_hash(path)
            if mark in trees:
                tree, left_out = trees[mark]
                kparser.parse_cache[path] = when, tree
            else:
                with open(path) as f:
                    text, left_out = without_proofs(f.read())
                try:
                    kparser.parse_cache[path] = when, kparser.GRAMMAR.parse(text)
                    if len(trees) >= 2 * MANY:
                        trees.clear()
                    trees[mark] = kparser.parse_cache[path][1], left_out
                except UnexpectedInput:                       # the kernel reads it whole, and says what is wrong
                    kparser.parse_cache.pop(path, None)
                    left_out = {}
            proofs_of[path] = when, left_out
        return {n: (path, text) for n, text in proofs_of[path][1].items() if n not in self.rules}

    def module_path(self, name: str) -> str:
        path, inside = super().module_path(name), os.path.join(self.home, module_filename(name.removeprefix(LIBRARY + '.'), ''))
        return path if os.path.exists(path) or not os.path.exists(inside) else inside

    # The kernel reports errors in imported files against the top file.
    def _file(self) -> str:
        return self.file_stack[-1]

    @v_args(meta=True)
    def import_statement(self, meta: Any, items: list[Any]) -> None:
        """The imports that a file begins with are given together if they were read before, also by another process."""
        first = self.beginning is None
        if first:
            self.beginning = Beginning(self._file())
        b = self.beginning
        assert b
        if b.file != self._file() or b.done >= len(b.names) or b.names[b.done] != items[0] or items[1] or any(items[2:]) or self.namespace:
            self.one_import(meta, items)
            return
        path = self.module_path(items[0])
        moved = b.kept(self) if first and self.only_imports and not self.errors and not self.tangled else None
        if moved is not None:
            assert b.all
            self.before, self.asked, _ = b.all
            self.before.give(self, moved)
        if b.new:
            size = len(self.parts)
            self.one_import(meta, items)
            b.parts.append(len(self.parts) > size)
        else:
            self.reading[items[0]] = path
            if b.parts[b.done]:
                self.add_part(ImportPart(meta.start_pos, meta.end_pos, meta.line, path))
        b.done += 1
        if b.new and b.done == len(b.names) and self.only_imports and self.before and not self.errors and not self.tangled:
            b.all = self.before, self.asked, b.parts

    def one_import(self, meta: Any, items: list[Any]) -> None:
        """An import before anything else but imports, here and in the files that import this one: as it was the last time, if the files are the same."""
        name = items[0]
        path = self.module_path(name)
        again = not items[1] and not self.namespace and not any(items[2:])
        if not again or self.tangled or self.errors or not name.startswith(LIBRARY + '.') or not self.only_imports:
            self.tangled = self.tangled or not again
            self.import_now(meta, items)
            self.reading[name] = path
            return
        if (os.path.realpath(path), '') in self.imported:
            self.tangled = self.tangled or path not in self.reading.values()      # a file that is being read imports itself
            self.reading[name] = path
            return
        asked = *self.asked, name
        for known in befores.get(asked, []):
            moved = known.again(self)
            if moved is not None and set(moved.values()).isdisjoint(self.file_stack):
                known.give(self, moved)
                self.before, self.asked = known, asked
                self.add_part(ImportPart(meta.start_pos, meta.end_pos, meta.line, path))
                return
        self.import_now(meta, items)
        self.reading[name], self.asked = path, asked
        self.only_imports = not self.errors and not self.tangled
        if self.only_imports:
            self.before = Before(self)
            befores[asked] = [*befores.pop(asked, []), self.before]
            forget(befores, lambda bs: sum(len(b.shared['rules']) for b in bs))

    def import_now(self, meta: Any, items: list[Any]) -> None:
        namespace = items[1] or ''
        # like Chyp, look from the folder of the file that is checked, whichever file has the import
        top, user = self.file_stack[0], self._file()
        path = self.module_path(items[0])
        full = (self.namespace + '.' + namespace).strip('.')
        key = (os.path.realpath(path), full)
        if key in self.imported:
            return
        self.imported.add(key)
        before = len(self.errors)
        self.file_stack.append(path)
        left_out = {}
        try:
            if not full and os.path.exists(path):
                left_out = self.shorten(path)
            super().import_statement(meta, items)
        finally:
            self.file_stack.pop()
            self.left_out |= left_out         # not before, or it would be taken for something that the files imported by this one leave out
        for i in range(before, len(self.errors)):
            f, line, msg = self.errors[i]
            if msg == f'File not found: {path}':
                known = os.path.exists(module_filename(f'{LIBRARY}.{items[0]}', top))
                self.errors[i] = (user, line, msg + (f' (did you mean {LIBRARY}.{items[0]}?)' if known else ''))
            elif f == top:
                self.errors[i] = (path, line, msg)

    # --- messages that say more than Chyp's
    def _named(self, name: str, meta: Any, before: int) -> None:
        """Behind "already defined", say where that was."""
        there = self.first.setdefault(name, (self._file(), meta.line))
        for i in range(before, len(self.errors)):
            f, line, msg = self.errors[i]
            if 'already defined' in msg and there != (self._file(), meta.line):
                self.errors[i] = (f, line, f'{msg.rstrip(".")}, in {there[0]}:{there[1]}. Files that import each other share their names, so take another one.')

    @v_args(meta=True)
    def seq(self, meta: Any, items: list[Any]) -> Any:
        before = len(self.errors)
        g = super().seq(meta, items)
        if len(self.errors) > before and all(items):
            left, right = len(items[0].outputs()), len(items[1].inputs())
            if left != right:
                f, line, _ = self.errors[-1]
                a, b = self._steps(meta)
                self.errors[-1] = (f, line, f'{left} {"wire comes" if left == 1 else "wires come"} out of {a}, and {b} takes {right}')
        return g

    def _steps(self, meta: Any) -> tuple[str, str]:
        """The two steps, as they are written, on both sides of the first `;` of a term."""
        if self._file() not in self.texts:
            with open(self._file()) as f:
                self.texts[self._file()] = f.read().split('\n')
        lines = self.texts[self._file()][meta.line - 1:meta.end_line]
        lines[-1] = lines[-1][:meta.end_column - 1]
        lines[0] = ' ' * (meta.column - 1) + lines[0][meta.column - 1:]
        text = '\n'.join(re.sub('#.*', '', line) for line in lines)
        steps, depth = [''], 0
        for c in text:
            depth += (c == '(') - (c == ')')
            if c == ';' and not depth:
                steps.append('')
            else:
                steps[-1] += c
        a, b = (' '.join(s.split()) for s in steps[:2])
        return tuple(f'`{s if len(s) <= 60 else s[:28] + " ... " + s[-28:]}`' for s in (a, b))  # type: ignore[return-value]

    @v_args(meta=True)
    def gen(self, meta: Any, items: list[Any]) -> None:
        before = len(self.errors)
        super().gen(meta, items)
        self._named(str(items[0]), meta, before)

    @v_args(meta=True)
    def let(self, meta: Any, items: list[Any]) -> None:
        before = len(self.errors)
        super().let(meta, items)
        self._named(str(items[0]), meta, before)

    @v_args(meta=True)
    def def_statement(self, meta: Any, items: list[Any]) -> None:
        before = len(self.errors)
        super().def_statement(meta, items)
        self._named(f'{items[0]}_def', meta, before)
        if items[1] is not None and items[0] not in self.defs:
            self.defs[items[0]] = items[1]
            self.where[items[0]] = (self._file(), meta.line)

    @v_args(meta=True)
    def rule(self, meta: Any, items: list[Any]) -> None:
        known, before = items[0] in self.rules, len(self.errors)
        super().rule(meta, items)
        self._named(str(items[0]), meta, before)
        if not known and items[0] in self.rules:
            self.stated.append(items[0])
            self.where[items[0]] = (self._file(), meta.line)

    @v_args(meta=True)
    def rewrite(self, meta: Any, items: list[Any]) -> None:
        super().rewrite(meta, items)
        if self.whole is not None:
            self.whole.append((items[1], items[2], items[-1][-1] if len(items) > 3 else None))
        if items[1] in self.rules:
            self.where.setdefault(items[1], (self._file(), meta.line))

    @v_args(meta=True)
    def theorem(self, meta: Any, items: list[Any]) -> None:
        name = items[0]
        if name in self.rules or name in self.theorems:       # Chyp takes it, but a report could not tell the two apart
            self.errors.append((self.file_name, meta.line, f"Rule '{name}' already defined."))
            return
        super().theorem(meta, items)
        self.where.setdefault(name, (self._file(), meta.line))
        if name in self.rule_sequence:
            self.theorems[name] = Rule(items[1][0], items[1][1], name)


def home(path: str) -> str:
    """The library that this file is in, such as lib/ for lib/x86/shift/instructions.chyp. For others, the folder of the file."""
    own = folder = os.path.dirname(path)
    while not os.path.exists(os.path.join(folder, 'run.chyp')):
        if folder in ('', os.path.dirname(folder)):
            return own
        folder = os.path.dirname(folder)
    return folder


def library(folder: str) -> str:
    """Where a program directory has its copies of the prelude. Before there was a folder for
    them, they were next to the programs."""
    lib = os.path.join(folder, LIBRARY)
    return folder if os.path.exists(os.path.join(folder, 'run.chyp')) and not os.path.isdir(lib) else lib


@dataclass
class Loaded:
    path: str
    state: ProgramState
    codes: dict[str, Any] = field(default_factory=dict)
    stays: dict[str, set[int]] = field(default_factory=dict)       # boxes that run although their result is erased
    errors: list[tuple[str, int, str]] = field(default_factory=list)

    @property
    def defs(self) -> dict[str, Graph]:
        return self.state.defs


class Sized:
    """Stands for the diagram of a definition where only the number of its inputs is asked for."""

    def __init__(self, count: int) -> None:
        self.count = count

    def inputs(self) -> range:
        return range(self.count)


class Kept(Loaded):
    """A file of byssus itself with what it takes to run its definitions, and without diagrams."""

    def __init__(self, path: str, codes: dict[str, Any], quotes: dict[str, Any], sizes: dict[str, int]) -> None:
        super().__init__(path, ProgramState(path), codes)
        self.state.defs = {n: Sized(k) for n, k in sizes.items()}     # type: ignore[misc]
        self.quotes = quotes


PIECE = 1_000_000          # characters


def pieces(text: str) -> Iterator[str]:
    """The tree of a long proof takes gigabytes, so read a long file in several goes, cut at
    empty lines between statements. Blanks in front keep every line and position the same."""
    start = 0
    while len(text) - start > PIECE:
        cut = text.find('\n\n', start + PIECE)
        while cut >= 0 and text[cut + 2:cut + 3].isspace():
            cut = text.find('\n\n', cut + 2)
        if cut < 0:
            break
        yield blank(text, start) + text[start:cut + 2]
        start = cut + 2
    yield blank(text, start) + text[start:]


def blank(text: str, end: int) -> str:
    lines = text.count('\n', 0, end)
    return ' ' * (end - lines) + '\n' * lines


@contextmanager
def seldom_collected() -> Iterator[None]:
    """Reading a proof makes millions of objects that are all still needed, and Python would look through them again and again."""
    old = gc.get_threshold()
    gc.set_threshold(max(old[0], 200_000), max(old[1], 50), max(old[2], 1000)) if old[0] else None
    try:
        yield
    finally:
        gc.set_threshold(*old)


def parse_file(path: str, namespace: str = '') -> ProgramState:
    st = ProgramState(path)
    st.namespace = namespace
    st.imported.add((os.path.realpath(path), ''))
    with open(path) as f:
        text = f.read()
    try:
        with seldom_collected():
            for piece in pieces(text):
                st.transform(kparser.GRAMMAR.parse(piece))
    except UnexpectedInput as e:
        st.errors.append((path, e.line, 'Parse error near: ' + e.get_context(text).splitlines()[0].strip()))
    except RecursionError:
        st.errors.append((path, 0, 'Nested too deeply to be read: too many parentheses or imports inside one another, or a table of many hundred numbers.'))
    st.parsed = True
    return st


def load(path: str, namespace: str = '') -> Loaded:
    """Parse a file and translate its definitions. Problems land in .errors."""
    st = parse_file(path, namespace)
    prog = Loaded(path, st, errors=list(st.errors))
    if not prog.errors:
        tr = Translator(prog)
        tr.run()
        if not prog.errors:
            tr.keep_running()
    if st.beginning:
        st.beginning.keep(st)
    return prog


@dataclass
class StepReport:
    name: str
    line: int
    ok: bool
    detail: str = ''


NO_STEPS = 'the proof has no steps yet: `byssus moves FILE NAME --to DIAGRAM` shows the rules that fit'


def check_proofs(st: ProgramState) -> list[StepReport]:
    """Run the chyp kernel over every proof stated in this file."""
    before = len(st.errors)
    checker.check(st)
    out: dict[tuple[str, int], StepReport] = {}
    theorem: Optional[StepReport] = None
    for p in st.parts:
        if theorem is not None and theorem.ok and not p.name and isinstance(p, ProofStepPart) and p.status != Part.VALID:
            theorem.ok, theorem.line = False, p.line
            theorem.detail = 'this step does not hold, or comes after the proof is finished'
        if isinstance(p, RewritePart) and p.name:
            r = out.setdefault((p.name, 0), StepReport(p.name, p.line, True))
            if p.status != Part.VALID and r.ok:
                r.ok, r.line = False, p.line
                r.detail = NO_STEPS if p.stub else f'step by {" ".join(p.tactic_args) or p.tactic} does not hold: delete it and what follows, and `byssus moves` shows the rules that fit there'
        elif isinstance(p, TheoremPart):
            ok = p.status == Part.VALID
            theorem = StepReport(p.name, p.line, ok, '' if ok else 'the proof is missing or incomplete')
            out[(p.name, 0)] = theorem
    extra = st.errors[before:]
    for _, line, msg in extra:
        for r in out.values():
            if not r.ok and r.line == line and r.detail != NO_STEPS:
                r.detail = msg
    return list(out.values())


RULE_NAME = re.compile(r'-?\s*([a-zA-Z_][\.a-zA-Z0-9_]*)')


def rule_in(said: object) -> str:
    """The name of the rule in an input of a tactic, as Chyp reads it, or ''. What comes after the name doesn't count, also a blank: `rule(f_g )` uses f_g."""
    m = RULE_NAME.match(str(said))
    return m[1] if m else ''


def taken(st: ProgramState, p: RewritePart | ApplyTacticPart) -> list[str]:
    """The rules that a step may use: those that it names, and for a `simp` without +nodefs each earlier one whose name ends in _def. Chyp takes it for a definition,
    also if it is a `rule` or a `rewrite`. Those that a `def` makes are true by what the word means, so they are left out where nobody names them."""
    names = [name for name in map(rule_in, p.tactic_args) if name]
    if p.tactic == 'simp' and '+nodefs' not in p.tactic_args:
        names += [n for n in chain(st.stated, st.imported_proofs) if n.endswith('_def') and st.rule_sequence.get(n, p.sequence) < p.sequence]
    return names


def named(st: ProgramState, parts: list[Part]) -> list[str]:
    return [name for p in parts if isinstance(p, (RewritePart, ApplyTacticPart)) for name in taken(st, p)]


def used_rules(st: ProgramState, known: Optional[dict[str, list[str]]] = None) -> tuple[set[str], list[str]]:
    """The rules that the proofs of this file rest on, also by way of rewrites in imported files,
    and which of them are such rewrites. `known` says what some of those name, so that their steps are not read."""
    known = known or {}
    seen: set[str] = set()
    todo = named(st, st.parts)
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo += known[name] if name in known else named(st, st.steps_of(name))
    return seen, [n for n in st.imported_proofs if n in seen and n not in known]


def check_imported(st: ProgramState, theorems: list[str]) -> list[StepReport]:
    """Run the chyp kernel over the proofs of these theorems of imported files."""
    steps = [p for n in theorems for p in st.steps_of(n) if n not in st.found]        # which may check them
    known = [r for n in theorems for r in st.found.get(n, [])]
    own, errors = st.parts, st.errors
    st.parts, st.errors = steps, []
    try:
        return known + check_proofs(st)
    finally:
        st.parts, st.errors = own, errors


def lighten(p: Part) -> None:
    """Forget the diagrams of a step that was checked: the library's proofs together would fill gigabytes. A `simp` that may open definitions keeps its two sides,
    since `check` asks which boxes it met."""
    if isinstance(p, ProofStepPart):
        p.proof_state = None
    if isinstance(p, RewritePart) and (p.tactic != 'simp' or '+nodefs' in p.tactic_args):
        p.lhs = p.rhs = None


BITS = {'band', 'bor', 'bxor', 'shl', 'shr', 'wrap', 'peek', 'poke'}

# ------------------------------------------------------------ names of generators

def constant(name: str) -> Optional[Any]:
    """The value a constant generator stands for, or None.

    n.5 and n.m5 are the integers 5 and -5, s.foo is a symbol, quote.f is the
    program f. A namespace added by `import ... as` may come before any of them.
    """
    parts = name.split('.')
    for i, p in enumerate(parts):
        rest = '.'.join(parts[i + 1:])
        if not rest:
            break
        if p == 'n':
            digits = rest[1:] if rest[0] == 'm' else rest
            if digits.isdigit():
                return -int(digits) if rest[0] == 'm' else int(digits)
        elif p == 's':
            return rest
        elif p == 'quote':
            target = '.'.join(parts[:i] + [rest])
            return Name(target)
    return None


def prim_name(name: str) -> Optional[str]:
    if constant(name) is not None:   # s.run is a symbol, not the operation
        return None
    base = name.rsplit('.', 1)[-1]
    return base if base in PRIMS else None


# ------------------------------------------------------------ diagram -> code data

Kinds = tuple[dict[str, int], set[str], set[str]]        # the ring of each definition by way of branches, the cyclic ones, and those by way of branches


def boxes(g: Graph, defs: Collection[str]) -> list[tuple[str, str, bool]]:
    """For each box its label, the program that it quotes if it does, and whether a `run` chooses that one with an `ite`."""
    chosen: set[int] = set()
    for e in g.edges():
        label = str(g.edge_data(e).value)
        if prim_name(label) == 'run' and label not in defs and (src := list(g.in_edges(g.source(e)[0]))) and prim_name(str(g.edge_data(src[0]).value)) == 'ite':
            for v in g.source(src[0])[1:]:
                chosen |= g.in_edges(v)
    labels = [(e, str(g.edge_data(e).value)) for e in g.edges()]
    return [(label, str(c.name) if isinstance(c := constant(label), Name) else '', e in chosen) for e, label in labels]


def kinds_of(defs: dict[str, Graph], every: Collection[str]) -> Kinds:
    """`every`: also the definitions that are not asked for, because none of these is in a ring with them."""
    plain: dict[str, set[str]] = {n: set() for n in defs}
    branch: dict[str, set[str]] = {n: set() for n in defs}
    for name, g in defs.items():
        for label, quoted, by_run in boxes(g, every):
            if label in defs:
                plain[name].add(label)
            elif quoted in defs:
                (branch if by_run else plain)[name].add(quoted)
    _, cyclic = components({n: plain[n] | branch[n] for n in defs})
    comp_branch, branch_cyclic = components(branch)
    return comp_branch, cyclic, branch_cyclic


class Alone:
    """What is known of the library that a program begins with, without looking at the program."""

    def __init__(self, defs: dict[str, Graph]) -> None:
        self.defs = defs
        st = ProgramState('')
        st.defs = defs
        prog = Loaded('', st)
        tr = Translator(prog)
        tr.run()
        self.kinds: Kinds = tr.comp_branch, tr.cyclic, tr.branch_cyclic
        self.codes, self.errors = dict(prog.codes), [msg for _, _, msg in prog.errors]
        self.top = max(tr.comp_branch.values(), default=0) + 1
        self.boxes = {label for g in defs.values() for box in boxes(g, defs) for label in box[:2]} - defs.keys()
        tr.keep_running()
        self.stays = {n: (es, prog.codes[n]) for n, es in prog.stays.items()}


def library_of(st: ProgramState) -> Optional[Alone]:
    """If the definitions of the library mean the same here as alone. They do not if the program gives a meaning to a box that they use and
    that had none, or if one was replaced."""
    if not st.before:
        return None
    known = st.before.shared['defs']
    if len(known) > len(st.defs) or any(st.defs.get(n) is not g for n, g in known.items()):
        return None
    if not st.before.alone:
        st.before.alone = inside(Alone, known)
    return None if any(n in st.before.alone.boxes for n in st.defs if n not in known) else st.before.alone


class Translator:
    """Turns each definition's diagram into a program over one input.

    Several inputs arrive as nested pairs (a . (b . c)), several outputs leave
    the same way. A box whose result is copied is computed once and kept in the
    environment; everything else nests. A result that is erased is not computed, unless
    what makes it is not known to end: see `keep_running`.
    """

    def __init__(self, prog: Loaded) -> None:
        self.prog = prog
        self.defs = prog.state.defs
        self.known: Optional[Alone] = None
        self.strangers = False         # whether a box without a definition counts as an operation
        self.no_errors = False         # whether every other box that has no meaning does too: to see whether something ends

    @classmethod
    def of(cls, defs: dict[str, Graph], strangers: bool = False) -> Translator:
        """For definitions that are not in a file."""
        st = ProgramState('')
        st.defs = defs
        tr = cls(Loaded('', st))
        tr.kinds()
        tr.strangers = strangers
        return tr

    def error(self, where: str, msg: str) -> None:
        f, line = self.prog.state.where.get(where, (self.prog.path, 0))
        self.prog.errors.append((f, line, f'{where}: {msg}'))

    def run(self) -> None:
        self.kinds()
        if self.known:
            self.prog.codes.update(self.known.codes)
            for msg in self.known.errors:
                self.error(*msg.split(': ', 1))
        for name, g in self.defs.items():
            if self.known and name in self.known.defs:
                continue
            try:
                self.prog.codes[name] = self.translate(name, g)
            except ProgramError as e:
                self.error(name, str(e))

    def keep_running(self) -> None:
        """Erasing the result of a program that never ends is not the same as leaving the program out."""
        from .ends import not_to_be_left_out, throws_away
        if self.known and not any(throws_away(self.defs, g) for n, g in self.defs.items() if n not in self.known.defs):
            self.prog.stays = {n: set(es) for n, (es, _) in self.known.stays.items()}
            self.prog.codes.update({n: code for n, (_, code) in self.known.stays.items()})
            return
        self.prog.stays = not_to_be_left_out(self, self.prog.codes)[0]
        for name in self.prog.stays:
            self.prog.codes[name] = self.translate(name, self.defs[name], self.prog.stays[name])

    # --- which calls can recur
    def kinds(self) -> None:
        known = library_of(self.prog.state) if self.defs is self.prog.state.defs else None
        if known:
            comp, cyclic, branch_cyclic = kinds_of({n: g for n, g in self.defs.items() if n not in known.defs}, self.defs)
            self.comp_branch = {**known.kinds[0], **{n: r + known.top for n, r in comp.items()}}
            self.cyclic, self.branch_cyclic = known.kinds[1] | cyclic, known.kinds[2] | branch_cyclic
        else:
            self.comp_branch, self.cyclic, self.branch_cyclic = kinds_of(self.defs, self.defs)
        self.known = known

    def call(self, caller: str, target: str, is_branch: bool = False) -> Any:
        if is_branch:
            rec = (self.comp_branch.get(caller) == self.comp_branch.get(target) and caller in self.branch_cyclic)
        else:
            rec = target in self.cyclic
        return ('mcall' if rec else 'call', Name(target))

    def quoted(self, target: str) -> Any:
        return ('mcall' if target in self.cyclic else 'call', Name(target))

    def quote_target(self, caller: str, c: Name) -> str:
        if c.name not in self.defs:
            raise ProgramError(f'quote.{c.name} quotes {c.name}, which has no definition')
        t = self.defs[c.name]
        if len(t.outputs()) != 1 or not t.inputs():
            raise ProgramError(f'quote.{c.name}: only definitions with one output can be quoted (several inputs arrive as pairs)')
        return c.name

    # --- one definition
    def translate(self, name: str, g: Graph, stays: Collection[int] = ()) -> Any:
        """See coding.py. `stays` has the boxes that have to run although nobody uses their results."""
        boxes = []
        for e in topological(g):
            made, target = self.meaning(name, str(g.edge_data(e).value), g, e), g.target(e)
            boxes.append((made, (as_list(g.source(e)), (as_list(target), int(e in stays)))))
        return code(as_list(boxes), as_list(g.inputs()), as_list(g.outputs()))

    def meaning(self, name: str, label: str, g: Graph, e: int) -> tuple[str, Any]:
        if not self.no_errors:
            return self.known_meaning(name, label, g, e)
        try:
            return self.known_meaning(name, label, g, e)
        except ProgramError:
            unknown = constant(label) is None and prim_name(label) is None       # what follow.py calls strange: a program that it gives is taken to end
            return ('strange', 'strange' if unknown else label) if g.target(e) else ('del', 0)

    def known_meaning(self, name: str, label: str, g: Graph, e: int) -> tuple[str, Any]:
        """What a box in the definition `name` is, as coding.py wants it."""
        size = len(g.source(e)), len(g.target(e))
        if label in self.defs:
            return 'call', self.call(name, label)
        c = constant(label)
        if c is not None:
            if size != (0, 1):
                raise ProgramError(f'the constant {label} must have type 0 -> 1')
            if isinstance(c, Name):
                return 'quoted', (self.quoted(self.quote_target(name, c)), self.call(name, c.name, is_branch=True))
            return 'const', c
        p = prim_name(label)
        if p is None and self.strangers and size[1]:
            return 'strange', label
        if p is None:
            raise ProgramError(f'{label} has no definition, so it cannot run'
                               ' (add a def, or use n.<number>, s.<symbol> or quote.<definition>)')
        if size != PRIMS[p]:
            raise ProgramError(f'{label} must have type {PRIMS[p][0]} -> {PRIMS[p][1]}')
        return (p, 0) if p in ('copy', 'del') else ('prim', p)


def erased(g: Graph) -> list[int]:
    """The boxes that no output needs."""
    need, out = set(g.outputs()), []
    for e in reversed(topological(g)):
        if any(v in need for v in g.target(e)):
            need |= set(g.source(e))
        else:
            out.append(e)
    return out


def topological(g: Graph) -> list[int]:
    order = drawing_order([(e, (list(g.source(e)), list(g.target(e)))) for e in g.edges()], list(g.inputs()))
    if not order and g.num_edges():
        raise ProgramError('the diagram has a cycle')
    return order


@backed('prelude/compiler/drawing.chyp', 'drawing.order', (lambda v: v, items))
def drawing_order(boxes: list[tuple[int, tuple[list[int], list[int]]]], wires: list[int]) -> list[int]:
    """Every box after those that make its inputs, or nothing if there is a cycle. A box is (name, (inputs, outputs))."""
    done = set(wires)
    out = []
    while boxes:
        ready = [b for b in boxes if done.issuperset(b[1][0])]
        if not ready:
            return []
        for name, (_, made) in ready:
            out.append(name)
            done.update(made)
        taken = {name for name, _ in ready}
        boxes = [b for b in boxes if b[0] not in taken]
    return out


def components(graph: dict[str, set[str]]) -> tuple[dict[str, int], set[str]]:
    """A number for every node, the same for those that can reach each other, and the nodes that lie on a cycle."""
    number = {n: i for i, n in enumerate(graph)}
    found = rings([(i, sorted(number[m] for m in graph[n])) for n, i in number.items()])
    return {n: r for n, (r, _) in zip(graph, found)}, {n for n, (_, back) in zip(graph, found) if back}


@backed('prelude/compiler/rings.chyp', 'rings.all', (lambda v: v, items))
def rings(calls: list[tuple[int, list[int]]]) -> list[tuple[int, int]]:
    """For every (name, names it calls): its ring, and 1 if it can come back to itself. Names in one ring reach each other."""
    called, callers = dict(calls), {n: [] for n, _ in calls}  # type: tuple[dict[int, list[int]], dict[int, list[int]]]
    for n, names in calls:
        for m in names:
            callers[m].append(n)
    done, seen = [], set()                      # a name is done when all it calls are
    left = [(n, False) for n, _ in reversed(calls)]
    while left:
        n, leave = left.pop()
        if leave:
            done.append(n)
        elif n not in seen:
            seen.add(n)
            left += [(n, True), *((m, False) for m in called[n])]
    ring: dict[int, int] = {}
    todo = [(n, n) for n in done]
    while todo:
        n, start = todo.pop()
        if n not in ring:
            ring[n] = start + 1
            todo += [(m, start) for m in callers[n]]
    return [(ring[n], int(any(ring[m] == ring[n] for m in names))) for n, names in calls]


