"""Read a chyp file and translate its definitions to program bodies (code data)."""
from __future__ import annotations

import gc
import os
import re
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Any, Collection, Iterator, Optional

from lark import UnexpectedInput, v_args

from .backed import backed, items
from .kernel import parser as kparser
from .kernel.graph import Graph
from .kernel.parts import ApplyTacticPart, Part, ProofQedPart, ProofStartPart, ProofStepPart, RewritePart, TheoremPart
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
proofs_of: dict[str, tuple[float, dict[str, str]]] = {}      # imported file -> when it was written, and its proofs that were left out


def without_proofs(text: str) -> tuple[str, dict[str, str]]:
    """The text with only the last step of each `rewrite`, since that is what the rule says, and the whole text of those that got shorter.
    Everything stays in its line and column."""
    out, left_out, at = [], {}, 0
    for piece in STATEMENT.split(text):
        name = PROOF.match(piece)
        if name:
            plain = re.sub('#.*', lambda m: ' ' * len(m[0]), piece)
            first, last = plain.find('='), plain.rfind('=')
            if first < last and not re.search('<=|~>|==', plain):
                left_out[name[1]] = blank(text, at) + piece
                piece = piece[:first] + re.sub(r'\S', ' ', piece[first:last]) + piece[last:]
        out.append(piece)
        at += len(piece)
    return ''.join(out), left_out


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
        self.left_out: dict[str, tuple[str, str]] = {}        # a `rewrite` of an imported file whose steps were not read -> file, text
        self.proving = ''                 # the one that is being read
        self.file_stack = [file_name]
        self.home = home(file_name)

    def add_part(self, p: Part) -> None:
        """The kernel only keeps the parts of the top file. Proofs in imported files are kept on the side."""
        super().add_part(p)
        if isinstance(p, (RewritePart, ApplyTacticPart)):
            for a in map(str, p.tactic_args):
                name = a.strip().removeprefix('-')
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
            path, text = self.left_out.pop(name)
            self.imported_proofs[name] = []
            before, self.import_depth = len(self.errors), self.import_depth + 1
            self.file_stack.append(path)
            try:
                self.transform(kparser.GRAMMAR.parse(text))
            except UnexpectedInput as e:
                self.errors.append((path, e.line, f'Parse error in the proof of {name}'))
            finally:
                self.file_stack.pop()
                self.import_depth -= 1
            again = f"Rule '{name}' already defined"          # it is: this only adds the steps
            self.errors[before:] = [(path, line, msg) for _, line, msg in self.errors[before:] if not msg.startswith(again)]
        return self.imported_proofs.get(name, [])

    def shorten(self, path: str) -> None:
        """Give the kernel the tree of this file without the steps of its proofs."""
        when = os.path.getmtime(path)
        if path not in proofs_of or proofs_of[path][0] != when:
            with open(path) as f:
                text, left_out = without_proofs(f.read())
            try:
                kparser.parse_cache[path] = when, kparser.GRAMMAR.parse(text)
            except UnexpectedInput:                           # the kernel reads it whole, and says what is wrong
                kparser.parse_cache.pop(path, None)
                left_out = {}
            proofs_of[path] = when, left_out
        self.left_out |= {n: (path, text) for n, text in proofs_of[path][1].items() if n not in self.rules}

    def module_path(self, name: str) -> str:
        path, inside = super().module_path(name), os.path.join(self.home, module_filename(name.removeprefix(LIBRARY + '.'), ''))
        return path if os.path.exists(path) or not os.path.exists(inside) else inside

    # The kernel reports errors in imported files against the top file.
    def _file(self) -> str:
        return self.file_stack[-1]

    @v_args(meta=True)
    def import_statement(self, meta: Any, items: list[Any]) -> None:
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
        try:
            if not full and os.path.exists(path):
                self.shorten(path)
            super().import_statement(meta, items)
        finally:
            self.file_stack.pop()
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
        st.errors.append((path, 0, 'Too deeply nested, or a cyclic import.'))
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
    return prog


@dataclass
class StepReport:
    name: str
    line: int
    ok: bool
    detail: str = ''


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
                r.detail = 'no proof steps' if p.stub else f'step by {" ".join(p.tactic_args) or p.tactic} does not hold'
        elif isinstance(p, TheoremPart):
            ok = p.status == Part.VALID
            theorem = StepReport(p.name, p.line, ok, '' if ok else 'the proof is missing or incomplete')
            out[(p.name, 0)] = theorem
    extra = st.errors[before:]
    for _, line, msg in extra:
        for r in out.values():
            if not r.ok and r.line == line:
                r.detail = msg
    return list(out.values())


def used_rules(st: ProgramState) -> tuple[set[str], list[str]]:
    """The rules that the proofs of this file rest on, also by way of rewrites in imported files,
    and which of them are such rewrites."""
    def named(parts: list[Part]) -> list[str]:
        return [a.removeprefix('-') for p in parts if isinstance(p, (RewritePart, ApplyTacticPart)) for a in map(str, p.tactic_args)]
    seen: set[str] = set()
    todo = named(st.parts)
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo += named(st.steps_of(name))
    return seen, [n for n in st.imported_proofs if n in seen]


def check_imported(st: ProgramState, theorems: list[str]) -> list[StepReport]:
    """Run the chyp kernel over the proofs of these theorems of imported files."""
    own, errors = st.parts, st.errors
    st.parts, st.errors = [p for n in theorems for p in st.steps_of(n)], []
    try:
        return check_proofs(st)
    finally:
        st.parts, st.errors = own, errors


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

ID = ('id', 0)


def seq(f: Any, g: Any) -> Any:
    if f == ID:
        return g
    if g == ID:
        return f
    return ('seq', (f, g))


def fork(f: Any, g: Any) -> Any:
    return ('fork', (f, g))


def op(name: str) -> Any:
    return ('op', name)


FST, SND = op('fst'), op('snd')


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
        self.strangers = False         # whether a box without a definition counts as an operation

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
        for name, g in self.defs.items():
            try:
                self.prog.codes[name] = self.translate(name, g)
            except ProgramError as e:
                self.error(name, str(e))

    def keep_running(self) -> None:
        """Erasing the result of a program that never ends is not the same as leaving the program out."""
        from .ends import not_to_be_left_out
        self.prog.stays = not_to_be_left_out(self, self.prog.codes)[0]
        for name in self.prog.stays:
            self.prog.codes[name] = self.translate(name, self.defs[name], self.prog.stays[name])

    # --- which calls can recur
    def kinds(self) -> None:
        plain: dict[str, set[str]] = {n: set() for n in self.defs}
        branch: dict[str, set[str]] = {n: set() for n in self.defs}
        for name, g in self.defs.items():
            branches = set()
            for e in g.edges():
                if self.is_run_of_ite(g, e):
                    ite = next(iter(g.in_edges(g.source(e)[0])))
                    for v in g.source(ite)[1:]:
                        for q in g.in_edges(v):
                            if isinstance(constant(str(g.edge_data(q).value)), Name):
                                branches.add(q)
            for e in g.edges():
                label = str(g.edge_data(e).value)
                if label in self.defs:
                    plain[name].add(label)
                    continue
                c = constant(label)
                if isinstance(c, Name) and c.name in self.defs:
                    (branch if e in branches else plain)[name].add(c.name)
        both = {n: plain[n] | branch[n] for n in self.defs}
        _, self.cyclic = components(both)
        self.comp_branch, self.branch_cyclic = components(branch)

    def call(self, caller: str, target: str, is_branch: bool = False) -> Any:
        if is_branch:
            rec = (self.comp_branch[caller] == self.comp_branch[target] and caller in self.branch_cyclic)
        else:
            rec = target in self.cyclic
        return ('mcall' if rec else 'call', Name(target))

    def quoted(self, target: str) -> Any:
        return ('mcall' if target in self.cyclic else 'call', Name(target))

    def is_run_of_ite(self, g: Graph, e: int) -> bool:
        if prim_name(str(g.edge_data(e).value)) != 'run' or str(g.edge_data(e).value) in self.defs:
            return False
        src = list(g.in_edges(g.source(e)[0]))
        return bool(src) and prim_name(str(g.edge_data(src[0]).value)) == 'ite'

    def quote_target(self, caller: str, c: Name) -> str:
        if c.name not in self.defs:
            raise ProgramError(f'quote.{c.name} quotes {c.name}, which has no definition')
        t = self.defs[c.name]
        if len(t.outputs()) != 1 or not t.inputs():
            raise ProgramError(f'quote.{c.name}: only definitions with one output can be quoted (several inputs arrive as pairs)')
        return c.name

    # --- one definition
    def translate(self, name: str, g: Graph, stays: Collection[int] = ()) -> Any:
        ins, outs = list(g.inputs()), list(g.outputs())
        val: dict[int, Any] = {}
        for i, v in enumerate(ins):
            val[v] = ('in', i)
        lets: list[Any] = []
        run: list[Any] = []            # what is worked out although nobody uses it

        def cheap(x: Any) -> bool:
            return x[0] in ('in', 'let', 'const') or (x[0] == 'prim' and x[1] in ('fst', 'snd') and cheap(x[2][0]))

        def share(x: Any) -> Any:
            if cheap(x):
                return x
            lets.append(x)
            return ('let', len(lets) - 1)

        for e in topological(g):
            label = str(g.edge_data(e).value)
            src = [val[v] for v in g.source(e)]
            tgt = list(g.target(e))
            if label in self.defs:
                res = ('call', self.call(name, label), src)
                if len(tgt) == 1:
                    val[tgt[0]] = share(res) if e in stays else res
                    run += [val[tgt[0]]] if e in stays else []
                elif tgt:
                    base = share(res)
                    if e in stays:
                        run.append(base)
                    for i, v in enumerate(tgt):
                        r = base
                        for _ in range(i):
                            r = ('prim', 'snd', [r])
                        val[v] = ('prim', 'fst', [r]) if i < len(tgt) - 1 else r
                continue
            c = constant(label)
            if c is not None:
                if len(src) or len(tgt) != 1:
                    raise ProgramError(f'the constant {label} must have type 0 -> 1')
                val[tgt[0]] = ('const', self.quoted(self.quote_target(name, c)) if isinstance(c, Name) else c)
                continue
            p = prim_name(label)
            if p is None and self.strangers and tgt:
                val.update(dict.fromkeys(tgt, share(('prim', label, src))))
                continue
            if p is None:
                raise ProgramError(f'{label} has no definition, so it cannot run'
                                   ' (add a def, or use n.<number>, s.<symbol> or quote.<definition>)')
            if (len(src), len(tgt)) != PRIMS[p]:
                raise ProgramError(f'{label} must have type {PRIMS[p][0]} -> {PRIMS[p][1]}')
            if p == 'copy':
                x = share(src[0])
                val[tgt[0]] = val[tgt[1]] = x
            elif p == 'del':
                pass
            elif p == 'run' and src[0][0] == 'prim' and src[0][1] == 'ite':
                test, a, b = src[0][2]
                val[tgt[0]] = ('if', test, a, b, share(src[1]))
            else:
                val[tgt[0]] = ('prim', p, src)
            if e in stays:
                val[tgt[0]] = share(val[tgt[0]])
                run.append(val[tgt[0]])

        # drop bindings nobody uses
        results = [val[v] for v in outs]
        used: set[int] = set()

        def visit(x: Any) -> None:
            if x[0] == 'let':
                if x[1] not in used:
                    used.add(x[1])
                    visit(lets[x[1]])
            elif x[0] in ('prim', 'call'):
                for y in x[2]:
                    visit(y)
            elif x[0] == 'if':
                for y in x[1:]:
                    visit(y)

        for r in [*run, *results]:
            visit(r)
        order = [i for i in range(len(lets)) if i in used]
        slot = {i: k for k, i in enumerate(order)}

        def path(steps: list[Any]) -> Any:
            c = ID
            for s in steps:
                c = seq(c, s)
            return c

        def tuple_of(items: list[Any]) -> Any:
            if not items:
                return ('const', 0)
            c = items[-1]
            for i in reversed(items[:-1]):
                c = fork(i, c)
            return c

        def render(x: Any, depth: int) -> Any:
            if x[0] == 'in':
                steps = [FST] * depth + [SND] * x[1] + ([FST] if x[1] < len(ins) - 1 else [])
                return path(steps)
            if x[0] == 'let':
                return path([FST] * (depth - 1 - slot[x[1]]) + [SND])
            if x[0] == 'const':
                return x
            if x[0] == 'prim':
                args = [render(a, depth) for a in x[2]]
                if x[1] == 'cons':
                    return fork(args[0], args[1])
                return seq(tuple_of(args), op(x[1]))
            if x[0] == 'call':
                return seq(tuple_of([render(a, depth) for a in x[2]]), x[1])
            _, test, a, b, arg = x
            arg_c = render(arg, depth)

            def side(f: Any) -> Any:
                if f[0] == 'const' and isinstance(f[1], tuple) and isinstance(f[1][1], Name):
                    return seq(arg_c, self.call(name, f[1][1].name, is_branch=True))
                return seq(fork(render(f, depth), arg_c), op('run'))
            return ('if', (render(test, depth), (side(a), side(b))))

        code = tuple_of([render(r, len(order)) for r in results])
        for k in reversed(range(len(order))):
            code = seq(fork(ID, render(lets[order[k]], k)), code)
        return code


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


