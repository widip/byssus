"""Mutation testing: break a chyp file on purpose, one small change at a time, and see whether its tests notice.

A change that no test notices is either a gap in the tests or means the same as before. To help
tell which, the definitions that it touches are run on sample inputs, before and after.
"""
from __future__ import annotations

import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from queue import Queue
from typing import Any, Callable, Iterator, Optional

from lark import Tree

from .check import TooSlow, outcome, quick, samples, try_rule, within
from .files import Problem, loaded
from .kernel import parser
from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .kernel.state import State
from .loader import LIBRARY, Loaded, constant, home, load
from .runtime import Runtime, RunError, deeply
from .values import Name, show_inputs, show_value

# words in the name of a box, and what to put there if that is a box too
OTHER = {'fst': 'snd', 'snd': 'fst', 'add': 'sub', 'sub': 'add', 'mul': 'add', 'div': 'mod', 'mod': 'div', 'rem': 'div',
         'eq': 'lt', 'lt': 'eq', 'band': 'bor', 'bor': 'band', 'bxor': 'bor', 'and': 'or', 'or': 'and', 'xor': 'or',
         'shl': 'shr', 'shr': 'shl', 'sar': 'shr', 'addq': 'subq', 'subq': 'addq', 'imulq': 'addq', 'andq': 'orq',
         'orq': 'andq', 'xorq': 'orq', 'shlq': 'shrq', 'shrq': 'shlq', 'sarq': 'shrq', 'first': 'second', 'second': 'first'}
KEEP = {'copy', 'del'}        # another box in their place does not fit
SAMPLES = 400
MEMORY = 4                    # GB for each test run
CAUGHT, SLOW, SURVIVED = 'caught', 'too slow', 'survived'


@dataclass
class Mutant:
    where: str                # the def, let or rule
    line: int
    start: int
    end: int
    old: str
    new: str
    text: str                 # the whole file, with the change
    changed: str              # and only the statement
    result: str = ''
    by: str = ''              # the test command that noticed
    differs: str = ''         # an input on which a definition gives something else

    def __str__(self) -> str:
        return f'{self.line}: {self.where}: {self.old} -> {self.new}'


# ------------------------------------------------------------ the changes

def places(tree: Tree) -> Iterator[tuple[str, Tree, Tree]]:
    """(name, statement, part of its diagram) for each box and swap in a def, let or rule."""
    for st in tree.children:
        if isinstance(st, Tree) and st.data in ('def_statement', 'let', 'rule'):
            for t in sorted(st.find_pred(lambda t: t.data in ('term_ref', 'perm')), key=lambda t: t.meta.start_pos):
                yield str(st.children[0].children[0]), st, t


def shape(g: Graph) -> tuple[int, int]:
    return len(g.inputs()), len(g.outputs())


def alternative(name: str, graphs: dict[str, Graph], used: list[str]) -> Optional[str]:
    """What to write in place of a box, so that the diagram still fits together."""
    if name in KEEP or name not in graphs:
        return None
    ins, outs = shape(graphs[name])
    value = constant(name)
    if isinstance(value, int):
        return f'n.{value + 1}' if value >= -1 else f'n.m{-value - 1}'
    if value is not None:                      # another symbol or program that this file uses, with a similar name
        others = [u for u in used if u != name and constant(u) is not None and not isinstance(constant(u), int)
                  and u.split('.')[0] == name.split('.')[0]]
        return max(others, key=lambda u: len(os.path.commonprefix([u, name])), default=None)
    if name == 'ite':
        return '(id * sw ; ite)'
    for m in re.finditer(r'[a-z]+', name):
        if m[0] in OTHER:
            other = name[:m.start()] + OTHER[m[0]] + name[m.end():]
            if other in graphs and shape(graphs[other]) == (ins, outs):
                return other
    if (ins, outs) == (1, 1):
        return 'id'
    if ins > 1:
        return f'(sw{" * id" * (ins - 2)} ; {name})'
    return None


def crossed(text: str) -> str:
    """A swap without its first crossing."""
    m = re.search(r'\[([\d\s,]+)\]\s*$', text)
    if not m:
        return '(id * id)'
    order = [n.strip() for n in m[1].split(',')]
    order[0], order[1] = order[1], order[0]
    return f'{text[:m.start()]}[{", ".join(order)}]'


def mutants(path: str, only: Optional[list[str]] = None) -> list[Mutant]:
    prog = loaded(path)
    with open(path) as f:
        text = f.read()
    graphs = prog.state.graphs
    found = list(places(parser.GRAMMAR.parse(text)))
    used = list(dict.fromkeys(str(t.children[0]) for _, _, t in found if t.data == 'term_ref'))
    out = []
    for name, st, t in found:
        if only and name not in only:
            continue
        a, b = t.meta.start_pos, t.meta.end_pos
        old = text[a:b]
        new = crossed(old) if t.data == 'perm' else alternative(old, graphs, used)
        if new is None or new == old:
            continue
        # a constant must be declared before it is used. On the same line, so that lines keep their numbers
        s = st.meta.start_pos
        gen = f'gen {new} : 0 -> 1 ' if constant(new) is not None else ''
        changed = text[s:a] + new + text[b:st.meta.end_pos]
        out.append(Mutant(name, t.meta.line, a, b, old, new, text[:s] + gen + changed + text[st.meta.end_pos:], gen + changed))
    if only:
        missing = set(only) - {n for n, _, _ in found}
        if missing:
            raise Problem(f'no def, let or rule in {path} is called {", ".join(sorted(missing))}')
    return out


# ------------------------------------------------------------ what a change does

def same_graph(a: Graph, b: Graph) -> bool:
    return shape(a) == shape(b) and find_iso(a, b) is not None


class Judge:
    """Compares a changed file with the original, without any tests."""

    def __init__(self, path: str) -> None:
        self.path = path
        self.prog = loaded(path)
        self.rt = Runtime(self.prog)
        self.known: dict[str, bool] = {}
        known = [constant(n) for n in self.prog.state.graphs]
        self.values = [self.rt.quotes.get(v.name, 0) if isinstance(v, Name) else v for v in known if v is not None] + [0, 1, 2, 5, -3]

    def load(self, m: Mutant) -> Loaded:
        folder = os.path.dirname(self.path)
        fd, path = tempfile.mkstemp('.chyp', '.byssus_', folder)
        try:
            with os.fdopen(fd, 'w') as f:
                f.write(m.text)
            prog: Loaded = deeply(lambda: load(path))
            return prog
        finally:
            os.remove(path)

    def different(self, m: Mutant) -> bool:
        """Whether the statement still fits together, and does not obviously mean the same:
        the same diagram, or two inputs crossed that may change places."""
        old = self.prog.state
        st = State()
        st.graphs = {n: g for n, g in old.graphs.items() if n != m.where or m.where + '_def' in old.rules}
        st.transform(parser.GRAMMAR.parse(m.changed))
        if st.errors:
            return False
        if m.new.startswith('(sw') and self.symmetric(m.old, m.new):
            return False
        if m.where in old.rules or m.where + '_def' in old.rules:
            name = m.where if m.where in st.rules else m.where + '_def'
            return not (same_graph(old.rules[name].lhs, st.rules[name].lhs) and same_graph(old.rules[name].rhs, st.rules[name].rhs))
        return not same_graph(old.graphs[m.where], st.graphs[m.where])

    def symmetric(self, old: str, new: str) -> bool:
        key = f'{old} = {new}'
        if key not in self.known:
            st = State()
            st.graphs = self.prog.state.graphs
            st.transform(parser.GRAMMAR.parse(f'rule r : {key}'))
            self.known[key] = try_rule(self.prog, self.rt, st.rules['r'], SAMPLES)[0] == 'held'
        return self.known[key]

    def example(self, m: Mutant) -> str:
        """An input for which a definition gives something else than before, or a rule does not hold, if one is found."""
        new = self.load(m)
        rt = Runtime(new)
        if m.where in new.state.rules:
            verdict, detail = quick(lambda: try_rule(new, rt, new.state.rules[m.where], SAMPLES))
            return f'{m.where} is false: {detail}' if verdict == 'false' else ''
        changed = [n for n, g in new.defs.items() if n in self.prog.defs and not same_graph(self.prog.defs[n], g)]
        return next(filter(None, (self.show(n, rt) for n in changed)), '')

    def value(self, rng: random.Random, depth: int) -> Any:
        if depth and rng.random() < .6:
            return self.value(rng, depth - 1), self.value(rng, depth - 1)
        return rng.choice(self.values)

    def show(self, name: str, new: Runtime) -> str:
        if name not in self.rt.quotes or name not in new.quotes:
            return ''
        rng, code = random.Random(0), self.rt.quotes[name]
        n = len(self.prog.defs[name].inputs())
        until = time.time() + 5
        for _ in range(SAMPLES if n else 1):
            if time.time() > until:
                break
            args = [self.value(rng, rng.randrange(5)) if rng.random() < .5 else next(samples(rng, 1)) for _ in range(n)]
            x: Any = args[-1] if args else 0
            for a in reversed(args[:-1]):
                x = (a, x)
            try:
                a, b = quick(lambda: within(.5, lambda: (outcome(self.rt, code, x), outcome(new, code, x))))
            except (TooSlow, RecursionError, RunError, MemoryError):
                continue
            if a != b:
                given = f'{show_inputs(args, 80)} ; {name}' if args else name
                return f'{given} gives {show_value(b, 80)}, not {show_value(a, 80)}'
        return ''


# ------------------------------------------------------------ running the tests

def run(command: str, folder: str, seconds: Optional[float]) -> tuple[Optional[int], float, str]:
    """Exit status (None: stopped after so many seconds), time, and the end of the output."""
    start = time.time()
    env = {**os.environ, 'PATH': os.path.dirname(sys.executable) + os.pathsep + os.environ.get('PATH', ''),
           'TMPDIR': os.path.join(folder, '.tmp'), 'PYTHONDONTWRITEBYTECODE': '1'}
    os.makedirs(env['TMPDIR'], exist_ok=True)
    p = subprocess.Popen(['/bin/sh', '-c', f'ulimit -v {MEMORY << 20}; {command}'], cwd=folder, env=env, text=True, errors='replace',
                         stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    status: Optional[int] = None
    try:
        out, _ = p.communicate(timeout=seconds)
        status = p.returncode
    except subprocess.TimeoutExpired:
        out = ''
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)         # also what the tests started and left
        except ProcessLookupError:
            pass
        p.wait()
        shutil.rmtree(env['TMPDIR'], ignore_errors=True)
    return status, time.time() - start, out[-2000:]


def try_mutants(path: str, todo: list[Mutant], folder: str, commands: list[str], jobs: int, done: Callable[[Mutant], None]) -> None:
    """Run the commands, in this order, on a copy of the folder for each change, until one fails."""
    inside = os.path.relpath(os.path.realpath(path), os.path.realpath(folder))
    if inside.startswith('..'):
        raise Problem(f'{path} is not in {folder}')
    with tempfile.TemporaryDirectory(prefix='byssus_mutate_') as tmp:
        copies: Queue[str] = Queue()
        for i in range(jobs):
            to = os.path.join(tmp, str(i))
            shutil.copytree(folder, to, ignore=shutil.ignore_patterns('.*', '__pycache__'), symlinks=True)
            copies.put(to)
        limits = []
        for c in commands:
            status, took, out = run(c, os.path.join(tmp, '0'), None)
            if status != 0:
                raise Problem(f'`{c}` already fails without any change:\n{out}')
            limits.append(10 + 4 * took)

        def one(m: Mutant) -> None:
            at = copies.get()
            try:
                target = os.path.join(at, inside)
                with open(target) as f:
                    before = f.read()
                try:
                    with open(target, 'w') as f:
                        f.write(m.text)
                    m.result = SURVIVED
                    for c, limit in zip(commands, limits):
                        status, _, _ = run(c, at, limit)
                        if status != 0:
                            m.result, m.by = (SLOW if status is None else CAUGHT), c
                            break
                finally:
                    with open(target, 'w') as f:
                        f.write(before)
            finally:
                copies.put(at)
            done(m)
        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(one, todo))


def program_folder(path: str) -> str:
    """The folder with the programs: the one above, for a file in lib/."""
    folder = home(os.path.abspath(path))
    return os.path.dirname(folder) if os.path.basename(folder) == LIBRARY else folder
