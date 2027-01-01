"""Before a release is compiled: the calls in it whose first inputs are written in the program are specialized to them.

The supercompiler of lib/turchin.chyp (`specialize --whole`) makes a program for each such call. Calls that reach the memory, the
system or a C library stay as they are: their defs say what `byssus run` gives, not what the machine will do."""
from __future__ import annotations

import itertools
import multiprocessing
import os
import random
import re
import time
from typing import Any

from .check import TooSlow, quick, samples, short_lists, within
from .diagram import Unsupported
from .export import Module, giving
from .files import Problem, loaded, ours
from .kernel.graph import Graph
from .loader import Loaded, components, constant
from .runtime import RunError, Runtime, Stopped, deeply
from .specialize import export, with_supercompiler
from .values import Name, show_inputs
from .x86.native import KEPT
from .x86.pieces import outside

MADE = '# Made by byssus compile --release.'
SECONDS = 10                     # for one call, once with --whole and, if that gives nothing, once without. After that it stays as it is
TIMES, SMALL = 2, 200            # how much larger than what it replaces a program may be, and how many boxes are always fine
LONGEST = 200                    # boxes of an answer that is known while compiling
TRIES = 200                      # inputs that both programs are run on
NOT_PURE = {'peek', 'poke', 'checked', 'stop', 'body', 'jit', *KEPT}
NOT_PURE_IN = ('x86.', 'heap.', 'jit.', 'array.', 'linux.', 'qemu.', 'native_')


def pure(box: str) -> bool:
    """Whether what the Python runtime does with this box is all there is to say about it."""
    return box not in NOT_PURE and not box.startswith(NOT_PURE_IN) and not outside(box)


def plain(name: str) -> str:
    return re.sub(r'\W', '_', name)


class Calls:
    """The definitions of a program, with what each one leads to."""

    def __init__(self, prog: Loaded) -> None:
        self.prog, self.rt = prog, Runtime(prog)
        self.leads = {n: {str(g.edge_data(e).value).removeprefix('quote.') for e in g.edges()} for n, g in prog.defs.items()}
        self.again = components({n: to & prog.defs.keys() for n, to in self.leads.items()})[1]

    def reached(self, name: str) -> set[str]:
        seen, todo = {name}, [name]
        while todo:
            new = self.leads.get(todo.pop(), set()) - seen
            seen |= new
            todo += new
        return seen

    def size(self, name: str) -> int:
        return sum(self.prog.defs[n].num_edges() for n in self.reached(name) & self.prog.defs.keys())

    def known(self, g: Graph, wire: int, met: set[str]) -> Any:
        """The value on a wire that only needs what is written in the diagram, as (value,), or None. `met` gets the programs in it."""
        for e in g.in_edges(wire):
            box = str(g.edge_data(e).value)
            if box == 'cons':
                parts = [self.known(g, v, met) for v in g.source(e)]
                return None if None in parts else ((parts[0][0], parts[1][0]),)
            value = constant(box)
            if isinstance(value, Name):
                if value.name not in self.rt.quotes:
                    return None
                met.add(value.name)
                return (self.rt.quotes[value.name],)
            return None if value is None else (value,)
        return None

    def found(self, folder: str, root: str = 'main') -> list[tuple[str, int, str, tuple[Any, ...], bool]]:
        """(definition, box in it, what it calls, what is known, whether that is all) for the calls in the files of this folder that can
        be specialized. The inputs of a box are (a . (b . c)), and what is known are the first parts of that, also inside the last input."""
        out = []
        for name in sorted(self.reached(root) & self.prog.defs.keys()):
            g = self.prog.defs[name]
            if not self.prog.state.where[name][0].startswith(folder + os.sep) or self.in_library(name, folder):
                continue
            for e in g.edges():
                box = str(g.edge_data(e).value)
                if box not in self.prog.defs or len(g.target(e)) != 1 or not g.source(e):
                    continue
                first, met, left = [], {box}, list(g.source(e))
                while left:
                    inside = next((list(g.source(c)) for c in g.in_edges(left[0]) if str(g.edge_data(c).value) == 'cons'), None)
                    if value := self.known(g, left[0], met):
                        first.append(value[0])
                        left.pop(0)
                    elif len(left) == 1 and inside:
                        left = inside
                    else:
                        break
                reached = set().union(*map(self.reached, met))
                if first and reached & self.again and all(map(pure, reached)):
                    out.append((name, e, box, tuple(first), not left))
        return out

    def in_library(self, name: str, folder: str) -> bool:
        return os.path.relpath(self.prog.state.where[name][0], folder).split(os.sep)[0] == 'lib'


def packed(values: list[Any]) -> Any:
    x = values[-1]
    for v in reversed(values[:-1]):
        x = (v, x)
    return x


def make(calls: Calls, name: str, known: tuple[Any, ...], every: bool, whole: bool, out: str, path: str, answer: Any) -> None:
    """In a process of its own, because nobody can say how long it takes. Sends what went wrong, or nothing."""
    prog = calls.prog

    def answered() -> str:
        """Everything is known, so what it gives is too."""
        return written(giving(calls.rt.run_code(calls.rt.quotes[name], packed(list(known))), out), LONGEST)

    def written(module: Module, most: int) -> str:
        boxes = sum(f.body.num_edges() for f in module.functions)
        if boxes > most:
            return f'the program for it has {boxes} boxes, and {most} are allowed'
        with open(path, 'w') as f:
            f.write(module.text(f'{MADE[2:]}\n{name}, with this known: {show_inputs(list(known), 300)}'))
        return ''

    def work() -> str:
        if every:
            return answered()
        module = export(with_supercompiler(prog, whole), name, list(known), out, whole=whole, inside=True)
        return written(module, max(SMALL, TIMES * calls.size(name)))
    try:
        why = deeply(work)
        made = None if why else Runtime(deeply(lambda: loaded(path)))        # an answer too: it may name a program that is not in the file
        answer.send(compared(calls.rt, made, name, known, out) if made and not every else why)
    except (Unsupported, RunError, Problem, Stopped) as e:
        answer.send(str(e).splitlines()[0] if str(e) else type(e).__name__)


def compared(rt: Runtime, made: Runtime, name: str, known: tuple[Any, ...], out: str) -> str:
    """Run both on sample inputs. Says what is wrong, or nothing."""
    rng = random.Random(1)
    until, tried = time.time() + SECONDS / 4, 0
    for x in itertools.chain.from_iterable(zip(samples(rng, TRIES), short_lists(rng, TRIES))):
        if time.time() > until:
            break
        try:
            right = quick(lambda: within(0.5, lambda: rt.run_code(rt.quotes[name], packed([*known, x]))))
        except Exception:                # it does not end, or stops
            continue
        tried += 1
        try:
            same = quick(lambda: within(2.0, lambda: made.call(out, [x]))) == right
        except (RunError, RecursionError, TooSlow):
            same = False
        if not same:
            return 'the program for it gave another answer; please report this'
    return '' if tried else 'there was no input to compare it on'


def specialize_calls(prog: Loaded, folder: str, build: str, stem: str, root: str = 'main') -> tuple[int, int]:
    """Specialize the calls in `prog` that `root` leads to and that can be, in place, and say what was done. How many calls that were, of how many."""
    calls = Calls(prog)
    found = calls.found(folder, root)
    wanted: dict[Any, list[tuple[str, int]]] = {}
    for name, e, box, first, every in found:
        wanted.setdefault((box, first, every), []).append((name, e))
    fork = multiprocessing.get_context('fork')
    waiting = [(box, first, every, True, f'{stem}_{plain(box)}_{i}') for i, (box, first, every) in enumerate(wanted, 1)]
    running: list[Any] = []
    results: dict[str, str] = {}
    while waiting or running:
        while waiting and len(running) < (os.cpu_count() or 1):
            box, first, every, whole, out = again = waiting.pop(0)
            path = os.path.join(build, out + '.chyp')
            ours(path, MADE)
            if os.path.exists(path):
                os.remove(path)
            here, there = fork.Pipe(False)
            p = fork.Process(target=make, args=(calls, box, first, every, whole, out, path, there), daemon=True)
            p.start()
            there.close()
            running.append((again, p, here, time.time() + SECONDS))
        for job in list(running):
            (box, first, every, whole, out), p, here, until = job
            if here.poll(0.02):
                try:
                    results[out] = here.recv()
                except EOFError:
                    results[out] = 'the supercompiler broke off'
            elif time.time() > until:
                results[out] = f'the supercompiler was not done in {SECONDS} seconds'
            else:
                continue
            p.kill()
            p.join()
            running.remove(job)
            if results[out] and whole and not every:             # then as `specialize` does it without --whole
                waiting.append((box, first, every, False, out))
    done = 0
    for i, ((box, first, _), places) in enumerate(wanted.items(), 1):
        out = f'{stem}_{plain(box)}_{i}'
        path = os.path.join(build, out + '.chyp')
        why = results[out]
        shown = show_inputs(list(first), 60)
        if why:
            print(f'{box} with {shown} stays as it is: {why}')
            if os.path.exists(path):
                os.remove(path)
            continue
        made = loaded(path)
        for n, g in made.defs.items():
            if n not in prog.defs:
                prog.state.defs[n], prog.codes[n], prog.state.where[n] = g, made.codes[n], made.state.where[n]
        for name, e in places:
            prog.state.defs[name] = replaced(prog.defs[name], e, len(first), out)
            done += 1
        print(f'{box} is specialized to {shown}: wrote {path}')
    return done, len(found)


def replaced(g: Graph, e: int, known: int, name: str) -> Graph:
    """The diagram with `name` in the place of this box. It takes what is not known, as one input. If all is known, it gets 0."""
    g = g.copy()
    left, target = list(g.source(e)), list(g.target(e))
    g.remove_edge(e)
    for _ in range(known):
        while len(left) == 1 and (c := next((c for c in g.in_edges(left[0]) if str(g.edge_data(c).value) == 'cons'), None)) is not None \
                and not constant_wire(g, left[0]):
            left = list(g.source(c))
            g.remove_edge(c)
        g.add_edge([left.pop(0)], [], 'del')
    if not left:
        left = [g.add_vertex()]
        g.add_edge([], left, 'n.0')
    wire = left[-1]
    for v in reversed(left[:-1]):
        both = g.add_vertex()
        g.add_edge([v, wire], [both], 'cons')
        wire = both
    g.add_edge([wire], target, name)
    return g


def constant_wire(g: Graph, wire: int) -> bool:
    """Whether what is on it is all written in the diagram."""
    return all(str(g.edge_data(e).value) == 'cons' and all(constant_wire(g, v) for v in g.source(e)) or constant(str(g.edge_data(e).value)) is not None
               for e in g.in_edges(wire)) and bool(list(g.in_edges(wire)))


def note(done: int, found: int) -> str:
    if done:
        return f'release: {done} calls run a program specialized to what they are given; compared on samples, not proved'
    return 'release: the same as without --release, because ' + (
        'no specialized program was good enough' if found else
        'no recursion without memory or the system has an input that is written in the program')
