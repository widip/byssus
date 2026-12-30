"""Boxes that stand side by side can run at the same time: no wire goes from one to the other, so a diagram doesn't say which comes first.

`byssus compile` looks for a call in `main` to a program that calls itself several times side by side, as `sum` does in

    sum(d, i) = sum(d - 1, i) + sum(d - 1, 2^(d - 1) + i)

and gives what is a few calls further down to the processors. The program that it makes is

    the parts     the calls LEVELS steps down, numbered from left to right. `walk` finds the inputs of one: the digits of its number say
                  which call to take at each step. Threads take one part after another until none is left (parts.chyp)
    the top       the same program for the steps above, which reads the answers of the parts. So + may be any program: nothing is regrouped

An answer that is more than a number is copied to memory that all threads have at the same address (answers.chyp).

One thread begins. Only when that has taken a while are the others started, so a short job doesn't pay for them. An answer that is not there,
because a thread was stopped, is worked out again."""
from __future__ import annotations

import os
from dataclasses import dataclass
from typing import Any, Callable, Optional

from .diagram import Diagram, term
from .files import add_prelude, loaded
from .kernel.graph import Graph
from .loader import Loaded, components, constant
from .release import Calls, plain

MOST = 256                       # parts
WAIT = 300_000                   # nanoseconds of work before other threads are started: starting them takes about 200,000
HUGE = 1 << 62
NUMBERS = {'add', 'sub', 'mul', 'div', 'mod', 'band', 'bor', 'bxor', 'shl', 'shr', 'lt'}      # what takes numbers and gives one: a pair counts as 0 here
WORLD = ('linux.', 'syscall.', 'clib.', 'qemu.', 'program.', 'x86.', 'heap.', 'jit.')
STATE = {'poke', 'stop', 'checked', 'write', 'read', 'exit', 'body', 'jit'}


@dataclass
class Tree:
    """f(x) = if test(x) then one branch, else the other. Only one of them calls f, `ways` times side by side."""
    name: str
    inputs: int
    ways: int
    levels: int
    numbers: bool                # whether it is enough to know the answers of the calls as numbers. Otherwise they may be anything (answers.chyp)


def label(g: Graph, e: int) -> str:
    return str(g.edge_data(e).value)


def maker(g: Graph, v: int) -> Optional[int]:
    return next(iter(g.in_edges(v)), None)


def before(g: Graph, wires: list[int]) -> set[int]:
    """The boxes that these wires need."""
    seen: set[int] = set()
    todo = list(wires)
    while todo:
        for e in g.in_edges(todo.pop()):
            if e not in seen:
                seen.add(e)
                todo += g.source(e)
    return seen


def behind(g: Graph, wires: list[int]) -> set[int]:
    """The boxes that need these wires."""
    seen: set[int] = set()
    todo = list(wires)
    while todo:
        for e in g.out_edges(todo.pop()):
            if e not in seen:
                seen.add(e)
                todo += g.target(e)
    return seen


def apart(g: Graph, name: str) -> Optional[list[int]]:
    """The boxes `name` in g, if there are several and none needs another one."""
    calls = [e for e in g.edges() if label(g, e) == name]
    if len(calls) < 2 or any(set(calls) & before(g, list(g.source(e))) for e in calls):
        return None
    return calls


def pure(calls: Calls, name: str) -> bool:
    return not any(b in STATE or b.startswith(WORLD) for b in calls.reached(name))


def branches(prog: Loaded, name: str) -> Optional[tuple[int, int, str, str]]:
    """The boxes `run` and `ite` at the end of f, and the programs that it chooses from."""
    g = prog.defs[name]
    if len(g.outputs()) != 1:
        return None
    run = maker(g, g.outputs()[0])
    if run is None or label(g, run) != 'run':
        return None
    ite = maker(g, g.source(run)[0])
    if ite is None or label(g, ite) != 'ite':
        return None
    quotes = [maker(g, v) for v in g.source(ite)[1:]]
    names: list[str] = [label(g, q).removeprefix('quote.') for q in quotes if q is not None and label(g, q).startswith('quote.')]
    return (run, ite, names[0], names[1]) if len(names) == 2 and all(n in prog.defs for n in names) else None


def branch_inputs(prog: Loaded, name: str, found: tuple[int, int, str, str]) -> tuple[Graph, list[int]]:
    """The wires of f for its test, and for what the branches get."""
    g = prog.defs[name]
    return g, [g.source(found[1])[0], g.source(found[0])[1]]


def only_numbers(g: Graph, calls: list[int]) -> bool:
    """Whether the answers of these calls only go to boxes that take numbers, and the diagram gives a number itself."""
    todo = [v for e in calls for v in g.target(e)]
    while todo:
        v = todo.pop()
        if v in g.outputs():
            return False
        for e in g.out_edges(v):
            if label(g, e) == 'copy':
                todo += g.target(e)
            elif label(g, e) not in NUMBERS:
                return False
    last = maker(g, g.outputs()[0]) if len(g.outputs()) == 1 else None
    return last is not None and label(g, last) in NUMBERS


def tree(prog: Loaded, calls: Calls, name: str) -> Optional[Tree]:
    """Whether the calls of this program can be shared out."""
    found = branches(prog, name) if name in prog.defs else None
    if not found or not pure(calls, name):
        return None
    ways = [apart(prog.defs[b], name) for b in found[2:]]
    more = [w for w in ways if w]
    others = [b for b, w in zip(found[2:], ways) if not w]
    if len(more) != 1 or name in calls.reached(others[0]) or name in {label(prog.defs[name], e) for e in prog.defs[name].edges()}:
        return None
    g = prog.defs[str(found[2 + ways.index(more[0])])]
    # what else the branch does stays with every step, so it must not lead back to f
    if any(name in calls.reached(label(g, e).removeprefix('quote.')) for e in g.edges() if label(g, e) != name):
        return None
    # every part finds its inputs again from the first ones, and the threads would all do the work of a program that goes through a list there
    steps = [branch_inputs(prog, name, found), (g, [v for e in more[0] for v in g.source(e)])]
    if any(calls.again & (calls.reached(label(h, e).removeprefix('quote.')) | {label(h, e).removeprefix('quote.')}) for h, wires in steps for e in before(h, wires)):
        return None
    n, levels = len(more[0]), 0
    while n ** (levels + 1) <= MOST:
        levels += 1
    return Tree(name, len(prog.defs[name].inputs()), n, levels, only_numbers(g, more[0])) if levels else None


def copied(d: Diagram, g: Graph, inputs: list[int], outputs: list[int], instead: Callable[[int, list[int]], Optional[list[int]]]) -> list[int]:
    """Draws the boxes of g that these outputs need into d. `instead` may give the wires for a box itself."""
    wire = dict(zip(g.inputs(), inputs))
    need = before(g, outputs)
    order: list[int] = []

    def visit(e: int) -> None:
        if e not in done:
            done.add(e)
            for v in g.source(e):
                for f in g.in_edges(v):
                    visit(f)
            order.append(e)
    done: set[int] = set()
    for e in need:
        visit(e)
    for e in order:
        src, box = [wire[v] for v in g.source(e)], label(g, e)
        if box == 'copy':
            made = [src[0], src[0]]
        else:
            other = instead(e, src)
            made = other if other is not None else d.box(box, src, len(g.target(e)))
        wire.update(zip(g.target(e), made))
    return [wire[v] for v in outputs]


class Writer:
    """The text of the module for one tree of calls."""

    def __init__(self, prog: Loaded, t: Tree, stem: str, threads: int, holes: list[tuple[int, ...]]) -> None:
        self.holes = holes
        self.prog, self.t, self.stem, self.threads = prog, t, stem, threads
        self.out: list[str] = []
        self.gens: dict[str, str] = {}
        self.count = t.ways ** t.levels
        self.kept, self.bytes = ('parts', 16) if t.numbers else ('answers', 32)      # the boxes for the answers, and how much memory one takes

    def define(self, name: str, inputs: int, draw: Callable[..., Any], about: str = '') -> None:
        d = Diagram(inputs)
        g = d.graph(as_list(draw(d, *d.inputs)))
        self.gens[f'{self.stem}{name}'] = f'{inputs} -> {len(g.outputs())}'
        for e in g.edges():
            box = label(g, e)
            if constant(box) is not None:
                self.gens[box] = '0 -> 1'
        self.out.append((f'# {about}\n' if about else '') + f'def {self.stem}{name} = {term(g)}')

    def filled(self, d: Diagram, x: int, w: int) -> int:
        """The inputs of f, with the memory as it is now where they have a hole. Nobody writes to what f reads, so it is the same for f."""
        def fill(x: int, holes: list[tuple[int, ...]]) -> int:
            if not holes:
                return x
            if () in holes:
                return d.box('fst', [w])[0]
            return d.box('cons', [fill(d.box(half, [x])[0], [p[1:] for p in holes if p[0] == k]) for k, half in enumerate(('fst', 'snd'))])[0]
        return fill(x, self.holes)

    def choose(self, d: Diagram, test: int, yes: str, no: str, x: int) -> int:
        a, b = (d.box('quote.' + (n.removeprefix('=') if n[0] == '=' else self.stem + n), [])[0] for n in (yes, no))
        return d.box('run', [d.box('ite', [test, a, b])[0], x])[0]

    def text(self) -> str:
        t, f, count = self.t, self.t.name, self.count
        found = branches(self.prog, f)
        assert found
        run, ite, yes, no = found
        g = self.prog.defs[f]
        forked = yes if apart(self.prog.defs[yes], f) else no
        leaf = no if forked == yes else yes
        body = self.prog.defs[forked]
        calls = apart(body, f) or []
        size = self.bytes * count
        n = lambda d, k: d.value(k)
        b = lambda d, box, *a: d.box(box, list(a))[0]
        own = lambda name: self.stem + name

        def opened(d: Diagram, x: int) -> list[int]:
            """x -> the test of f, and what its branches get"""
            return copied(d, g, d.unpack(x, t.inputs), [g.source(ite)[0], g.source(run)[1]], lambda e, src: None)

        def step(d: Diagram, state: list[int], x: int, go_on: str, end: str) -> int:
            """One step of f: `go_on` for the branch that calls f again, `end` for the other. Both get (state . what the branch gets)"""
            test, given = opened(d, x)
            a, z = (go_on, end) if forked == yes else (end, go_on)
            return self.choose(d, test, a, z, d.pack([*state, given]))

        # ---- the inputs of a part
        def digit(d: Diagram, part: int, power: int) -> int:
            return b(d, 'mod', b(d, 'div', part, power), n(d, t.ways))

        def walk_step(d: Diagram, x: int) -> int:
            power, part, given = d.unpack(x, 3)
            k = digit(d, part, power)
            chosen = d.box('quote.' + own(f'way.{t.ways - 1}'), [])[0]
            for i in reversed(range(t.ways - 1)):
                chosen = b(d, 'ite', b(d, 'eq', k, n(d, i)), d.box('quote.' + own(f'way.{i}'), [])[0], chosen)
            return b(d, 'run', chosen, x)

        self.define('found', 1, lambda d, x: d.box(f, d.unpack(d.unpack(x, 3)[2], t.inputs))[0])
        self.define('nothing', 1, lambda d, x: n(d, 0))
        for i, call in enumerate(calls):
            def way(d: Diagram, x: int, call: int = call) -> int:
                power, part, given = d.unpack(x, 3)
                args = copied(d, body, [given], list(body.source(call)), lambda e, src: None)
                return b(d, own('walk'), d.pack([b(d, 'div', power, n(d, t.ways)), part, d.pack(args)]))
            self.define(f'way.{i}', 1, way)
        self.define('step', 1, walk_step)
        self.define('go', 1, lambda d, x: step(d, d.unpack(x, 3)[:2], d.unpack(x, 3)[2], 'step', 'nothing'))
        self.define('walk', 1, lambda d, x: self.choose(d, b(d, 'lt', n(d, 0), d.unpack(x, 3)[0]), 'go', 'found', x),
                    f'({t.ways}^(steps to go - 1), or 0 for none . (part . inputs)) -> the answer of this part, or 0 where the calls end before')

        # ---- the steps above the parts
        def read(d: Diagram, x: int) -> int:
            power, part, base, memory, given = d.unpack(x, 5)
            return self.choose(d, d.box(self.kept + '.there', [base, part, memory])[0], 'ready', 'again', x)

        def ready(d: Diagram, x: int) -> int:
            power, part, base, memory, given = d.unpack(x, 5)
            return b(d, self.kept + '.get', base, part, memory)

        def more(d: Diagram, x: int) -> int:
            power, part, base, memory, given = d.unpack(x, 5)

            def instead(e: int, src: list[int]) -> Optional[list[int]]:
                if e not in calls:
                    return None
                at = b(d, 'add', b(d, 'mul', part, n(d, t.ways)), n(d, calls.index(e)))
                return d.box(own('top'), [d.pack([b(d, 'sub', power, n(d, 1)), at, base, memory, d.pack(src)])])
            return copied(d, body, [given], list(body.outputs()), instead)[0]

        self.define('ready', 1, ready)
        self.define('again', 1, lambda d, x: d.box(f, d.unpack(d.unpack(x, 5)[4], t.inputs))[0])
        self.define('read', 1, read)
        self.define('ended', 1, lambda d, x: b(d, leaf, d.unpack(x, 5)[4]))
        self.define('more', 1, more)
        self.define('open', 1, lambda d, x: step(d, d.unpack(x, 5)[:4], d.unpack(x, 5)[4], 'more', 'ended'))
        self.define('top', 1, lambda d, x: self.choose(d, b(d, 'lt', n(d, 0), d.unpack(x, 5)[0]), 'open', 'read', x),
                    f'(steps to go . (part . (address . (memory . inputs)))) -> what {f} gives, with the answers of the parts')

        # ---- the work, with (address . (inputs . world))
        first_power = t.ways ** (t.levels - 1)

        def work(d: Diagram, part: int, base: int, x: int, w: int) -> int:
            return d.box(self.kept + '.put', [base, part, b(d, own('walk'), d.pack([n(d, first_power), part, self.filled(d, x, w)])), w])[0]

        def take(d: Diagram, x: int) -> int:
            file, base, given, w = d.unpack(x, 4)
            there, part, w = d.box('parts.next', [file, w], 3)
            return self.choose(d, there, 'take.more', 'take.end', d.pack([part, file, base, given, w]))

        def take_more(d: Diagram, x: int) -> int:
            part, file, base, given, w = d.unpack(x, 5)
            return b(d, own('take'), d.pack([file, base, given, work(d, part, base, given, w)]))

        def finish(d: Diagram, x: int) -> int:
            base, given, w = d.unpack(x, 3)
            answer = b(d, own('top'), d.pack([n(d, t.levels), n(d, 0), base, b(d, 'fst', w), self.filled(d, given, w)]))
            return b(d, 'cons', answer, d.box('parts.free', [base, n(d, size), w])[0])

        self.define('take.more', 1, take_more)
        self.define('take.end', 1, lambda d, x: d.unpack(x, 5)[4])
        self.define('take', 1, take, '(file . (address . (inputs . world))) -> world, when no part is left to take')
        self.define('finish', 1, finish)

        def child(d: Diagram, x: int) -> int:
            k, others, file, base, given, w = d.unpack(x, 6)
            w = d.box('parts.helper', [w])[0]
            if not t.numbers:
                w = d.box('answers.mine', [b(d, 'add', k, n(d, 1)), w])[0]
            code, w = d.box('program.end', [n(d, 0), b(d, own('take'), d.pack([file, base, given, w]))], 2)
            return b(d, 'cons', code, w)

        def parent(d: Diagram, x: int) -> int:
            k, others, file, base, given, w = d.unpack(x, 6)
            w = b(d, own('take'), d.pack([file, base, given, w]))
            w = d.box('file.close', [file, b(d, 'parts.wait', b(d, 'cons', others, w))])[0]
            return b(d, own('finish'), d.pack([base, given, w]))

        def start(d: Diagram, x: int) -> int:
            k, others, file, base, given, w = d.unpack(x, 6)
            process, w = d.box('program.fork', [w], 2)
            return self.choose(d, b(d, 'eq', process, n(d, 0)), 'child', 'start',
                               d.pack([b(d, 'sub', k, n(d, 1)), others, file, base, given, w]))

        self.define('child', 1, child)
        self.define('parent', 1, parent)
        self.define('fork', 1, start)
        self.define('start', 1, lambda d, x: self.choose(d, b(d, 'lt', n(d, 0), d.unpack(x, 6)[0]), 'fork', 'parent', x),
                    '(how many more to start . (how many in all . (file . (address . (inputs . world))))) -> (answer . world)')

        # ---- one thread begins
        def smaller(d: Diagram, p: int, q: int) -> int:
            return b(d, 'ite', b(d, 'lt', p, q), p, q)

        def spread(d: Diagram, x: int) -> int:
            part, until, threads, base, given, w = d.unpack(x, 6)
            if not self.threads:
                quota, w = d.box('parts.quota', [w], 2)
                threads = smaller(d, threads, quota)
            threads = smaller(d, threads, b(d, 'sub', n(d, count), part))
            return self.choose(d, b(d, 'lt', n(d, 1), threads), 'pipe' if t.numbers else 'rooms', 'alone', d.pack([part, until, threads, base, given, w]))

        def rooms(d: Diagram, x: int) -> int:
            part, until, threads, base, given, w = d.unpack(x, 6)
            there, w = d.box('answers.rooms', [b(d, 'sub', threads, n(d, 1)), w], 2)
            return self.choose(d, there, 'pipe', 'alone', d.pack([part, until, threads, base, given, w]))

        def pipe(d: Diagram, x: int) -> int:
            part, until, threads, base, given, w = d.unpack(x, 6)
            wrong, file, to, w = d.box('parts.pipe', [w], 4)
            return self.choose(d, b(d, 'lt', wrong, n(d, 0)), 'no.pipe', 'fill', d.pack([part, file, to, threads, base, given, w]))

        def fill(d: Diagram, x: int) -> int:
            part, file, to, threads, base, given, w = d.unpack(x, 7)
            w = d.box('file.close', [to, b(d, 'parts.fill', d.pack([part, n(d, count), to, w]))])[0]
            others = b(d, 'sub', threads, n(d, 1))
            return b(d, own('start'), d.pack([others, others, file, base, given, w]))

        def alone(d: Diagram, x: int) -> int:
            part, until, threads, base, given, w = d.unpack(x, 6)
            return b(d, own('begin'), d.pack([part, n(d, HUGE), threads, base, given, w]))

        def no_pipe(d: Diagram, x: int) -> int:
            part, file, to, threads, base, given, w = d.unpack(x, 7)
            return b(d, own('begin'), d.pack([part, n(d, HUGE), threads, base, given, w]))

        def one(d: Diagram, x: int) -> int:
            part, until, threads, base, given, w = d.unpack(x, 6)
            return b(d, own('begin'), d.pack([b(d, 'add', part, n(d, 1)), until, threads, base, given, work(d, part, base, given, w)]))

        def some(d: Diagram, x: int) -> int:
            part, until, threads, base, given, w = d.unpack(x, 6)
            now, w = d.box('parts.clock', [w], 2)
            return self.choose(d, b(d, 'lt', until, now), 'spread', 'one', d.pack([part, until, threads, base, given, w]))

        self.define('alone', 1, alone)
        self.define('no.pipe', 1, no_pipe)
        self.define('fill', 1, fill)
        self.define('pipe', 1, pipe)
        if not t.numbers:
            self.define('rooms', 1, rooms)
        self.define('spread', 1, spread)
        self.define('one', 1, one)
        self.define('some', 1, some)
        self.define('done', 1, lambda d, x: b(d, own('finish'), d.pack(d.unpack(x, 6)[3:])))
        self.define('begin', 1, lambda d, x: self.choose(d, b(d, 'lt', d.unpack(x, 6)[0], n(d, count)), 'some', 'done', x),
                    '(part . (when to start others . (threads . (address . (inputs . world))))) -> (answer . world)')

        def plain_call(d: Diagram, x: int) -> int:
            threads, given, w = d.unpack(x, 3)
            return b(d, 'cons', d.box(f, d.unpack(self.filled(d, given, w), t.inputs))[0], w)

        def several(d: Diagram, x: int) -> int:
            threads, given, w = d.unpack(x, 3)
            base, w = d.box('parts.memory', [n(d, size), w], 2)
            return self.choose(d, b(d, 'lt', base, n(d, 0)), 'no.memory', 'timed', d.pack([base, threads, given, w]))

        def timed(d: Diagram, x: int) -> int:
            base, threads, given, w = d.unpack(x, 4)
            now, w = d.box('parts.clock', [w], 2)
            return b(d, own('begin'), d.pack([n(d, 0), b(d, 'add', now, n(d, WAIT)), threads, base, given, w]))

        def entry(d: Diagram, *wires: int) -> list[int]:
            w = wires[-1]
            if self.threads:
                threads = n(d, self.threads)
            else:
                threads, w = d.box('parts.allowed', [w], 2)
            both = self.choose(d, b(d, 'lt', n(d, 1), threads), 'several', 'plain', d.pack([threads, d.pack(list(wires[:-1])), w]))
            return d.box('unpair', [both], 2)

        self.define('plain', 1, plain_call)
        self.define('no.memory', 1, lambda d, x: b(d, own('plain'), d.pack(d.unpack(x, 4)[1:])))
        self.define('timed', 1, timed)
        self.define('several', 1, several)
        self.define('all', t.inputs + 1, entry, f'the inputs of {f}, world -> its answer, world')
        gens = [f'gen {name} : {kind}' for name, kind in self.gens.items()]
        return '\n'.join([*gens, '', *self.out]) + '\n'


def as_list(x: Any) -> list[int]:
    return list(x) if isinstance(x, (list, tuple)) else [x]


def inlined(g: Graph, e: int, body: Graph) -> None:
    """Puts the diagram of a definition in the place of its box."""
    ins, outs = list(g.source(e)), list(g.target(e))
    g.remove_edge(e)
    new = {**dict(zip(body.inputs(), ins)), **dict(zip(body.outputs(), outs))}
    for v in body.vertices():
        if v not in new:
            new[v] = g.add_vertex()
    for f in body.edges():
        g.add_edge([new[v] for v in body.source(f)], [new[v] for v in body.target(f)], label(body, f))


def place(g: Graph, call: int, name: str, defs: dict[str, Graph], again: set[str]) -> Optional[tuple[Graph, list[tuple[int, ...]]]]:
    """`main` with the box `name` for this call. It needs the world, so it goes where the world passes: as late as possible before anything
    that waits for the answer."""
    waiting = behind(g, list(g.target(call)))
    w = g.inputs()[-1]
    worlds = {w}
    while (user := next(iter(g.out_edges(w)), None)) is not None and user not in waiting and user != call:
        if label(g, user) == 'copy':     # the memory is read there, or what was printed, and the other copy goes on
            on = [v for v in g.target(user) if all(label(g, e) not in ('fst', 'snd') for e in g.out_edges(v))]
            if len(on) != 1:
                break
            worlds.update(g.target(user))
            w = on[0]
            continue
        if label(g, user) not in defs or len(g.target(user)) < 2 or g.source(user)[-1] != w:
            break
        w = g.target(user)[-1]
        worlds.add(w)
    user = next(iter(g.out_edges(w)), None)
    if user is None or user == call or user in before(g, list(g.source(call))) or label(g, user) in ('copy', 'del'):
        return None
    inside = list(g.source(call))
    holes: list[tuple[int, ...]] = []
    given: list[tuple[int, tuple[int, ...]]] = [(v, (1,) * i + (0,) * (i < len(inside) - 1)) for i, v in enumerate(inside)]
    g = g.copy()
    while given:                         # the memory may only be on one wire, so what these inputs have of it is given to them later
        v, at = given.pop()
        e = maker(g, v)
        while e is not None and label(g, e) in defs and label(g, e) not in again:
            body = defs[label(g, e)]
            last = maker(body, body.outputs()[list(g.target(e)).index(v)])
            if last is None or label(body, last) != 'cons' or set(body.inputs()) & set(body.outputs()):
                break
            inlined(g, e, body)
            e = maker(g, v)
        if e is not None and label(g, e) == 'cons':
            given += [(g.source(e)[0], (*at, 0)), (g.source(e)[1], (*at, 1))]
        elif e is not None and label(g, e) == 'fst' and g.source(e)[0] in worlds:
            holes.append(at)
            wire = g.source(e)[0]
            g.remove_edge(e)
            g.add_edge([wire], [], 'del')
            g.add_edge([], [v], 'n.0')
    after = list(g.target(call))
    new = g.add_vertex()
    old_source, old_target, box = list(g.source(user)), list(g.target(user)), g.edge_data(user).value
    g.remove_edge(call)
    g.remove_edge(user)
    g.add_edge([*inside, w], [*after, new], name)
    g.add_edge([new if v == w else v for v in old_source], old_target, box)
    return g, holes


def share_out(prog: Loaded, folder: str, build: str, stem: str, threads: int, made: str) -> list[str]:
    """Changes the calls in `main` that several threads can do, in place. Gives the names of the programs whose calls are shared out."""
    calls = Calls(prog)
    if any(b.startswith('program.') or b in ('linux.fork', 'linux.wait4', 'linux.execve') for b in calls.reached('main') & prog.defs.keys()):
        return []                        # it has processes of its own, and waits for them
    done: list[str] = []
    path = os.path.join(build, f'{stem}.chyp')
    if os.path.exists(path):
        os.remove(path)
    text, main, library = '', prog.defs['main'], 'parts'
    for call in list(main.edges()):
        name = label(main, call)
        t = tree(prog, calls, name) if len(main.target(call)) == 1 else None
        if t is None:
            continue
        own = f'{stem}_{plain(name)}'
        changed = place(main, call, own + '.all', prog.defs, calls.again)
        if changed is None:
            continue
        main, holes = changed
        if name not in done:
            text += '\n' + Writer(prog, t, own + '.', threads, holes).text()
            done.append(name)
            library = 'parts' if t.numbers else 'answers'
        break                            # one after another would each start its threads: the first is enough for now
    if not done:
        return []
    add_prelude(folder, library)
    module = os.path.splitext(os.path.basename(prog.path))[0]
    with open(path, 'w') as f:
        f.write(f'{made}\n# The calls of {", ".join(done)} side by side, for several processors.\nimport {module}\nimport lib.{library}\n{text}')
    new = loaded(path)
    for n in new.defs:
        if n not in prog.defs:
            prog.state.defs[n], prog.codes[n], prog.state.where[n] = new.defs[n], new.codes[n], new.state.where[n]
    prog.state.defs['main'] = main
    return done
