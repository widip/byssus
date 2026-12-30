"""Optimize functions that store through pointers.

A pointer is a box p.1, p.2, ... which is what comes out of x86_apart or x86_places (x86/memory/overlap.chyp) for some
number that nothing is known about, a.1, a.2, ... A place is a pointer and a distance, p.1.8 = p.1 + 8, also a box.
Two places of one pointer are compared by their distances. Places of two pointers may be the same, unless the caller says
that the pointers are apart. That loads and stores can change order is proved here, for the places at hand, from the
laws of memory. In the end the proof is written with a wire for each of the unknown numbers (wires.py).
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Any, Iterator, Optional

from ..diagram import Diagram, Unsupported, atom, box_graph, term
from ..kernel.graph import Graph
from ..kernel.rule import Rule
from ..loader import Loaded
from ..prove import ProofFailed, Step, until
from ..rewriter import Try, names, pieces
from .said import Apart
from .memory import STORES, size
from .optimize import MAX_PIECES, Optimizer
from .wires import Wires

SUM = 'x86_add64'
STACK = range(-2**62, 0)


@dataclass(frozen=True)
class Place:
    """`offset` bytes after pointer number `pointer`. Places have an order, as addresses have."""
    pointer: int
    offset: int

    def __add__(self, n: int) -> Place:
        return Place(self.pointer, self.offset + n)

    def __le__(self, other: Any) -> bool:
        return isinstance(other, Place) and (self.pointer, self.offset) <= (other.pointer, other.offset)

    def __ge__(self, other: Any) -> bool:
        return isinstance(other, Place) and other <= self

    @property
    def box(self) -> str:
        return f'p.{self.pointer}' + (f'.{atom(self.offset)[2:]}' if self.offset else '')


class Pointers(Optimizer):
    """The function is given memory, and gives it back."""
    erase_together = False           # Wires reads each lemma again, one rule at a time

    @property
    def boxes(self) -> dict[str, Graph]:
        return self.prog.state.graphs

    def __init__(self, prog: Loaded, source: str, known: list[Any], out: str, pointers: list[int],
                 apart: list[Apart], version: int = 1) -> None:
        super().__init__(prog, source, known, out, pointers, version=version)
        if 'apart_places' not in self.rules:
            raise Unsupported('the lib/x86/memory/overlap.chyp of the program directory is from an older byssus')
        self.said = apart
        self.order = [*self.order, *(n for n in self.rules if n.startswith('stored_cut'))]

    def attempt(self) -> None:
        super().attempt()
        left = names(self.result)
        if left['run'] or any(b in self.loop_starts or b.startswith('quote.') for b in left):
            raise Unsupported('a test or a loop that stays, in a function that stores something for its caller, is not supported yet')

    # --- the boxes for pointers and places
    def fixed(self, count: int) -> int:
        return len(self.used(count))

    def used(self, count: int) -> list[int]:
        """The pointers that the function uses. The memory is input 0."""
        return sorted(i for i in set(self.pointers or []) if len(self.known) < i < count)

    def given(self, d: Diagram, known: list[int], count: int) -> list[int]:
        """While this looks for a proof, pointers are no inputs, but boxes, numbered as the arguments of the new function."""
        skip = len(self.known)
        self.groups = {i - skip: Apart(tuple(j - skip for j in a.pointers), a.size) for a in self.said for i in a.pointers}
        self.said_apart = tuple(dict.fromkeys((a.pointers, a.size) for a in self.groups.values()))
        self.numbers_of = [i - skip for i in self.used(count)]
        for a in self.groups.values():
            if missing := [i for i in a.pointers if i not in self.numbers_of]:
                raise Unsupported(f'the function does not use argument {missing[0] + skip}, which is said to be apart from others')
        memory, *left = d.inputs
        args = [d.box('x86_memory', [memory])[0], *known]
        for i in range(len(args), count):
            if i - skip not in self.numbers_of:
                args.append(left.pop(0))
                continue
            p = Place(i - skip, 0)
            self.gen(p.box, 0, 1)
            self.meaning[p.box] = p
            self.explain(p)
            args.append(d.box(p.box, [])[0])
        return args

    def explain(self, p: Place) -> None:
        """What a pointer is, as a definition: some number that went through x86_apart or x86_places."""
        d = Diagram(0)
        a = self.groups.get(p.pointer)
        if a is None:
            w = d.box('x86_apart', [d.box(f'a.{p.pointer}', [])[0]])
        else:
            w = d.box(f'{a.box}.{a.pointers.index(p.pointer) + 1}', [*(d.box(f'a.{i}', [])[0] for i in a.pointers),
                                                                      d.box(self.const_label(a.size), [])[0]])
        g = d.graph(w)
        self.need_gens(g)
        name = p.box + '_def'
        self.rules[name] = Rule(box_graph(p.box, 0, 1), g, name)
        self.support.append(f'def {p.box} = {term(g)}')

    def away(self, a: int) -> str:
        """A pointer leads away from the function's own stack: p.1 ; x86_apart = p.1"""
        d = Diagram(0)
        start = d.graph(d.box('x86_apart', [d.box(f'p.{a}', [])[0]]))
        said, p = self.groups.get(a), f'p.{a}_def'
        rule = 'apart_apart' if said is None else f'{said.box[4:]}_away.{said.pointers.index(a) + 1}'
        return self.add_lemma(f'away_p.{a}', start, [p, rule, '-' + p])

    def place(self, p: Place) -> str:
        if p.offset and p.box not in self.meaning:
            self.const_label(p.offset)
            d = Diagram(0)
            g = d.graph(d.box(SUM, [d.box(f'p.{p.pointer}', [])[0], d.value(p.offset)]))
            self.need_gens(g)
            self.gen(p.box, 0, 1)
            self.meaning[p.box] = p
            self.rules[p.box + '_def'] = Rule(box_graph(p.box, 0, 1), g, p.box + '_def')
            self.support.append(f'def {p.box} = {term(g)}')
        return p.box

    def const_label(self, v: Any) -> str:
        return self.place(v) if isinstance(v, Place) else super().const_label(v)

    def as_sum(self, p: Place) -> str:
        """A place as a pointer and a distance, also when that is 0."""
        if p.offset:
            self.place(p)
            return p.box + '_def'
        self.const_label(0)
        return self.add_lemma(p.box + '_sum', box_graph(p.box, 0, 1), ['-' + self.low(p.pointer), '-add_zero_r'])

    def low(self, a: int) -> str:
        """A pointer has 64 bits: p.1 ; x86_low64 = p.1"""
        d = Diagram(0)
        start = d.graph(d.box('x86_low64', [d.box(f'p.{a}', [])[0]]))
        away = self.away(a)
        return self.add_lemma(f'low_p.{a}', start, ['-' + away, 'apart_low', away])

    # --- which bytes are apart
    def together_apart(self, a: int, b: int) -> Optional[Apart]:
        """What was said about these two pointers."""
        said = self.groups.get(a)
        return said if said is not None and b in said.pointers else None

    def separate(self, a: int, b: int) -> str:
        """What was said about two pointers, a before b: p.1 * p.2 * n.32 ; x86_separate = n.1"""
        name, said = f'separate_p.{a}_p.{b}', self.together_apart(a, b)
        assert said is not None
        i, j = said.pointers.index(a) + 1, said.pointers.index(b) + 1
        n = self.const_label(said.size)
        d = Diagram(0)
        start = d.graph(d.box('x86_separate', [d.box(l, [])[0] for l in (f'p.{a}', f'p.{b}', n)]))
        if i > j:
            back = self.separate(b, a)
            return self.add_lemma(name, start, ['separate_turn', back])
        rule = 'places_separate' if len(said.pointers) == 2 else f'places3_separate.{i}.{j}'
        given = self.fed(said, self.rules[rule].lhs)
        way = [*(self.dup(f'a.{k}', 0) for k in said.pointers), *[self.dup(n, 0)] * 3, f'-p.{a}_def', f'-p.{b}_def', self.drop(n, 0)]
        back = self.add_lemma(name + '_given', given, way)
        return self.folded(name, start, ['-' + back, rule], [])

    def fed(self, said: Apart, g: Graph) -> Graph:
        """A diagram that takes these pointers and the number of bytes, given what they are here."""
        d = Diagram(0)
        return d.graph([d.box(l, [])[0] for l in (*(f'a.{k}' for k in said.pointers), self.const_label(said.size))]) >> g

    def together_at_once(self, said: Apart) -> str:
        """All of what the caller says in one box: a.1 * a.2 * n.32 ; x86_places = p.1 * p.2"""
        n, count = self.const_label(said.size), len(said.pointers)
        return self.add_lemma('said_' + '_'.join(f'p.{k}' for k in said.pointers), self.fed(said, box_graph(said.box, count + 1, count)),
                              [said.box + '_def', *(self.dup(f'a.{k}', 0) for k in said.pointers for _ in said.pointers[1:]),
                               *[self.dup(n, 0)] * (count - 1), *(f'-p.{k}_def' for k in said.pointers)])

    # --- numbers and places
    def result_of(self, box: str, args: list[Any]) -> str:
        if not any(isinstance(a, Place) for a in args):
            return super().result_of(box, args)
        name = f'{box}_{"_".join(self.const_label(a) for a in args)}'
        if name in self.rules:
            return name
        if box == 'mem.apart':
            return self.clear(name, *args)
        if box == 'x86_low64':
            p = args[0]
            if not p.offset:
                return self.low(p.pointer)
            return self.add_lemma(name, self.applied(box, [p.box]), [p.box + '_def', 'low_add', f'-{p.box}_def'])
        if box == SUM and isinstance(args[1], Place) and isinstance(args[0], int):
            turned = self.result_of(box, args[::-1])
            return self.add_lemma(name, self.applied(box, [self.const_label(args[0]), args[1].box]), ['sum64_comm', turned])
        if box == 'x86_sub64' and isinstance(args[0], Place) and isinstance(args[1], int):
            turned = self.result_of(SUM, [args[0], -args[1]])
            return self.add_lemma(name, self.applied(box, [args[0].box, self.const_label(args[1])]), ['known_minus', super().result_of('x86_mul64', [args[1], -1]), turned])
        if box == SUM and isinstance(args[0], Place) and isinstance(args[1], int):
            p, n = args
            end = p + n
            self.place(end)
            start = self.applied(box, [p.box, self.const_label(n)])
            if not p.offset:
                if not end.offset:
                    return self.add_lemma(name, start, ['add_zero_r', self.low(p.pointer)])
                return self.add_lemma(name, start, [f'-{end.box}_def'])
            last = [f'-{end.box}_def'] if end.offset else ['add_zero_r', self.low(p.pointer)]
            return self.add_lemma(name, start, [p.box + '_def', 'sum64_assoc', super().result_of(box, [p.offset, n]), *last])
        raise Unsupported(f'{box[4:]} of an address is not supported here')

    def clear(self, name: str, a: Any, n: int, b: Any, k: int) -> str:
        """n bytes at one place and k at another have none in common, as apart_from says."""
        labels = [self.const_label(v) for v in (a, n, b, k)]
        start = self.applied('mem.apart', labels)
        if isinstance(a, int):
            return self.add_lemma(name, start, ['-apart_turn', self.result_of('mem.apart', [b, k, a, n])])
        if isinstance(b, int):                   # b is on the stack
            away, whole = self.away(a.pointer), self.as_sum(a)
            return self.folded(name, start, [whole, '-' + away, 'pointer_apart'], [])
        if a.pointer == b.pointer:
            return self.folded(name, start, [self.as_sum(a), self.as_sum(b), '-' + self.dup(f'p.{a.pointer}', 0), 'apart_same'], [])
        said = self.together_apart(a.pointer, b.pointer)
        assert said is not None
        given = self.with_unused(f'{name}_given', start, [self.const_label(said.size)])
        return self.folded(name, start, [given, self.as_sum(a), self.as_sum(b), 'apart_places'], [self.separate(a.pointer, b.pointer)])

    # --- loads and stores
    def more(self, g: Graph) -> Iterator[Try]:
        yield from super().more(g)
        yield from self.repeated(g)              # last, because the rules about ranges make a value once more for each use

    def overwritten(self, g: Graph) -> Iterator[Try]:
        yield from self.stored_back(g)
        yield from super().overwritten(g)
        yield from self.own_stack(g)
        if found := self.unsorted(g):
            yield found

    def own_stack(self, g: Graph) -> Iterator[Try]:
        """When the function returns, what it stored on its own stack does not count."""
        e = next((e for e in g.edges() if str(g.edge_data(e).value) == 'x86_kept'), None)
        if e is None:
            return
        yield 'kept_memory'
        way, v, edges = [], g.source(e)[0], [e]
        while (f := next(iter(g.in_edges(v)), None)) is not None and (box := str(g.edge_data(f).value)) in STORES:
            edges.append(f)
            place = self.store_at(g, f)
            at = self.const_value(place[1])[1] if place else None
            if place and isinstance(at, int) and at in STACK and at + size(box) <= 0:
                yield self.gone(way, box, place[1]), tuple(edges)
                return
            way.append(box)
            v = g.source(f)[2]

    def gone(self, way: list[str], box: str, at: str) -> str:
        """value, memory -> memory: this store changes nothing for the caller, whatever is stored after it."""
        d = Diagram(2)
        start = d.graph(d.box('x86_kept', [d.box(box, [d.inputs[0], d.box(at, [])[0], d.inputs[1]])[0]]))
        n = 8 * size(box)
        last = self.folded(f'gone_{box}_{at}', start, [f'kept_stack{n}'], [], spread=False)
        if not way:
            return last
        d = Diagram(2 * len(way) + 2)
        *stores, v, m = d.inputs
        m = d.box(box, [v, d.box(at, [])[0], m])[0]
        for k, b in reversed(list(enumerate(way))):
            m = d.box(b, [*stores[2 * k:2 * k + 2], m])[0]
        past = [f'kept_store{8 * size(b)}' for b in way]
        # from the end of the program down to that store, and up again
        return self.add_lemma('_'.join(['gone', box, at, 'under', *way]), d.graph(d.box('x86_kept', [m])),
                              [*past, last, *('-' + r for r in reversed(past))])

    def first(self, up: list[tuple[int, int]]) -> Optional[tuple[str, tuple[int, ...]]]:
        """The next step to make this the first copy of a value, from the copy box right below it. None if it is."""
        top, side = up[0]
        if side == 1:
            return '-copy_comm', (top,)
        if len(up) == 1:
            return None
        inner, side = up[1]
        return ('-copy_comm', (inner,)) if side else ('copy_assoc', (top, inner))

    def uncut_loads(self, g: Graph) -> Iterator[Try]:
        """What was loaded has 64 bits, also where it is used twice."""
        for e in sorted(g.edges()):
            if str(g.edge_data(e).value) != 'x86_low64':
                continue
            up = self.copies(g, g.source(e)[0])
            f = next(iter(g.in_edges(g.source(up[0][0])[0])), None) if up else None
            if f is not None and str(g.edge_data(f).value) == 'x86_load64':
                yield self.first(up) or ('low_loaded', (f, e))
                return

    def stored_back(self, g: Graph) -> Iterator[Try]:
        """A store that writes what was loaded from the same place, where nothing wrote to that place in between."""
        def producer(v: int) -> Optional[int]:
            return next(iter(g.in_edges(v)), None)

        if names(g)['x86_memory']:               # it goes down to where the memory is handed back, or goes away
            yield from self.uncut_loads(g)
            yield from ('memory_twice', *(f'memory_{r}{n}' for r in ('stored', 'read') for n in ('', 8, 16, 32)), self.dup('x86_memory', 1))
        for e in sorted(g.edges()):
            top = self.store_at(g, e)
            if top is None:
                continue
            value = self.copies(g, g.source(e)[0])
            f = producer(g.source(value[0][0])[0] if value else g.source(e)[0])
            if f is None or str(g.edge_data(f).value) != 'x86_load64' or self.label(g, g.source(f)[0]) != top[1]:
                continue
            between, edges = [], [e]             # the last one first
            v = g.source(e)[2]
            while not self.copies(g, v) and (h := producer(v)) is not None:
                below = self.store_at(g, h)
                if below is None or not self.apart_from(*top, *below):
                    break
                between.append(below)
                edges.append(h)
                v = g.source(h)[2]
            top_of = producer(v)
            clean = top_of is not None and str(g.edge_data(top_of).value) == 'x86_memory'
            if top_of is not None and clean:
                v = g.source(top_of)[0]
                edges.append(top_of)
            one, two = self.copies(g, g.source(f)[1]), self.copies(g, v)
            if not one or not two or one[0][0] != two[0][0]:
                continue                         # they do not look at the same memory
            if step := self.together(g, g.source(f)[1], v):
                yield step
                return
            if value and (step := self.first(value)):
                yield step
                return
            if between:                          # down to the memory that was read, past the stores to other places
                yield self.swap(top, between[0]), (e, edges[1])
                return
            yield self.back(top[1], bool(value), clean), (f, *edges)
            return

    def back(self, at: str, shared: bool, clean: bool) -> str:
        """memory -> memory (, what is there): load and store the same number, maybe with x86_memory before the store."""
        d = Diagram(1)
        x = d.box('x86_load64', [d.box(at, [])[0], d.inputs[0]])[0]
        m = d.box('x86_memory', [d.inputs[0]])[0] if clean else d.inputs[0]
        m = d.box('x86_store64', [x, d.box(at, [])[0], m])[0]
        rule = 'store_back_shared' if shared else 'store_back'
        way = ['-' + self.dup(at, 0), rule]
        if clean:                                # first the load gets it too, and in the end both are rid of it
            way[1:1] = ['-memory_read', '-' + self.dup('x86_memory', 1)]
            way += [self.dup('x86_memory', 1), 'memory_twice', 'memory_read'] if shared else ['memory_twice']
        if not shared:
            way.append(self.drop(at, 0))
        return self.add_lemma(f'{rule}_{at}' + ('_clean' if clean else ''), d.graph([m, x] if shared else [m]), way)

    def repeated(self, g: Graph) -> Iterator[Try]:
        """Load only once from one place in the same memory."""
        loads: dict[tuple[str, str, int], int] = {}
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if not box.startswith('x86_load'):
                continue
            at, m = g.source(e)
            up = self.copies(g, m)
            if not up or not self.const_value(self.label(g, at))[0]:
                continue
            f = loads.setdefault((box, self.label(g, at), up[0][0]), e)
            if f != e:
                yield self.together(g, g.source(f)[1], m) or (self.once(box, self.label(g, at)), (f, e))
                return

    def once(self, box: str, at: str) -> str:
        d = Diagram(1)
        start = d.graph([d.box(box, [d.box(at, [])[0], d.inputs[0]])[0] for _ in range(2)])
        return self.add_lemma(f'once_{box}_{at}', start, ['-' + self.dup(at, 0), '-' + self.dup(box, 2)])

    def arrange_operands(self, steps: list[Step]) -> None:
        super().arrange_operands(steps)
        while found := self.unsorted(steps[-1][0]):
            rule, edges = found
            steps.append((self.apply(steps[-1][0], rule, edges[0], edges[1:]), rule))

    # --- the same with wires
    def front(self, g: Graph) -> list[Step]:
        """Put what the caller says in one place, in front of everything else: every pointer once, then copies of it."""
        steps: list[Step] = []

        def use(rule: str) -> bool:
            h = next(self.results(steps[-1][0] if steps else g, rule), None)
            if h is not None:
                steps.append((h, rule))
            return h is not None

        def all_of(rule: str) -> None:
            while use(rule):
                pass
        for box in sorted(b for b in names(g) if isinstance(p := self.meaning.get(b), Place) and p.offset):
            all_of(box + '_def')
        for i in self.numbers_of:
            all_of('-' + self.dup(f'p.{i}', 0))
        have = names(steps[-1][0] if steps else g)
        for i in self.numbers_of:
            said = self.groups.get(i)
            if said is not None and all(have[f'p.{j}'] for j in said.pointers):
                use('-' + self.together_at_once(said))
            use(f'p.{i}_def')
        self.tidy(steps[-1][0] if steps else g, steps)
        return steps

    def wired(self) -> Wires:
        """The lemmas of the proof, for diagrams with a wire for each pointer."""
        w = Wires(self, self.numbers_of)
        w.needs[self.out] = tuple(self.numbers_of)
        w.at[self.out] = self.numbers_of          # memory is the first input, and then all arguments in their order
        return w

    def shown_forms(self) -> tuple[list[Step], list[Step]]:
        """The last steps, for the new program and for what it is said to be: what the caller says goes in front."""
        return self.front(self.parts[0].body), self.front(self.whole)

    def program(self, header: str) -> str:
        w = self.wired()
        g = [self.parts[0].body, *(h for h, _ in self.front(self.parts[0].body))][-1]
        body = w.draw(g, w.places(g), tuple(self.numbers_of), self.numbers_of)
        labels = names(body)
        lines = ['# ' + h for h in header.splitlines()] + ['import lib.x86', 'import lib.x86.memory.overlap', '']
        lines += [f'gen {l} : 0 -> 1' for l in sorted(labels) if l.startswith('n.')]
        return '\n'.join([*lines, '', f'def {self.out} = {term(body)}', ''])

    def proof(self, header: str, source_module: str) -> str:
        """The proof, once more: every lemma and both theorems, about inputs instead of unknown constants."""
        new, old = self.shown_forms()
        part = self.parts[0]
        w = self.wired()
        support = [self.lifted(w, s) for s in self.support]
        gens = {n: k for n, k in self.gens.items() if not n.startswith(('a.', 'p.')) and n != self.out}
        wires = tuple(self.numbers_of)
        lines, end = w.walk((part.start, w.places(part.start)), [*part.steps, *new], wires, self.numbers_of)
        start = w.draw(part.start, w.places(part.start), wires, self.numbers_of)
        spec = self.rules[self.out + '_spec']
        away, last = w.walk((spec.rhs, w.places(spec.rhs)), old, wires, self.numbers_of)
        first = w.draw(spec.rhs, w.places(spec.rhs), wires, self.numbers_of)
        out = ['# ' + h for h in header.splitlines()] + [f'import {source_module}', f'import {self.imports[0]}', '']
        out += [f'gen {n} : {a} -> {b}' for n, (a, b) in gens.items()]
        out += [f'gen {self.out} : {len(start.inputs())} -> {len(start.outputs())}', '', *w.combs.values(), *(s for s in support if s), *w.lemmas(), '']
        out += [f'theorem {self.out}_def : {term(start)} = {term(w.draw(*end, wires, self.numbers_of))}', 'proof', '  rewrite LHS',
                *(f'    = {h} by {r}' for h, r in lines), 'qed', '']
        self.meaning_term = term(w.draw(*last, wires, self.numbers_of))
        out += [f'theorem {self.out}_meaning : {term(start)} = {self.meaning_term}', 'proof', '  rewrite LHS',
                f'    = {term(first)} by {self.out}_spec', *(f'    = {h} by {r}' for h, r in away), 'qed', '']
        return '\n'.join(out)

    def lifted(self, w: Wires, text: str) -> str:
        new = w.say(text)
        head, _, rest = new.partition(' : ')
        return '' if head.startswith('rule ') and len(set(rest.split(' = '))) == 1 else new


# ------------------------------------------------------------ two functions that do the same
class Both:
    """What was found out about two functions, as if it were one."""

    def __init__(self, left: Pointers, right: Pointers) -> None:
        self.rules = {**left.rules, **right.rules}
        self.gens = {n: k for n, k in {**left.gens, **right.gens}.items() if n not in (left.out, right.out)}
        self.boxes = {**left.prog.state.graphs, **right.prog.state.graphs}


def equality(name: str, left: Pointers, right: Pointers, modules: list[str], back: bool) -> tuple[str, str, str]:
    """A file with one theorem: both programs do the same, for every number in the place of a pointer, given only what the
    caller says. And its two sides, with the walk from the second to the first in place of the proof if `back`."""
    order = left.numbers_of
    if order != right.numbers_of:
        raise ProofFailed('the two functions have different pointers')
    ways = []
    up = left.parts[0].steps[1:]
    end = up[-1][0] if up else left.whole
    meet = left.front(end)                            # there every pointer is used once, so that the two look the same
    for side, steps in ((left, up), (right, until(right.parts[0].steps[1:], end))):
        ways.append((side.whole, side.front(side.whole), [*steps, *meet]))
    both = Both(left, right)
    w = Wires(both, order)
    support: dict[str, str] = {}
    for s in [*left.support, *right.support]:
        head = s.split(' :')[0]
        if head in (f'rule {left.out}_spec', f'rule {right.out}_spec'):
            continue
        if support.setdefault(head, s) != s:
            raise ProofFailed(f'the two proofs need different versions of {head}')
    said = [t for s in support.values() if (t := left.lifted(w, s))]
    lines = [*(f'import {m}' for m in modules), 'import lib.x86.optimize', '']
    lines += [f'gen {n} : {a} -> {b}' for n, (a, b) in both.gens.items() if not n.startswith(('a.', 'p.'))] + ['']
    lemmas = len(lines)
    wires, texts, walks = tuple(order), [], []

    def backwards(first: str, steps: list[tuple[str, str]]) -> list[tuple[str, str]]:
        """These steps from their end to their start."""
        out = []
        for h, (after, rule) in zip([first, *(h for h, _ in steps)], steps):
            if rule[0] != '-' and (known := both.rules.get(rule) or w.written(rule)) and pieces(known.rhs) > MAX_PIECES:
                # chyp would try the loose pieces in every order, so give it the whole step
                step = f'{name}_{len(lines)}'
                lines.extend([f'rewrite {step} :', f'  {h}', f'  = {after} by {rule}', ''])
                rule = step
            out.append((h, rule[1:] if rule[0] == '-' else '-' + rule))
        return out[::-1]
    for whole, first, steps in ways:                  # from what the caller says in front, to the function as it is drawn, to where they meet
        start = (whole, w.places(whole))
        text = term(w.draw(*start, wires, order))
        to_front, (g, places) = w.walk(start, first, wires, order)
        texts.append(term(w.draw(g, places, wires, order)))
        walks.append((backwards(text, to_front), w.walk(start, steps, wires, order)[0], text))
    lines[lemmas:lemmas] = [*w.combs.values(), *said, *w.lemmas(), '']
    (one, two), (left_up, left_down, left_text), (right_up, right_down, _) = texts, *walks
    if back:
        steps = [*right_up, *right_down, *backwards(left_text, left_down), *backwards(one, left_up)]
        lines += [f'rewrite {name}_back :', f'  {two}', *(f'  = {h} by {r}' for h, r in steps), '']
        return '\n'.join(lines), one, two
    lines += [f'theorem {name} : {one} = {two}', 'proof', '  rewrite LHS', *(f'    = {h} by {r}' for h, r in [*left_up, *left_down]),
              '  rewrite RHS', *(f'    = {h} by {r}' for h, r in [*right_up, *right_down]), 'qed', '']
    return '\n'.join(lines), one, two
