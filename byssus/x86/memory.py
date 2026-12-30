"""Loads and stores: what is known about memory, for `optimize`.

This finds the places in a diagram where a law of x86/memory/laws.chyp says something, and
proves from it the rule for the addresses that are there, such as "loading 8 bytes at -8
after storing 4 bytes at -20 is loading them before". First comes a lemma for the two
sizes, in which both addresses are open. The rule for two known addresses follows by
working out that the places are apart. The chyp kernel checks all of it.
"""
from __future__ import annotations

from typing import Iterator, Optional

from ..diagram import Diagram, Unsupported, term
from ..kernel.graph import Graph
from ..kernel.matcher import find_iso
from ..kernel.rule import Rule
from ..prove import ProofFailed, Prover, Step, by_lines
from ..rewriter import Try
from .terms import first_copy
from .places import Bytes, goes_up, hidden, known_apart

MAX_LEMMA = 500                 # steps
STORES = ('x86_store8', 'x86_store16', 'x86_store32', 'x86_store64')


def size(box: str) -> int:
    """How many bytes x86_load32, x86_store32, ... work on."""
    return int(box.removeprefix('x86_load').removeprefix('x86_store')) // 8


class Memory(Prover):
    lemma_steps = 0
    said_apart: tuple[tuple[tuple[int, ...], int], ...] = ()        # what the caller says about pointers

    def bytes_at(self, at: str, box: str) -> Bytes:
        """The bytes that this box loads or stores at a known address: a number, or a Place of overlap.py."""
        v = self.const_value(at)[1]
        return ((0, v) if isinstance(v, int) else (v.pointer, v.offset)), size(box)

    def apart_from(self, one: str, a: str, two: str, b: str) -> bool:
        """Whether these boxes work on bytes that are known to be apart."""
        return known_apart(self.bytes_at(a, one), self.bytes_at(b, two), self.said_apart)

    # --- where a law can be used
    def unsorted(self, g: Graph) -> Optional[tuple[str, tuple[int, ...]]]:
        for e in sorted(g.edges()):
            top = self.store_at(g, e)
            f = next(iter(g.in_edges(g.source(e)[2])), None) if top else None
            below = self.store_at(g, f) if f is not None else None
            if top and below and f is not None:
                a, b = [self.bytes_at(at, box) for box, at in (top, below)]
                if goes_up(a, b) and self.apart_from(*top, *below):
                    return self.swap(top, below), (e, f)
        return None

    def fresh(self, memory: str, box: str, at: str) -> Optional[str]:
        """Memory that was never written reads as 0, so storing a 0 there changes nothing."""
        m = self.const_value(memory)[1]
        if self.rt.call(box, [0, self.const_value(at)[1], m]) != m:
            return None
        left, right = Diagram(0), Diagram(0)
        return self.add_rule('_'.join(['fresh', box, at, memory]), left.graph(left.box(memory, [])),
                             right.graph(right.box(box, [right.box(l, [])[0] for l in ('n.0', at, memory)])))

    def memory(self, g: Graph) -> Iterator[Try]:
        """Loads that look at a store: at the same address, or at one it does not touch."""
        turn: Optional[int] = None

        def producer(v: int) -> Optional[int]:
            return next(iter(g.in_edges(v)), None)

        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if not box.startswith('x86_load'):
                continue
            where, mem = g.source(e)
            at, store = producer(where), producer(mem)
            split = store if store is not None and str(g.edge_data(store).value) == 'copy' else None
            if split is not None:
                store = producer(g.source(split)[0])
            if at is None or store is None or not str(g.edge_data(store).value).startswith('x86_store'):
                continue
            to = producer(g.source(store)[1])
            if to is None:
                continue
            offset = self.apart(g, at)
            if offset is not None:
                rule = self.past_stack(box, offset, str(g.edge_data(store).value), str(g.edge_data(to).value),
                                       '' if split is None else 'first' if g.target(split)[0] == mem else 'second')
                if rule:
                    yield rule
                continue
            a, b = str(g.edge_data(at).value), str(g.edge_data(to).value)
            if not (self.const_value(a)[0] and self.const_value(b)[0]):
                continue
            put = str(g.edge_data(store).value)
            shared = split is not None
            same = a == b and box[len('x86_load'):] == put[len('x86_store'):]
            if not same and not self.apart_from(box, a, put, b):
                continue
            if split is not None and g.target(split)[0] != mem:
                turn = split
            elif same:
                yield self.same_place(box[len('x86_load'):], a, shared)
            else:
                yield self.other_place(box, a, put, b, shared)
        if turn is not None:
            # the rules want the load on the other side of this copy
            yield '-copy_comm', (turn,)
        yield from self.lift(g)

    def lift(self, g: Graph) -> Iterator[Try]:
        """A load that could look past a store, but reads the last of several copies of
        that memory: turn the copies until it reads the first one."""
        for e in sorted(g.edges()):
            box = str(g.edge_data(e).value)
            if not box.startswith('x86_load'):
                continue
            where, v = g.source(e)
            way: list[tuple[int, int]] = []           # the copies above the load, the last one first
            while (f := next(iter(g.in_edges(v)), None)) is not None and str(g.edge_data(f).value) == 'copy':
                way.append((f, list(g.target(f)).index(v)))
                v = g.source(f)[0]
            at = next(iter(g.in_edges(where)), None)
            place = self.store_at(g, f) if f is not None else None
            if len(way) < 2 or at is None or place is None:
                continue
            offset = self.apart(g, at)
            if offset is not None and not self.past_stack(box, offset, *place, ''):
                continue
            if offset is None:
                here = str(g.edge_data(at).value)
                same = here == place[1] and size(box) == size(place[0])
                if not self.const_value(here)[0] or not same and not self.apart_from(box, here, *place):
                    continue
            if step := first_copy(way[::-1]):
                yield '-' * step[1] + step[0], tuple(step[2])
            return

    def overwritten(self, g: Graph) -> Iterator[Try]:
        """A store makes an earlier one at the same address useless, whatever was
        stored elsewhere in between."""
        for e in sorted(g.edges()):
            top = self.store_at(g, e)
            if top is None:
                continue
            stores: list[tuple[str, str]] = []       # the ones below, the last one first
            v = g.source(e)[2]
            while (f := next(iter(g.in_edges(v)), None)) is not None and (below := self.store_at(g, f)) is not None:
                stores.append(below)
                v = g.source(f)[2]
            k = hidden(self.bytes_at(top[1], top[0]), [self.bytes_at(at, box) for box, at in stores], [(list(p), n) for p, n in self.said_apart])
            if k >= 0:
                yield self.overwrite(top, stores[:k])

    def store_at(self, g: Graph, e: int) -> Optional[tuple[str, str]]:
        box = str(g.edge_data(e).value)
        if box not in STORES:
            return None
        f = next(iter(g.in_edges(g.source(e)[1])), None)
        at = '' if f is None else str(g.edge_data(f).value)
        return (box, at) if at and self.const_value(at)[0] else None

    def looking(self, box: str, a: str, put: str, b: str, shared: bool) -> Graph:
        """value, memory -> what is loaded from a after storing the value at b (and that memory)"""
        d = Diagram(2)
        m = d.box(put, [d.inputs[0], d.box(b, [])[0], d.inputs[1]])[0]
        got = d.box(box, [d.box(a, [])[0], m])[0]
        return d.graph([got, m] if shared else [got])

    def same_place(self, bits: str, a: str, shared: bool) -> str:
        """The law asks for one shared address, so first see two equal ones as one."""
        law = 'load_stored' + ('' if bits == '64' else bits) + ('' if shared else '_last')
        return self.add_lemma(f'{law}_{a}', self.looking(f'x86_load{bits}', a, f'x86_store{bits}', a, shared),
                              ['-' + self.dup(a, 0), law])

    # --- the rules for two sizes, with open addresses: ite (are they apart?, the short way, as before)
    def test(self, d: Diagram, one: str, a: int, two: str, b: int) -> int:
        """Do these two boxes, at addresses a and b, work on bytes that are apart?"""
        return d.box('mem.apart', [a, d.value(size(one)), b, d.value(size(two))])[0]

    def load_past(self, load: str, put: str) -> str:
        """address, value, address of the store, memory"""
        def after(d: Diagram) -> int:
            a, v, b, m = d.inputs
            return d.box(load, [a, d.box(put, [v, b, m])[0]])[0]
        left, right = Diagram(4), Diagram(4)
        a, _, b, m = right.inputs
        short = right.box(load, [a, m])[0]
        return self.derived(f'{load}_past_{put}', left.graph([after(left)]),
                            right.graph(right.box('ite', [self.test(right, load, a, put, b), short, after(right)])),
                            [load + '_def', put + '_def', 'peek_past'])

    def store_past(self, top: str, below: str) -> str:
        """value, address, value of the store before, its address, memory"""
        def after(d: Diagram) -> int:
            v, a, w, b, m = d.inputs
            return d.box(top, [v, a, d.box(below, [w, b, m])[0]])[0]
        left, right = Diagram(5), Diagram(5)
        v, a, w, b, m = right.inputs
        turned = right.box(below, [w, b, right.box(top, [v, a, m])[0]])[0]
        return self.derived(f'{top}_past_{below}', left.graph([after(left)]),
                            right.graph(right.box('ite', [self.test(right, top, a, below, b), turned, after(right)])),
                            [top + '_def', below + '_def', 'poke_swap'])

    def store_over(self, put: str) -> str:
        """Of two stores at one address only the last one matters: new value, address, old value, memory"""
        left, right = Diagram(4), Diagram(4)
        v, a, w, m = left.inputs
        above, below = left.box('copy', [a], 2)
        g = left.graph(left.box(put, [v, above, left.box(put, [w, below, m])[0]]))
        v, a, w, m = right.inputs
        right.box('del', [w], 0)
        return self.derived(put + '_over', g, right.graph(right.box(put, [v, a, m])),
                            [put + '_def', put + '_def', '-' + self.dup(self.const_label(size(put)), 0), 'poke_over'])

    # --- the rules for the addresses in a diagram
    def swap(self, top: tuple[str, str], below: tuple[str, str]) -> str:
        """Stores to places that are apart can change order."""
        def two(first: int, second: int) -> Graph:
            d = Diagram(3)
            m = d.inputs[2]
            for i in (first, second):
                box, at = (top, below)[i]
                m = d.box(box, [d.inputs[i], d.box(at, [])[0], m])[0]
            return d.graph([m])
        return self.derived('_'.join(['swap', *top, *below]), two(1, 0), two(0, 1), [self.store_past(top[0], below[0])])

    def overwrite(self, top: tuple[str, str], between: list[tuple[str, str]]) -> str:
        """Bring the old store up, one place at a time, and drop it.
        new value, values stored between (last first), old value, memory -> memory"""
        def stores(d: Diagram, old: bool) -> Graph:
            new, *mid, before, m = d.inputs
            todo = [*([(top, before)] if old else []), *reversed(list(zip(between, mid))), (top, new)]
            if not old:
                todo = [*reversed(list(zip(between, mid))), (top, new)]
                d.box('del', [before], 0)
            for (box, at), v in todo:
                m = d.box(box, [v, d.box(at, [])[0], m])[0]
            return d.graph([m])
        n = len(between) + 3
        way = [self.swap(b, top) for b in reversed(between)]
        return self.derived('_'.join(['overwrite', *top, *(x for b in between for x in b)]), stores(Diagram(n), True), stores(Diagram(n), False),
                            [*way, '-' + self.dup(top[1], 0), self.store_over(top[0])])

    def other_place(self, box: str, a: str, put: str, b: str, shared: bool) -> str:
        d = Diagram(2)
        m = d.inputs[1]
        got = d.box(box, [d.box(a, [])[0], m])[0]
        right = [got, d.box(put, [d.inputs[0], d.box(b, [])[0], m])[0]] if shared else [got]
        return self.derived(f'{box}_{a}_past_{put}_{b}' + ('' if shared else '_last'), self.looking(box, a, put, b, shared), d.graph(right),
                            [*([self.dup(put, 3)] if shared else []), self.load_past(box, put)])

    # --- pointers
    def apart(self, g: Graph, e: int) -> Optional[int]:
        """How far the address made by e lies after a pointer that leads away from the stack."""
        if str(g.edge_data(e).value) == 'x86_apart':
            return 0
        if str(g.edge_data(e).value) == 'x86_add64':
            a, b = [self.label(g, v) for v in g.source(e)]
            if a == 'x86_apart' and self.const_value(b)[0]:
                return int(self.const_value(b)[1])
        return None

    def past_stack(self, box: str, offset: int, put: str, at: str, shared: str) -> Optional[str]:
        """What is read from the caller's data does not depend on a store to the stack.
        `shared` says which end of a copy of the memory is read, if it is copied."""
        known, y = self.const_value(at)
        if not known or not -2**62 <= y <= -(int(put[len('x86_store'):]) // 8) or not 0 <= offset < 2**62:
            return None

        def load(d: Diagram, m: int) -> int:
            p = d.box('x86_apart', [d.inputs[0]])[0]
            if offset:
                p = d.box('x86_add64', [p, d.box(self.const_label(offset), [])[0]])[0]
            return d.box(box, [p, m])[0]
        left, right = Diagram(3), Diagram(3)
        m = left.box(put, [left.inputs[1], left.box(at, [])[0], left.inputs[2]])[0]
        out = [load(right, right.inputs[2])]
        if not shared:
            ends = [load(left, m)]
        else:
            one, two = left.box('copy', [m], 2)
            ends = [load(left, one), two] if shared == 'first' else [load(left, two), one]
            out.append(right.box(put, [right.inputs[1], right.box(at, [])[0], right.inputs[2]])[0])
        way = [*([self.dup(put, 3)] if shared else []), *([] if offset else ['pointer_as_sum']), self.load_past(box, put)]
        return self.derived(f'{box}_apart_{offset}_past_{put}_{at}' + ('_' + shared if shared else '_last'),
                            left.graph(ends), right.graph(out), way, [] if offset else ['pointer_as_sum'])

    # --- how a rule follows from others
    def derived(self, name: str, left: Graph, right: Graph, by: list[str], end: Optional[list[str]] = None) -> str:
        """Prove left = right: these rules once each, at any places that work, and then whatever can be
        worked out. On the right, loads and stores are opened if they are on the left, or the rules of `end` used."""
        if name in self.rules:
            return name
        if 'peek_past' not in self.rules:
            raise Unsupported('lib/x86/optimize.chyp is from an older byssus: it needs `import lib.x86.memory.laws`')
        self.need_gens(left)
        self.need_gens(right)
        opened: list[Step] = [(right.copy(), '')]
        for rule in end if end is not None else [r for r in dict.fromkeys(by) if r.startswith('x86_') and r.endswith('_def')]:
            while (h := next(self.results(opened[-1][0], rule), None)) is not None:
                opened.append((h, rule))
                if end is not None:
                    break
        self.tidy(opened[-1][0], opened)
        for steps in self.ways(left, by):
            while (step := self.work_out(steps[-1][0])) is not None:
                steps.append(step)
                if len(steps) > MAX_LEMMA:
                    raise ProofFailed(f'{name}: the proof does not end')
            self.tidy(steps[-1][0], steps)
            if find_iso(steps[-1][0], opened[-1][0]):
                break
        else:
            raise ProofFailed(f'{name}: {", ".join(by)} do not lead from {term(left)} to {term(right)}')
        steps += [(before, rule[1:] if rule[0] == '-' else '-' + rule) for (before, _), (_, rule) in reversed(list(zip(opened, opened[1:])))]
        for h, _ in steps:
            self.need_gens(h)
        self.rules[name] = Rule(left.copy(), right.copy(), name)
        self.support.append(f'rewrite {name} :\n  {term(left)}' + by_lines(steps, together=self.erase_together))
        self.lemma_steps += len(steps)
        return name

    def ways(self, g: Graph, by: list[str]) -> Iterator[list[Step]]:
        """Every way to apply these rules, one after the other."""
        if not by:
            yield []
            return
        for h in self.results(g, by[0]):
            for rest in self.ways(h, by[1:]):
                yield [(h, by[0]), *rest]

    def work_out(self, g: Graph) -> Optional[Step]:
        """Decide a test about places, or copy or drop what is in its way."""
        have = {str(g.edge_data(e).value) for e in g.edges()}
        tries = ['ite_1', 'copy_del_l', 'copy_del_r'] if have & {'ite', 'del'} else []
        for e in sorted(g.edges()):
            box, before = str(g.edge_data(e).value), [self.label(g, v) for v in g.source(e)]
            known = [self.const_value(l) for l in before]
            if box in ('mem.apart', 'mem.on.stack', 'mem.size') and all(k for k, _ in known):
                tries.insert(0, self.result_of(box, [v for _, v in known]))
            elif box == 'del' and before[0] not in ('', 'copy'):
                tries.append(self.drop(before[0], len(g.source(next(iter(g.in_edges(g.source(e)[0])))))))
            elif box == 'copy' and (known[0][0] or before[0] == 'x86_apart' or before[0] == 'x86_add64'):
                tries.append(self.dup(before[0], len(g.source(next(iter(g.in_edges(g.source(e)[0])))))))
        if {'x86_apart', 'mem.apart'} <= have and 'mem.on.stack' not in have:
            tries.append('pointer_apart')
        for rule in tries:
            if (h := next(self.results(g, rule), None)) is not None:
                return h, rule
        return None
