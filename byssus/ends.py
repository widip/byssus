"""Which programs are known to end.

A program that calls itself is known to end when every call to itself gets a smaller input: a
part of a pair, a number above 0 made smaller, or a count that goes up to a fixed number. Several
inputs may take turns, as in Ackermann's function. This follows the inputs through the program
without running it. Whatever is not recognized counts as "not known to end", so the answer can be
too careful. It is not careful about programs that arrive as inputs: a program that runs one of its
inputs is taken to end if that input does. Only giving a program to itself is noticed.
"""
from __future__ import annotations

import sys
from typing import Any, Callable, Collection, Iterable, Iterator

from . import follow
from .backed import as_list, items
from .folds import known
from .kernel.graph import Graph
from .loader import Translator, components, erased, prim_name
from .values import Name

Path = tuple[int, ...]
WHY = ('', 'calls itself, and its input is not seen to get smaller', 'gives a program to itself', '', 'runs a program from deep inside its input',
       'runs a program that is only known while running', 'goes over a shape that is not one of those in lib/pure/fold.chyp',
       'is a recursion on a value that is not known to have its shape', 'leaves the whole program', 'is too large to follow')
RECURSIONS = {'pure.type.of': 1, 'pure.fold.of': 2, 'pure.recr.of': 2, 'pure.foldl': 3, 'pure.induct.program': 4, 'pure.recur.program': 5}
SHAPES = 'pure.shape.list', 'pure.shape.number'


def names(c: Any) -> Iterator[str]:
    """Every definition that some code mentions, called or quoted. A part that is used in several places is read once."""
    todo, seen = [c], set()
    while todo:
        x = todo.pop()
        if isinstance(x, Name):
            yield x.name
        elif type(x) is tuple and id(x) not in seen:
            seen.add(id(x))
            todo += x


# ------------------------------------------------------------ to follow.py and back: names are numbers there, and tuples are lists

class Numbers:
    """A number for each definition, from 1, and for each reason that was a text already."""

    def __init__(self) -> None:
        self.of: dict[str, int] = {}
        self.names = ['']
        self.said: list[str] = []
        self.made: dict[int, Any] = {}           # a part of the code that is used in several places stays one part
        self.keep: list[Any] = []                # so that no id is used twice
        self.shapes = (self.name(SHAPES[0]), self.name(SHAPES[1]))

    def name(self, n: str) -> int:
        if n not in self.of:
            self.of[n] = len(self.names)
            self.names.append(n)
        return self.of[n]

    def code(self, c: Any) -> Any:
        if isinstance(c, Name):
            return ('name', self.name(c.name))
        if type(c) is not tuple:
            return c
        if id(c) not in self.made:
            self.keep.append(c)
            self.made[id(c)] = (('recursion', (RECURSIONS[c[1][0]], as_list(self.name(s) for s in sorted(c[1][1])))) if c[0] == 'recursion'
                                else (self.code(c[0]), self.code(c[1])))
        return self.made[id(c)]

    def codes(self, codes: dict[str, Any]) -> Any:
        return as_list((self.name(n), self.code(c)) for n, c in codes.items())

    def reason(self, why: str) -> Any:
        """A reason that ends.py gave before. If it says already which call it is about, it stays as it is."""
        self.said.append(why)
        return (-1 if ', which ' in why else 0, (len(WHY) + len(self.said) - 1, 0))

    def text(self, why: Any) -> str:
        if not why:
            return ''
        n, (which, name) = why
        t = f'{self.names[name]} has no meaning here' if which == 3 else WHY[which] if which < len(WHY) else self.said[which - len(WHY)]
        return f'calls {self.names[n]}, which {t}' if n > 0 else t


def paths(l: Any) -> set[Path]:
    """Here the first step comes first."""
    return {tuple(reversed(items(p))) for p in items(l)}


def path(p: Path) -> Any:
    return as_list(reversed(p))


def deeply(ask: Callable[..., Any], *args: Any) -> Any:
    """The answer, or None if something is too deep to follow."""
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 15000))
    try:
        return ask(*args)
    except RecursionError:
        return None
    finally:
        sys.setrecursionlimit(limit)


# ------------------------------------------------------------ all definitions

def not_known_to_end(codes: dict[str, Any], only_calls: bool = False) -> dict[str, str]:
    """The definitions that are not known to end by themselves, and why."""
    uses = {n: {m for m in names(c) if m in codes} for n, c in codes.items()}
    comp, cyclic = components(uses)
    rings: dict[int, set[str]] = {}
    for n in codes:
        if n in cyclic:
            rings.setdefault(comp[n], set()).add(n)
    found = {}
    if rings:
        # a definition outside a ring is followed too, so all that a ring uses is there
        for ring, ends in zip(rings.values(), deeply(ring_ends, reached(codes, uses, cyclic), list(rings.values())) or [0] * len(rings)):
            if not ends:
                found.update(dict.fromkeys(ring, WHY[1]))
    if not only_calls:
        others = [n for n in codes if n not in cyclic]
        found.update({n: WHY[2] for n, itself in zip(others, deeply(give_themselves, [codes[n] for n in others]) or []) if itself})
    return found


def ring_ends(codes: dict[str, Any], rings: list[set[str]]) -> list[int]:
    to = Numbers()
    return items(follow.rings(to.codes(codes), as_list(as_list(to.name(n) for n in sorted(r)) for r in rings)))


def give_themselves(codes: list[Any]) -> list[int]:
    to = Numbers()
    return items(follow.selves(as_list(map(to.code, codes))))


def reached(codes: dict[str, Any], uses: dict[str, set[str]], first: Iterable[str]) -> dict[str, Any]:
    seen = set(first)
    todo = list(seen)
    while todo:
        new = uses[todo.pop()] - seen
        seen |= new
        todo += new
    return {n: c for n, c in codes.items() if n in seen}


# ------------------------------------------------------------ programs that may be erased

def erasable(codes: dict[str, Any], hidden: dict[str, Any]) -> tuple[dict[str, str], dict[str, set[Path]]]:
    """The definitions that are not known to end, and why, and for the others the places in their input that they run
    as a program. Where there are any, it ends only if that program does.

    `hidden` has, for each definition that throws away results inside, a program that gives those too:
    they are not worked out when it runs, but a proof can open the definition and find them."""
    bad = not_known_to_end({**codes, **hidden}, only_calls=True)         # a definition may erase a call to itself
    found = deeply(all_erasable, codes, hidden, bad)
    if found is None:
        return dict.fromkeys(codes, WHY[9]), {n: set() for n in codes}
    return found[0], found[1]


def all_erasable(codes: dict[str, Any], hidden: dict[str, Any], bad: dict[str, str]) -> tuple[dict[str, str], dict[str, set[Path]]]:
    to = Numbers()
    defs = as_list((to.name(n), (to.code(c), to.code(hidden[n]) if n in hidden else 0)) for n, c in codes.items())
    found = items(follow.erasable(defs, as_list((to.name(n), (0, (1, 0))) for n in bad), to.shapes))
    return ({n: to.text(why) for n, (_, (why, _)) in zip(codes, found) if why}, {n: paths(needs) for n, (_, (_, needs)) in zip(codes, found)})


def look(code: Any, codes: dict[str, Any], known: dict[str, set[Path]], bad: dict[str, str], run: bool = False) -> tuple[set[Path], str]:
    """What has to end for this code to end. With `run`, its result is a program, and is run on something unknown."""
    here: dict[str, Any] = {}
    todo = list(names(code))
    while todo:                                  # what it uses, up to what is known not to end
        n = todo.pop()
        if n in codes and n not in here:
            here[n] = codes[n] if n not in bad else ('id', 0)
            todo += names(here[n])
    return deeply(seen, code, here, known, bad, run) or (set(), WHY[9])


def seen(code: Any, codes: dict[str, Any], known: dict[str, set[Path]], bad: dict[str, str], run: bool) -> tuple[set[Path], str]:
    to = Numbers()
    needs, why = follow.look(to.code(code), int(run), to.codes(codes), as_list((to.name(n), to.reason(bad[n])) for n in codes if n in bad),
                             as_list((to.name(n), as_list(map(path, known[n]))) for n in codes if known.get(n)), to.shapes)
    return paths(needs), to.text(why)


def opened(g: Graph, defs: Collection[str] = ()) -> Graph:
    """The same boxes, giving also what they erase. A box without an output gives something here, so that one sees that it runs: that needs its definition."""
    g = g.copy()
    gone = []
    for e in [e for e in g.edges() if not g.target(e)]:
        name, given = str(g.edge_data(e).value), list(g.source(e))
        g.remove_edge(e)
        if name in defs:
            out = g.add_vertex()
            g.add_edge(given, [out], name)
            gone.append(out)
        else:
            gone += given
    have = {*g.inputs(), *g.outputs()}
    g.set_outputs([*g.outputs(), *(v for v in dict.fromkeys(gone) if v not in have)])
    return g


def only(g: Graph, wires: list[int]) -> Graph:
    """The part of a diagram that makes these wires."""
    g = g.copy()
    above, todo = set(), list(wires)
    while todo:
        for e in g.in_edges(todo.pop()):
            if e not in above:
                above.add(e)
                todo += g.source(e)
    for e in list(g.edges()):
        if e not in above:
            g.remove_edge(e)
    g.set_outputs(wires)
    return g


def throws_away(defs: dict[str, Graph], g: Graph) -> list[int]:
    """The boxes of this diagram that no output needs, and that may do something else than give a result."""
    return [e for e in erased(g) if (l := str(g.edge_data(e).value)) in defs or prim_name(l) in ('run', 'stop', 'checked')]


def not_to_be_left_out(tr: Translator, codes: dict[str, Any],
                       ) -> tuple[dict[str, set[int]], dict[str, str], dict[str, set[Path]]]:
    """The boxes in each definition whose result is erased, but that are not known to end: calls, programs that are run,
    and `stop`. Whatever runs the definition has to run them too. If there are any, also what `erasable` says."""
    found: dict[str, list[int]] = {}
    for name, g in tr.defs.items():
        runs = throws_away(tr.defs, g)
        if runs and name in codes:
            found[name] = runs
    if not found:
        return {}, {}, {}
    # here all that is erased runs: what a definition leaves out isn't known yet, and the ones that call it have to see it
    codes = {**codes, **{n: tr.translate(n, tr.defs[n], es) for n, es in found.items()}, **known(tr.defs)}
    alone = {(n, e): one_alone(tr, n, e) for n, es in found.items() for e in es}
    # a definition is as good as the boxes that it erases
    bad, needs = erasable(codes, {n: ('fork', (codes[n], both([alone[n, e] for e in es]))) for n, es in found.items()})
    out = {}
    for n, es in found.items():
        if stay := {e for e in es if any(look(alone[n, e], codes, needs, bad))}:
            out[n] = stay
    return out, bad, needs


def one_alone(tr: Translator, name: str, e: int) -> Any:
    """The program of one box of a definition, and of what it needs."""
    g = tr.defs[name]
    if g.target(e):
        return tr.translate(name, only(g, list(g.target(e))))
    box = only(g, list(g.source(e)))
    box.add_edge(list(g.source(e)), [], str(g.edge_data(e).value))
    box.set_outputs([])
    return tr.translate(name, opened(box, tr.defs))


def both(cs: list[Any]) -> Any:
    c = cs[-1]
    for a in reversed(cs[:-1]):
        c = ('fork', (a, c))
    return c
