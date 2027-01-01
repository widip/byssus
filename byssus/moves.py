"""Work on a proof as a diagram: what it looks like now, which laws match and where, and one step more.

The proof file is the only state. The diagram "now" is the last one of a `rewrite`, or its first when it has no
steps. A move is one use of one rule, forwards or backwards, found by Chyp's own matcher. Taking it adds the line
`= TERM by RULE` to the file, which `byssus check` then judges like any other.
"""
from __future__ import annotations

import argparse
import functools
import os
import re
from dataclasses import dataclass, field
from typing import Callable, Iterable, Optional

from . import languages, last_steps
from .diagram import term
from .files import Problem, loaded
from .kernel.graph import Graph
from .kernel.matcher import find_iso, match_rule
from .kernel.parser import GRAMMAR
from .kernel.parts import RewritePart
from .kernel.rewrite import dpo
from .loader import Loaded


@dataclass
class Move:
    rule: str                    # with a - when it is used from right to left
    boxes: tuple[int, ...]       # the boxes of the diagram that it replaces, by their numbers in `numbered`
    result: Graph
    made: set[int]               # the boxes that it puts there
    done: bool = False           # it gives the goal
    drawing: str = ''            # the language of languages.py in which it gives the same drawing as the goal
    places: list[tuple[int, ...]] = field(default_factory=list)      # all the choices of boxes that give this result


@dataclass
class Work:
    prog: Loaded
    name: str
    now: Graph
    end: int                     # where the next step goes in the text
    sequence: int
    steps: int
    start: int                   # where the proof starts in the text
    goal: Optional[Graph]


def work(path: str, name: str, goal: str = '') -> Work:
    prog = loaded(path)
    parts = [p for p in prog.state.parts if isinstance(p, RewritePart) and p.name == name]
    if not parts and name in prog.defs:                     # a program: everything in the file may be used on it
        return Work(prog, name, prog.defs[name], -1, prog.state.sequence + 1, 0, 0, None)
    if not parts:
        raise Problem(f'{path} has no `rewrite {name}`. Start one with only its left side: rewrite {name} : DIAGRAM')
    last = parts[-1]
    now = last.lhs if last.stub else last.rhs
    if now is None:
        raise Problem(f'the last step of {name} has no diagram')
    return Work(prog, name, now, last.end, last.sequence, 0 if last.stub else len(parts), parts[0].start, read(prog, goal) if goal else None)


def openable(w: Work) -> set[str]:
    """The definitions that the proof may open, but for those that reach themselves, which have no end."""
    defs, st = w.prog.defs, w.prog.state
    parts = {n: {str(g.edge_data(e).value).removeprefix('quote.') for e in g.edges()} & defs.keys() for n, g in defs.items()}

    def turns(name: str) -> bool:
        seen: set[str] = set()
        todo = [name]
        while todo:
            new = parts[todo.pop()] - seen
            seen |= new
            todo += new
        return name in seen
    return {n for n in defs if n + '_def' in st.rules and st.rule_sequence.get(n + '_def', w.sequence) < w.sequence and not turns(n)}


def unfolded(w: Work, g: Graph, names: set[str], limit: int = 200) -> Graph:
    """The diagram with these definitions opened. It stops at `limit` boxes."""
    while g.num_edges() < limit:
        name = next((str(g.edge_data(e).value) for e in g.edges() if str(g.edge_data(e).value) in names), '')
        match = next(iter(match_rule(w.prog.state.rules[name + '_def'], g)), None) if name else None
        if match is None:
            break
        g = next(iter(dpo(w.prog.state.rules[name + '_def'], match))).codomain
    return g


def drawings(w: Work) -> Callable[[Graph], str]:
    """Tells in which of Selinger's languages a diagram is the same drawing as the goal: 'center' if only laws of the dots are missing, 'computer'
    if it takes laws that move boxes through them too, both with the definitions opened, '' if it needs a law about what the boxes do. Only laws that this proof may use count."""
    goal = w.goal
    if goal is None:
        return lambda g: ''
    known = languages.laws(w.prog, w.sequence)
    names = openable(w)
    there = unfolded(w, goal, names)

    def drawing(g: Graph) -> str:
        here = unfolded(w, g, names)
        return next((x for x in ('center', 'computer') if languages.same(here, there, x, known)), '')
    return drawing


def read(prog: Loaded, text: str) -> Graph:
    """A diagram written with the names of the file."""
    word, st = '_goal_', prog.state
    before = len(st.errors)
    st.transform(GRAMMAR.parse(f'let {word} = {text}'))
    if len(st.errors) > before or word not in st.graphs:
        raise Problem(f'not a diagram of this file: {text}: ' + '; '.join(m for _, _, m in st.errors[before:]))
    return st.graphs.pop(word)


def numbered(g: Graph) -> dict[int, int]:
    """Boxes get numbers from left to right: a box comes after those that it needs."""
    maker = {v: e for e in g.edges() for v in g.target(e)}
    out: dict[int, int] = {}
    left = sorted(g.edges())
    while left:
        ready = [e for e in left if all(maker[v] in out for v in g.source(e) if v in maker)]
        for e in ready:
            out[e] = len(out) + 1
        left = [e for e in left if e not in out]
    return out


def text_picture(g: Graph) -> str:
    """The diagram as a table: one line for each box, with the wires that go in and out."""
    number = numbered(g)
    wire: dict[int, str] = {v: f'in{i}' for i, v in enumerate(g.inputs(), 1)}
    lines = []
    for e in number:
        for v in g.target(e):
            wire[v] = f'w{sum(name.startswith("w") for name in wire.values()) + 1}'
        ins, outs = ' '.join(wire[v] for v in g.source(e)), ' '.join(wire[v] for v in g.target(e))
        lines.append(f'  [{number[e]}] {g.edge_data(e).value} : {ins or "nothing"} -> {outs or "nothing"}')
    return '\n'.join([*lines, '  out: ' + (' '.join(wire[v] for v in g.outputs()) or 'nothing')])


HELPERS = re.compile(r'^# Helpers(?:, except ([^:]*))?:', re.M)      # at the top of a library file with laws that are there for the proofs of other files
IMPORT = re.compile(r'^import\s+([\w.]+)', re.M)


@functools.lru_cache(maxsize=None)
def top(path: str) -> tuple[Optional[set[str]], list[str]]:
    """The laws that a file of helpers offers all the same (None: this is no such file), and what the file imports."""
    with open(path, encoding='utf-8') as f:
        text = f.read()
    mark = HELPERS.search(text, 0, 4000)
    return set(re.split(r',\s*', mark[1] or '')) if mark else None, IMPORT.findall(text)


def offered(w: Work) -> set[str]:
    """The rules that `moves` shows without being asked. Those of a file of helpers, and of what only such files import, are left out,
    unless the program itself imports the file."""
    st = w.prog.state
    todo, seen = [(w.prog.path, True)], set()
    while todo:
        path, named = todo.pop()
        if path in seen or top(path)[0] is not None and not named:
            continue
        seen.add(path)
        todo += [(q, path == w.prog.path) for q in map(st.module_path, top(path)[1]) if os.path.exists(q)]
    out = set()
    for name in st.rules:
        path = (st.where.get(name) or st.first.get(name) or st.first.get(name.removesuffix('_def')) or ('', 0))[0]
        if not path or path in seen or name in (top(path)[0] or ()):
            out.add(name)
    return out


def moves(w: Work, near: Iterable[int] = (), only: Iterable[str] = (), anywhere: bool = False) -> list[Move]:
    """Every use of a rule that the proof may use here, each result once. `near`: only those that replace all these
    boxes. A side that is only wires fits on every wire, so such a rule is left out unless it is named, or `anywhere`."""
    st, number = w.prog.state, numbered(w.now)
    near, only = set(near), set(only)
    out: list[Move] = []
    shown = offered(w)
    for name, sequence in st.rule_sequence.items():
        if sequence >= w.sequence or name not in st.rules or name not in shown and not {name, '-' + name} & only:
            continue
        for back in (False, True):
            expr = '-' * back + name
            if only and expr not in only or back and not st.rules[name].equiv:
                continue
            rule = st.rules[name].converse() if back else st.rules[name]
            if not rule.lhs.num_edges() and not anywhere and expr not in only:
                continue
            for match in match_rule(rule, w.now):
                boxes = tuple(sorted(number[e] for e in match.edge_map.values()))
                for m in dpo(rule, match):
                    if find_iso(m.codomain, w.now):
                        continue
                    same = next((o for o in out if o.rule.removeprefix('-') == name and find_iso(o.result, m.codomain)), None)
                    if same:
                        same.places.append(boxes)
                        continue
                    done = w.goal is not None and find_iso(m.codomain, w.goal) is not None
                    out.append(Move(expr, boxes, m.codomain, set(m.edge_map.values()), done, places=[boxes]))
    for o in out:
        o.boxes = next((p for p in o.places if near <= set(p)), ())
    out = [o for o in out if o.boxes or not near]
    drawing = drawings(w)
    for o in out:
        o.drawing = drawing(o.result)
    # what finishes the proof first, then what gives the drawing of the goal, then what makes the diagram smaller
    return sorted(out, key=lambda m: (not m.done, ('center', 'computer', '').index(m.drawing), m.result.num_edges()))


def rest(w: Work) -> list[Move]:
    """The moves that are left, when the diagram is the same drawing as the goal."""
    if w.goal is None:
        raise Problem('--finish needs the goal: add --to DIAGRAM')
    if not drawings(w)(w.now):
        raise Problem('this is another drawing than the goal, so a law about what the boxes do is missing, and --finish only copies, erases and opens definitions. '
                      'Without --finish you see the rules that fit')
    st = w.prog.state
    rules = {n: st.rules[n] for n, at in st.rule_sequence.items() if at < w.sequence and n in st.rules}
    steps = last_steps.finish(w.now, w.goal, rules, openable(w))
    if steps is None:
        raise Problem('the same drawing as the goal, but no way was found with the rules that the file imports'
                      + '. Add `import lib.laws`' * ('copy_add' not in rules) + '. Take a move marked "same drawing", and try again')
    return [Move(rule, (), g, set()) for rule, g in steps]


def take(w: Work, move: Move) -> str:
    """Write the move into the file, and give the line."""
    if w.end < 0:
        raise Problem(f'{w.name} is a definition. To rewrite it, start a proof: rewrite {w.name}_same : {w.name}')
    with open(w.prog.path, encoding='utf-8') as f:
        text = f.read()
    line = f'  = {term(move.result)} by {move.rule}'
    with open(w.prog.path, 'w', encoding='utf-8') as f:
        f.write(text[:w.end].rstrip() + '\n' + line + text[w.end:])
    return line.strip()


def undo(w: Work) -> None:
    """Take the last step out of the file."""
    parts = [p for p in w.prog.state.parts if isinstance(p, RewritePart) and p.name == w.name]
    if w.end < 0 or not w.steps:
        raise Problem(f'{w.name} has no steps')
    with open(w.prog.path, encoding='utf-8') as f:
        text = f.read()
    # the first part starts with the statement itself, so look for the end of what its left side says
    start = parts[-1].start if len(parts) > 1 else text.rindex('=', 0, parts[-1].term_pos[0])
    with open(w.prog.path, 'w', encoding='utf-8') as f:
        f.write(text[:start].rstrip() + text[parts[-1].end:])


def arguments(ap: argparse.ArgumentParser) -> None:
    ap.add_argument('file')
    ap.add_argument('name', help='a `rewrite` or a `def` of the file')
    ap.add_argument('--to', default='', metavar='DIAGRAM', help='what the proof should reach; the move that does is marked')
    ap.add_argument('--near', default='', metavar='BOXES', help='only moves that replace all these boxes, such as 2,3')
    ap.add_argument('--by', action='append', default=[], metavar='RULE', help='only this rule; --by=-RULE for backwards')
    ap.add_argument('--anywhere', action='store_true', help='also rules that put boxes on a bare wire')
    ap.add_argument('--take', type=int, metavar='N', help='write move N of this list into the file')
    ap.add_argument('--finish', action='store_true', help='with --to: write the steps that are left, if they only copy, erase and open definitions')
    ap.add_argument('--page', action='store_true', help='open it as a page, to choose boxes and rules with the mouse')
    ap.add_argument('--limit', type=int, default=30, help='how many moves to show (default: 30)')


LEFT = {'center': 'The same drawing as the goal, up to its dots: what is left is laws of copy and del (copy_assoc, copy_comm, copy_del_l...) and definitions.',
        'computer': 'The same drawing as the goal once boxes move through the dots: what is left is laws that copy or erase a box (copy_add, del_add... '
                    'in lib.laws), laws of copy and del, and definitions.',
        '': 'Another drawing than the goal: it needs a law about what the boxes do, or the definition of a program that calls itself. After a move marked "same drawing", only copying, erasing and definitions are left.'}


def show(a: argparse.Namespace) -> int:
    if a.page:
        from .board import serve
        return serve(a.file, a.name, a.to)
    w = work(a.file, a.name, a.to)
    finished = w.goal is not None and find_iso(w.now, w.goal) is not None
    if a.finish and not finished:
        steps = rest(w)
        for move in steps:
            take(w, move)
            w = work(a.file, a.name, a.to)
        print(f'wrote {len(steps)} step{"s" * (len(steps) != 1)}: ' + ', '.join(m.rule for m in steps))
        finished = find_iso(w.now, w.goal) is not None if w.goal else False
    found = [] if finished else moves(w, [int(n) for n in a.near.split(',') if n], a.by, a.anywhere)
    if a.take is not None and not finished:
        if not 1 <= a.take <= len(found):
            raise Problem(f'there is no move {a.take}: there are {len(found)}')
        print('wrote ' + take(w, found[a.take - 1]))
        finished = found[a.take - 1].done
        w = work(a.file, a.name, a.to)
        found = moves(w)
    if finished:
        print(f'{a.name} reaches it after {w.steps} steps. Now: byssus check {a.file}')
        return 0
    print(f'{a.name}{f", after {w.steps} steps" * (w.end >= 0)}: {term(w.now)}\n{text_picture(w.now)}\n{LEFT[drawings(w)(w.now)] + chr(10) if w.goal else ""}{len(found)} move{"s" * (len(found) != 1)}')
    for i, m in enumerate(found[:a.limit], 1):
        on = ','.join(map(str, m.boxes)) or 'a wire'
        print(f'  {i}. {m.rule} on {on}{"  REACHES IT" if m.done else "  same drawing" if m.drawing else ""}\n       {term(m.result)}')
    if len(found) > a.limit:
        print(f'  and {len(found) - a.limit} more: narrow them with --near or --by')
    if not found:
        print('  No imported rule fits here. The rule may be in another file of lib/, or the step before went the wrong way.')
    return 0
