"""Loops that were made and proved before, on this computer, so that they don't have to be made again.

A loop is saved with its proof under a hash of all that the proof depends on. Forgetting them is safe:
`~/.cache/byssus` can be deleted.
"""
from __future__ import annotations

import glob
import hashlib
import json
import os

from .accumulate import MADE, write_loop
from .diagram import term
from .files import ours
from .loader import Loaded, library

HERE = os.path.dirname(os.path.abspath(__file__))
KEPT = 10_000                   # loops; the oldest are forgotten


def cache(name: str) -> str:
    return os.path.join(os.environ.get('XDG_CACHE_HOME') or os.path.expanduser('~/.cache'), 'byssus', name)


def digest(*paths: str) -> bytes:
    h = hashlib.sha256()
    for path in paths:
        with open(path, 'rb') as f:
            h.update(hashlib.sha256(f.read()).digest())
    return h.digest()


def key(prog: Loaded, source: str, name: str, out: str) -> str:
    """Byssus itself, the library, the other files that are imported, and from the file of `name` its rules and the
    definitions that `name` reaches. So a change to one definition only asks for the loops that use it."""
    lib = library(os.path.dirname(source))
    files = {os.path.realpath(f) for f in [*glob.glob(os.path.join(HERE, '**', '*.py'), recursive=True),
                                           *glob.glob(os.path.join(lib, '**', '*.chyp'), recursive=True),
                                           *(f for f, _ in prog.state.imported if os.path.exists(f))]}
    todo, reached = [name], {name}
    boxes = set()
    while todo:
        g = prog.defs[todo.pop()]
        for e in g.edges():
            box = str(g.edge_data(e).value)
            boxes.add((box, len(g.source(e)), len(g.target(e))))
            box = box.removeprefix('quote.')
            if box in prog.defs and box not in reached:
                reached.add(box)
                todo.append(box)
    rules = [(r, term(prog.state.rules[r].lhs), term(prog.state.rules[r].rhs)) for r in prog.state.stated if prog.state.where[r][0] == source]
    text = repr((name, out, os.path.basename(source), [(n, term(prog.defs[n])) for n in sorted(reached)], sorted(boxes), rules))
    return hashlib.sha256(digest(*sorted(files - {os.path.realpath(source)})) + text.encode()).hexdigest()


def saved_loop(prog: Loaded, source: str, name: str, out: str, folder: str) -> tuple[dict[str, str], dict[str, str], str, bool]:
    """As `write_loop`: the files, the programs that got a new version, and what was proved. And whether it was saved before."""
    place = os.path.join(cache('loops'), key(prog, source, name, out))
    if os.path.exists(place):
        with open(place) as f:
            texts, pending, meaning = json.load(f)
        os.utime(place)
        paths = {end: os.path.join(folder, out + end) for end in texts}
        for end, path in paths.items():
            ours(path, MADE)
            with open(path, 'w') as f:
                f.write(texts[end])
        return paths, pending, meaning, True
    o, paths, meaning = write_loop(source, name, out, folder)
    texts = {}
    for end, path in paths.items():
        with open(path) as f:
            texts[end] = f.read()
    os.makedirs(cache('loops'), exist_ok=True)
    new = f'{place}.{os.getpid()}'
    with open(new, 'w') as f:
        json.dump((texts, o.pending, meaning), f)
    os.replace(new, place)
    kept = sorted((os.path.join(cache('loops'), n) for n in os.listdir(cache('loops'))), key=os.path.getmtime)
    for old in kept[:-KEPT]:
        os.remove(old)
    return paths, o.pending, meaning, False
