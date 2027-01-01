"""The files of a program directory: reading programs, and writing beside them without harm."""
from __future__ import annotations

import os
import re
import shutil
import tempfile

from .check import FileReport
from .kernel.state import module_filename
from .loader import LIBRARY, Loaded, library, load
from .runtime import deeply
from .specialize import PRELUDE


MAIN_READS = ('no.arguments', 'one.argument', 'two.arguments')          # what reads 0, 1 and 2 whole numbers for main, in process.chyp


class Problem(Exception):
    pass


class Rejected(Problem):
    """The kernel does not accept what byssus made."""


def rejected(r: FileReport, what: str) -> str:
    """Why a file that byssus made does not pass: a rule or theorem that it was given, or a mistake of its own."""
    given = [f'     {os.path.realpath(f)}:{line}: {msg}' for f, line, msg in r.errors if f != r.path]
    if given:
        return '\n'.join([f'FAIL {what} rests on something that does not hold', *given[:5]])
    taken = [m[1] for _, _, msg in r.errors if (m := re.search("'(.+)' already defined", msg))]
    name = os.path.basename(r.path).removesuffix('.chyp').removesuffix('_proof')          # the box that the proof is about may have the name of a box
    taken += [name for i in imports(r.path) if os.path.exists(there := module_filename(i, os.path.join(PRELUDE, ''))) and name in load(there).state.graphs]
    if taken:
        return f'FAIL {what} needs the name {taken[0]}, which something that it imports has already; choose another name'
    return f'FAIL the chyp kernel rejects {what}; please report this'


def loaded(path: str) -> Loaded:
    if not os.path.isfile(path):
        raise Problem(f'no such file: {path}')
    if path.endswith('.py'):
        raise Problem(f'this command takes a .chyp file, and {path} is in Python. `byssus compile` and `byssus specialize` write its Chyp beside it')
    prog = load(path)
    if prog.errors:
        raise Problem('\n'.join(f'{f}:{line}: {msg}' for f, line, msg in prog.errors))
    return prog


def ours(path: str, mark: str) -> None:
    """Never overwrite a file that somebody wrote."""
    if os.path.exists(path):
        with open(path) as f:
            if f.read(len(mark)) != mark:
                raise Problem(f'{path} exists and was not made by byssus; choose another name')


def imports(path: str) -> list[str]:
    """The files of the library that this one imports."""
    with open(path) as f:
        return re.findall(rf'^import\s+{LIBRARY}\.([\w.]+)', f.read(), re.M)


def program(path: str) -> list[str]:
    """This file and those that it imports, without the library. Every import is seen from the folder of this file."""
    folder, found, todo = os.path.dirname(path), [], [path]
    while todo:
        found.append(todo.pop(0))
        with open(found[-1]) as f:
            names = re.findall(r'^\s*import\s+([\w.]+)', f.read(), re.M)
        for name in names:
            there = module_filename(name, os.path.join(folder, ''))
            if not name.startswith(LIBRARY + '.') and os.path.exists(there) and there not in found + todo:
                todo.append(there)
    return found


def used(path: str) -> list[str]:
    """The files of the library that a program imports."""
    return sorted({name for file in program(path) for name in imports(file)})


def add_prelude(folder: str, *names: str) -> None:
    """Copy these files of the prelude, and those that they import, into a program directory.
    Those that are there stay as they are."""
    lib = library(folder)
    if os.path.exists(os.path.join(lib, 'instructions.chyp')) and not os.path.isdir(os.path.join(lib, 'x86')):
        raise Problem(f'{lib} is from an older byssus, before the files about x86-64 went to {LIBRARY}/x86/. Move it away, '
                      f'and `byssus new {folder}` makes a new one. Then copy your own rules to it')
    done: set[str] = set()
    todo = list(names)
    while todo:
        name = todo.pop()
        new, there = module_filename(name, os.path.join(PRELUDE, '')), module_filename(name, os.path.join(lib, ''))
        if name in done or not os.path.exists(new):         # a file of the user
            continue
        done.add(name)
        if not os.path.exists(there):
            os.makedirs(os.path.dirname(there), exist_ok=True)
            shutil.copy(new, there)
        todo += imports(there)


def load_with_rules(path: str, rules: str) -> Loaded:
    """The program together with a file of rules from the same directory."""
    folder = os.path.dirname(path)
    module = os.path.splitext(os.path.basename(path))[0]
    fd, both = tempfile.mkstemp('.chyp', '.byssus_', folder)
    try:
        with os.fdopen(fd, 'w') as f:
            f.write(f'import {module}\nimport {rules}\n')
        prog: Loaded = deeply(lambda: loaded(both))
        return prog
    finally:
        os.remove(both)
