"""Run a program, or a directory with the files of one, without anything else in it: no library, no build step.

The file with the `main` and those that it imports are copied to ~/.cache/byssus/programs with the library beside them, and compiled there. The next time, the program
that is there is started right away, unless a file or byssus itself has changed. The directory is not touched."""
from __future__ import annotations

import contextlib
import glob
import hashlib
import io
import os
import platform
import re
import shutil
import sys
import tempfile
from typing import Callable, Iterator

from .check import chyp_files
from .files import Problem, add_prelude, loaded, program, used
from .loader import LIBRARY
from .python.files import Source, readable
from .rewriter import names
from .saved import HERE, cache, digest
from .x86.build import BUILD, compile_program

KEPT = 30                        # programs; the oldest are forgotten
MAIN = re.compile(r'^\s*def\s+main(?![\w.])', re.M)


def has_main(path: str) -> bool:
    with open(path) as f:
        return bool(MAIN.search(f.read()))


def main_file(target: str) -> str:
    """The file with the `main` of a program: this file, or the one in this directory."""
    if os.path.isfile(target):
        if not has_main(target):
            raise Problem(f'{target} has no `def main`, so say which definition to run: byssus run {target} NAME INPUT...')
        return os.path.abspath(target)
    if not os.path.isdir(target):
        raise Problem(f'no such file or directory: {target}')
    folder = os.path.abspath(target)
    found = [f for f in sorted(glob.glob(os.path.join(glob.escape(folder), '*.chyp'))) if has_main(f)]
    named = [f for f in found if os.path.splitext(os.path.basename(f))[0] in ('main', os.path.basename(folder))]
    if len(found) == 1 or len(named) == 1:
        return (named or found)[0]
    if not found:
        raise Problem(f'no .chyp file in {target} has a `def main`')
    raise Problem(f'{len(found)} files in {target} have a `def main`, so name one: ' + ', '.join(os.path.relpath(f) for f in found))


def only_function(source: Source) -> str:
    """For a file without a `main`: the definition to compile, which is the only one that no other one of the file uses."""
    with with_library(source.path) as copy:
        prog = loaded(copy)
        own = {n for n in prog.defs if os.path.realpath(prog.state.where[n][0]) == os.path.realpath(copy)}
    inside = {n: {b.removeprefix('quote.') for b in names(prog.defs[n])} for n in own}
    found = sorted(own - {b for n, bs in inside.items() for b in bs if b != n})
    if len(found) == 1:
        return found[0]
    say = f'{source.given} has no `{"main" if source.python else "def main"}`, so say which function to compile: byssus compile {source.given} NAME'
    raise Problem(say + (f'. It has {", ".join(map(source.spoken, found))}' if 0 < len(found) <= 20 else ''))


def staged(path: str, to: str) -> str:
    """A copy of a program, with what it uses of the library. Its own lib/ goes first, if it has one."""
    folder = os.path.dirname(path)
    for file in program(path):
        copy = os.path.join(to, os.path.relpath(file, folder))
        os.makedirs(os.path.dirname(copy), exist_ok=True)
        shutil.copyfile(file, copy)
    if os.path.isdir(os.path.join(folder, LIBRARY)):
        shutil.copytree(os.path.join(folder, LIBRARY), os.path.join(to, LIBRARY))
    copied = os.path.join(to, os.path.basename(path))
    add_prelude(to, *used(copied))
    return copied


@contextlib.contextmanager
def with_library(path: str) -> Iterator[str]:
    """The same file, in a copy of its directory that has the library, if the directory has none."""
    folder = os.path.dirname(os.path.abspath(path))
    if not os.path.isfile(path) or os.path.isdir(os.path.join(folder, LIBRARY)) or not used(os.path.abspath(path)):
        yield path
        return
    with tempfile.TemporaryDirectory(prefix='byssus_') as to:
        try:
            yield staged(os.path.abspath(path), to)
        except Problem as e:
            e.args = tuple(a.replace(to, folder) if isinstance(a, str) else a for a in e.args)
            raise


@contextlib.contextmanager
def checked_with_library(target: str) -> Iterator[tuple[str, Callable[[str], str]]]:
    """What to check in the place of `target`, and how to name its files. Where a directory uses the library and has none, that is a copy
    that has it. So the checker itself still takes only what is in lib/, as Chyp does."""
    where = os.path.abspath(target)
    folder = where if os.path.isdir(where) else os.path.dirname(where)
    files = chyp_files(where)
    names = sorted({name for f in files if os.path.dirname(f) == folder for name in used(f)})
    if not names or os.path.exists(os.path.join(folder, LIBRARY)) or os.path.exists(os.path.join(folder, 'run.chyp')):
        yield target, lambda text: text
        return
    with tempfile.TemporaryDirectory(prefix='byssus_') as to:
        for file in {f for top in files for f in [top, *program(top)]}:
            copy = os.path.join(to, os.path.relpath(file, folder))
            os.makedirs(os.path.dirname(copy), exist_ok=True)
            shutil.copyfile(file, copy)
        add_prelude(to, *names)
        shown = target if os.path.isdir(where) else os.path.dirname(target) or '.'
        yield os.path.join(to, os.path.relpath(where, folder)) if where != folder else to, lambda text: text.replace(to, shown.rstrip(os.sep))


def built(target: str, release: bool = False, shown: str = '') -> str:
    """The native program of a file or directory, made now if it was not made before. `shown` is what the person called it."""
    if (platform.system(), platform.machine()) != ('Linux', 'x86_64'):
        raise Problem(f'native programs are for Linux on x86-64, and this is {platform.system()} on {platform.machine()}. '
                      '`byssus run FILE NAME INPUT...` runs a definition anywhere')
    path = main_file(target)
    folder, stem = os.path.dirname(path), os.path.splitext(os.path.basename(path))[0]
    files = program(path) + sorted(glob.glob(os.path.join(glob.escape(folder), LIBRARY, '**', '*.chyp'), recursive=True))
    ours = sorted(f for end in ('py', 'chyp') for f in glob.glob(os.path.join(HERE, '**', '*.' + end), recursive=True))
    mark = hashlib.sha256(digest(*ours, *files) + repr((release, stem, [os.path.relpath(f, folder) for f in files])).encode()).hexdigest()
    place = os.path.join(cache('programs'), mark[:32])
    made = os.path.join(place, BUILD, stem)
    if os.path.exists(made):
        os.utime(place)
        return made
    missing = [tool for tool in ('as', 'ld') if not shutil.which(tool)]
    if missing:
        raise Problem(f'{" and ".join(f"`{t}`" for t in missing)} not found: install binutils, which makes the program')
    print(f'byssus: compiling {shown or target}. Next time it starts right away', file=sys.stderr, flush=True)
    os.makedirs(cache('programs'), exist_ok=True)
    work = tempfile.mkdtemp(prefix='.making_', dir=cache('programs'))
    said = io.StringIO()
    try:
        with contextlib.redirect_stdout(said):
            compile_program(staged(path, work), release=release)
        for line in said.getvalue().splitlines():
            if release and line.startswith('release: '):
                print(f'byssus: {line}', file=sys.stderr)
        try:
            os.rename(work, place)
        except OSError:
            if not os.path.exists(made):          # somebody else may have made it meanwhile
                raise
    except Exception as e:
        e.args = tuple(a.replace(work, folder) if isinstance(a, str) else a for a in e.args)
        raise
    finally:
        shutil.rmtree(work, ignore_errors=True)
    kept = sorted((p for n in os.listdir(cache('programs')) if not n.startswith('.') for p in [os.path.join(cache('programs'), n)]),
                  key=os.path.getmtime)
    for old in kept[:-KEPT]:
        shutil.rmtree(old, ignore_errors=True)
    return made


def start(target: str, args: list[str], release: bool = False) -> None:
    """Become the program. So it has the terminal, what comes in, and its own exit status."""
    with readable(target) as source:
        if source.python and not has_main(source.path):
            raise Problem(f'{target} has functions only, so say which one to run: byssus run {target} {next(iter(source.names))} INPUT...')
        made = built(source.path, release, target)
    sys.stdout.flush()
    sys.stderr.flush()
    os.execv(made, [os.path.basename(made), *args])
