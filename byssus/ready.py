"""What byssus knows of its own Chyp files before it sees any program, worked out once and kept in `~/.cache/byssus/ready`.

Reading a file of the library gives the same every time, so this is byssus specialized to its library: the part of the work that does not
depend on the program is done at the first use. What is kept belongs to one content of byssus, and whoever takes it checks that the library
files still have the same text. Deleting the folder is safe. `byssus check` doesn't use it: it reads every file itself.
"""
from __future__ import annotations

import functools
import gc
import glob
import hashlib
import os
import pickle
import sys
from contextlib import contextmanager
from typing import Any, Iterator

import lark

HERE = os.path.dirname(os.path.abspath(__file__))
KEPT = 300                      # of these; those that were not used for the longest time are forgotten
using = True


@contextmanager
def nothing_kept() -> Iterator[None]:
    """Read every file, whatever is known."""
    global using
    old, using = using, False
    try:
        yield
    finally:
        using = old


def folder() -> str:
    return os.path.join(os.environ.get('XDG_CACHE_HOME') or os.path.expanduser('~/.cache'), 'byssus', 'ready')


@functools.lru_cache(maxsize=None)
def byssus_itself(library: bool = False) -> bytes:
    """A hash of the program, and with `library` of its Chyp files too. A process keeps the program that it started with."""
    files = glob.glob(os.path.join(HERE, '**', '*.py'), recursive=True)
    if library:
        files += glob.glob(os.path.join(HERE, 'prelude', '**', '*.chyp'), recursive=True)
    h = hashlib.sha256(f'{sys.version} {lark.__version__}'.encode())
    for path in sorted(files):
        with open(path, 'rb') as f:
            h.update(os.path.relpath(path, HERE).encode() + b'\n' + hashlib.sha256(f.read()).digest())
    return h.digest()


def place(kind: str, about: Any, library: bool = False) -> str:
    return os.path.join(folder(), f'{kind}-{hashlib.sha256(byssus_itself(library) + repr(about).encode()).hexdigest()}')


def get(path: str) -> Any:
    """What was kept there, or None."""
    collecting = gc.isenabled()
    gc.disable()                # it would look again and again through objects that are all still needed
    try:
        with open(path, 'rb') as f:
            found = pickle.load(f)
        gc.freeze()             # nor later on
        os.utime(path)
        return found
    except Exception:           # not there, cut short, or not to be read: work it out
        return None
    finally:
        if collecting:
            gc.enable()


def put(path: str, what: Any) -> None:
    new = f'{path}.{os.getpid()}'
    try:
        os.makedirs(folder(), mode=0o700, exist_ok=True)
        with open(new, 'wb') as f:
            pickle.dump(what, f, pickle.HIGHEST_PROTOCOL)
        os.replace(new, path)
        known = sorted((e.stat().st_mtime, e.path) for e in os.scandir(folder()))
        for _, old in known[:-KEPT]:
            os.remove(old)
    except (OSError, RecursionError, pickle.PicklingError):       # it is worked out each time
        try:
            os.remove(new)
        except OSError:
            pass
