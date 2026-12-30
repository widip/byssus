"""The compiled byssus, examples/shell: one program for Linux on x86-64, without Python. It has the shell, and runs definitions with
the interpreter of lib/interpreter.chyp. Every other command it leaves to the part in Python, as `python3 -m byssus`. Here is the
other direction: the command in Python starts the compiled program for what that does better, and for nothing else, so neither ever
waits for the other. Then it doesn't matter which `byssus` comes first in the PATH."""
from __future__ import annotations

import os
import platform
import subprocess
import sys
from pathlib import Path
from typing import Optional

HERE = Path(__file__).parent / 'bin' / 'byssus'
WHERE = 'The shell is the compiled byssus, for Linux on x86-64: put it in a folder of the PATH, under the name byssus. examples/shell says how to build it.'


def compiled() -> Optional[str]:
    """The compiled program: the one in this package, or else the first in the PATH."""
    if sys.platform != 'linux' or platform.machine() != 'x86_64':
        return None
    for path in (HERE, *(Path(d) / 'byssus' for d in os.environ.get('PATH', '').split(os.pathsep) if d)):
        try:
            with open(path, 'rb') as f:          # a `byssus` that starts with #! is this command
                if f.read(4) == b'\x7fELF' and os.access(path, os.X_OK):
                    return str(path)
        except OSError:
            pass
    return None


def surroundings() -> dict[str, str]:
    """What the compiled program needs to find this Python again."""
    return {**os.environ, 'BYSSUS_PYTHON': sys.executable}


def for_shell(words: list[str]) -> bool:
    return not words or words[0] == '-c' or words[0].endswith('.chyp')


def shell(words: list[str]) -> int:
    path = compiled()
    if path is None:
        print(WHERE, file=sys.stderr)
        return 2
    sys.stdout.flush()
    os.execve(path, ['byssus', *words], surroundings())


def ran(file: str, words: list[str]) -> bool:
    """Run a definition there, and say whether that gave the answer. If not, the reason may be only that its numbers have 64 bits, or that it
    has less room for recursion. So then the runtime does it again, and has the last word."""
    path = compiled()
    if path is None:
        return False
    done = subprocess.run([path, 'run', file, *words], env=surroundings(), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if done.returncode == 0:
        sys.stdout.write(done.stdout.decode())
    return done.returncode == 0
