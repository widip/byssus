"""Files in Python for the commands. Each of them works on Chyp, so a .py file is translated first (front.py): for the commands that write files,
to a .chyp file beside it, and for the others to one that is gone afterwards."""
from __future__ import annotations

import ast
import contextlib
import os
import re
import sys
import tempfile
from dataclasses import dataclass, field
from typing import Any, Iterator

from ..files import Problem, add_prelude, ours, used
from ..inputs import InputError, read_inputs
from ..runtime import Runtime, Stopped, deeply
from ..values import Name, show_value
from . import front

MADE = '# Made by byssus from '


@dataclass
class Source:
    """A file that somebody gave to a command."""
    given: str
    path: str                                    # the same in Chyp
    names: dict[str, str] = field(default_factory=dict)      # function in Python -> its definition, if that has another name

    @property
    def python(self) -> bool:
        return self.given != self.path

    def name(self, name: str) -> str:
        return self.names.get(name, name)

    def spoken(self, name: str) -> str:
        return next((p for p, n in self.names.items() if n == name), name)

    def inputs(self, rt: Runtime, texts: list[str]) -> list[Any]:
        """Inputs for a definition: Chyp diagrams, and for a file in Python also what Python has, 5 or (1, 2). Call it inside `deeply`."""
        return [v for t in texts for v in ([ast.literal_eval(t.strip())] if self.python and is_value(t) else read_inputs(rt, t))]

    def show(self, v: Any, limit: int = 10 ** 9) -> str:
        """An answer, in the language of the file."""
        return shown(v) if self.python else show_value(v, limit)


def is_value(text: str) -> bool:
    """Whether this is a value in Python that Chyp has too."""
    try:
        todo = [ast.literal_eval(text.strip())]
    except (ValueError, SyntaxError, TypeError, MemoryError, RecursionError):
        return False
    while todo:
        v = todo.pop()
        if type(v) is tuple and len(v) == 2:
            todo += v
        elif type(v) is not int:
            return False
    return True


def shown(v: Any) -> str:
    """As Python prints it."""
    out, todo = [], [v]
    while todo:
        x = todo.pop()
        if isinstance(x, tuple) and not (x[0] in ('call', 'mcall') and isinstance(x[1], Name)):
            todo += [Text(')'), x[1], Text(', '), x[0], Text('(')]
        else:
            out.append(x.text if isinstance(x, Text) else str(x) if type(x) is int else repr(x) if type(x) is str else show_value(x))
    return ''.join(out)


@dataclass
class Text:
    text: str


def is_python(path: str) -> bool:
    return path.endswith('.py')


def translated(path: str, numbers: bool = False) -> tuple[str, dict[str, str]]:
    """The Chyp file for a file in Python, and the names of its functions there."""
    if not os.path.isfile(path):
        raise Problem(f'no such file: {path}')
    try:
        source = front.read(path)
    except UnicodeDecodeError:
        raise Problem(f'{path} is no text in UTF-8') from None
    try:
        text, names = deeply(lambda: front.translated(source, path, numbers))
    except front.Refused as e:
        raise Problem(f'{e}\nNothing was translated.') from None
    if re.search('^import spell$', text, re.M):
        raise Problem(f'{path} uses `letters`, which only examples/from-python/translate.py translates')
    return text, names


def stem(path: str) -> str:
    """The name of the Chyp file: other files import it, so it has to be a plain name."""
    return re.sub(r'\W', '_', os.path.splitext(os.path.basename(path))[0])


@contextlib.contextmanager
def readable(path: str) -> Iterator[Source]:
    """For commands that write nothing beside the file."""
    if not is_python(path):
        yield Source(path, path)
        return
    text, names = translated(path)
    with tempfile.TemporaryDirectory(prefix='byssus_') as to:
        made = os.path.join(to, stem(path) + '.chyp')
        with open(made, 'w', encoding='utf-8') as f:
            f.write(text)
        try:
            yield Source(path, made, names)
        except Stopped as e:
            if e.args[0] == front.STOP:
                raise Problem(f'{path} stopped: {front.STOPPED}') from None
            raise
        except (Problem, InputError) as e:
            e.args = tuple(a.replace(made, path).replace(to, os.path.dirname(path) or '.') if isinstance(a, str) else a for a in e.args)
            raise


def beside(path: str, numbers: bool = False) -> Source:
    """For commands that write files that use the program: its Chyp goes to a file next to it, with the library that it needs."""
    if not is_python(path):
        return Source(path, path)
    text, names = translated(path, numbers)
    folder = os.path.dirname(os.path.abspath(path))
    made = os.path.join(folder, stem(path) + '.chyp')
    ours(made, MADE)
    with open(made, 'w', encoding='utf-8') as f:
        f.write(f'{MADE}{os.path.basename(path)}. A change here is lost: change that file.\n' + text.split('\n', 1)[1])
    add_prelude(folder, *used(made))
    print(f'translated {path}: wrote {made}', file=sys.stderr)
    return Source(path, made, names)
