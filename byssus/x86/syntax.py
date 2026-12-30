"""The text of an assembly file, as `gcc -S` writes it (AT&T syntax): labels, directives and data."""
from __future__ import annotations

import ast
import re

DATA, TEXT = 4096, 1 << 20       # where data and code are placed
SIZES = {'.byte': 1, '.value': 2, '.short': 2, '.2byte': 2, '.long': 4, '.int': 4, '.4byte': 4, '.quad': 8, '.8byte': 8}
IGNORED = {'.globl', '.global', '.type', '.size', '.file', '.ident', '.loc', '.local', '.weak', '.hidden', '.addrsig',
           '.addrsig_sym'}


class AsmError(Exception):
    pass


# ------------------------------------------------------------ reading the text

class Text:
    """The labels, data and instructions of a file, not yet read as instructions."""

    def __init__(self, text: str) -> None:
        self.labels: dict[str, int] = {}             # address of each label
        self.local: dict[str, list[int]] = {}        # addresses of 1:, 2:, ...
        self.code: list[tuple[int, str, list[str]]] = []
        self.bytes: dict[int, int] = {}
        self.words: list[tuple[int, int, str, int]] = []
        self.equ: dict[str, int] = {}
        self.functions: list[str] = []
        self.here = DATA
        self.in_text = True
        self.skip = False         # in a section about the file itself
        self.fixed: set[int] = set()        # addresses in read-only data
        self.read_only = False
        self.wide = '%ymm' in text       # or else only the lower 16 bytes of vector registers are looked at
        text = re.sub(r'/\*.*?\*/', lambda m: '\n' * m.group().count('\n'), text, flags=re.S)
        for i, raw in enumerate(text.splitlines(), 1):
            for part in split(raw):
                self.statement(i, part)
        for at, size, expr, line in self.words:
            v = self.number(expr, line, at)
            for k in range(size):
                self.bytes[at + k] = v >> 8 * k & 255

    def statement(self, line: int, s: str) -> None:
        if s.startswith(('.section', '.text', '.data', '.bss')):
            self.skip = bool(re.match(r'\.section\s+\.(note|comment|eh_frame|debug)', s))
            self.read_only = s.startswith('.section') and s.split(None, 1)[1].startswith('.rodata')
        if self.skip:
            return
        while m := re.match(r'\s*([\w.$]+)\s*:', s):
            at = TEXT + 4 * len(self.code) if self.in_text else self.here
            if m.group(1).isdigit():
                self.local.setdefault(m.group(1), []).append(at)
            elif m.group(1) in self.labels:
                raise AsmError(f'line {line}: the label {m.group(1)} is defined twice')
            else:
                self.labels[m.group(1)] = at
            s = s[m.end():]
        s = s.strip()
        if not s:
            return
        name, *more = s.split(None, 1)
        rest = more[0] if more else ''
        if name == 'rep' and rest.startswith('bsf'):       # what gcc writes for: tzcnt where there is one, or else bsf
            name, _, rest = rest.partition('\t' if '\t' in rest else ' ')
        name, args = name.lower(), split(rest, ',')
        if not name.startswith('.'):
            if not self.in_text:
                raise AsmError(f'line {line}: an instruction outside .text')
            self.code.append((line, name, args))
        else:
            self.directive(line, name, args, rest.strip())

    def directive(self, line: int, name: str, args: list[str], rest: str) -> None:
        if name == '.type' and len(args) > 1 and 'function' in args[1]:
            self.functions.append(args[0])
        if name in IGNORED or name.startswith('.cfi'):
            return
        if name == '.text' or name == '.section' and args[0].startswith('.text'):
            self.in_text = True
        elif name in ('.data', '.rodata', '.bss', '.sdata', '.sbss', '.section'):
            self.in_text = False
        elif name in ('.set', '.equ'):
            self.equ[args[0]] = self.number(args[1], line, TEXT + 4 * len(self.code) if self.in_text else self.here)
        elif name in ('.align', '.p2align', '.balign'):
            if not self.in_text:
                size = 1 << int(args[0]) if name == '.p2align' else int(args[0])
                self.here += -self.here % size
        elif self.in_text:
            raise AsmError(f'line {line}: {name} inside code is not supported')
        elif name in SIZES:
            for a in args:
                self.words.append((self.here, SIZES[name], a, line))
                if self.read_only:
                    self.fixed.update(range(self.here, self.here + SIZES[name]))
                self.here += SIZES[name]
        elif name in ('.zero', '.space', '.skip'):
            self.here += self.number(args[0], line, self.here)
        elif name in ('.string', '.asciz', '.ascii'):
            for a in args:
                # GNU octal escapes are at most three digits, as in Python
                data = ast.literal_eval('b' + a) + (b'' if name == '.ascii' else b'\0')
                self.bytes.update({self.here + k: b for k, b in enumerate(data)})
                self.here += len(data)
        elif name in ('.comm', '.lcomm'):
            size = int(args[2]) if len(args) > 2 else 8
            self.here += -self.here % size
            self.labels[args[0]] = self.here
            self.here += self.number(args[1], line, self.here)
        else:
            raise AsmError(f'line {line}: the directive {name} is not supported')

    def number(self, s: str, line: int, at: int) -> int:
        s = s.strip()
        if m := re.fullmatch(r'(\d+)([bf])', s):
            spots = self.local.get(m.group(1), [])
            near = [a for a in spots if a <= at][-1:] if m.group(2) == 'b' else [a for a in spots if a > at][:1]
            if not near:
                raise AsmError(f'line {line}: no label for {s}')
            return near[0]
        total = 0
        pieces = re.findall(r"([+-]?)\s*('(?:\\.|.)'|[\w.$]+)", s)
        if not pieces or re.sub(r'\s', '', ''.join(a + b for a, b in pieces)) != re.sub(r'\s', '', s):
            raise AsmError(f'line {line}: cannot read {s!r}')
        for sign, p in pieces:
            if p == '.':
                v = at
            elif p in self.equ:
                v = self.equ[p]
            elif p in self.labels:
                v = self.labels[p]
            else:
                try:
                    v = ord(ast.literal_eval(p)) if p[0] == "'" else int(p, 0)
                except (ValueError, SyntaxError):
                    raise AsmError(f'line {line}: {p} is not defined in this file') from None
            total += -v if sign == '-' else v
        return total


def split(s: str, by: str = ';') -> list[str]:
    """Split outside quotes and parentheses; comments start with #."""
    out, cur, quote, i, deep = [], '', '', 0, 0
    while i < len(s):
        c = s[i]
        if quote:
            cur += c
            if c == '\\' and i + 1 < len(s):
                i += 1
                cur += s[i]
            elif c == quote:
                quote = ''
        elif c in '"\'':
            quote = c
            cur += c
        elif c == '#':
            break
        elif c == by and not deep:
            out.append(cur)
            cur = ''
        else:
            deep += (c == '(') - (c == ')')
            cur += c
        i += 1
    out.append(cur)
    return [p.strip() for p in out if p.strip()]
