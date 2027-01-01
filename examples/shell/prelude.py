"""Writes the whole prelude of byssus as a Chyp file, for a byssus that carries it:   python prelude.py FOLDER

FOLDER is a copy of this one. Its prelude.chyp then has two symbols: all the files one after the other, and for each file a line with its name, where it
starts and where it ends, and two marks: of the file, and of what is here of it. A symbol has only letters and digits, so every other character, and every capital letter, is two letters from A to P: its two
halves of four bits. Comments, empty lines and the steps of proofs are left out: of a proof stays what it says. library.chyp reads this.
"""
import re
import sys
from collections.abc import Iterator
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))
from byssus.loader import without_proofs  # noqa: E402

PRELUDE = Path(__file__).resolve().parent.parent.parent / 'byssus' / 'prelude'


def letters(text: str) -> str:
    return re.sub('[^a-z0-9]', lambda m: ''.join(chr(65 + half) for half in divmod(ord(m[0]), 16)), text)


def plain(text: str) -> str:
    lines = (line.split('#')[0].rstrip() for line in without_proofs(text)[0].split('\n'))
    return ''.join(line + '\n' for line in lines if line)


def in_order(files: dict[str, str]) -> Iterator[tuple[str, str]]:
    """Each file after those that it imports, since load.chyp reads them in this order."""
    seen = set()

    def visit(name: str) -> Iterator[tuple[str, str]]:
        if name in files and name not in seen:
            seen.add(name)
            for other in re.findall(r'(?m)^import lib\.(\S+)', files[name]):
                yield from visit(other.replace('.', '/') + '.chyp')
            yield name, files[name]

    for name in files:
        yield from visit(name)


def mark(text: bytes) -> str:
    """What tells this file from another version of it, as `mark.of` in load.chyp works it out."""
    a = b = 0
    for i in range(0, len(text), 4):
        word = int.from_bytes(text[i:i + 4].ljust(4, b'\0'), 'little', signed=True)          # as movslq reads them
        a, b = (a * 1000003 + word) % 2147483647, (b * 69069 + word) % 2147483629
    return f'{len(text)} {a} {b}'


def write(folder: Path) -> None:
    # 'derived' has proofs of rules that other files have: a third of the text, and no program needs them
    found = sorted((p.relative_to(PRELUDE).as_posix(), plain(p.read_text())) for p in PRELUDE.rglob('*.chyp') if 'derived' not in p.parts)
    names, texts, at = '', [], 0
    for name, text in in_order(dict(found)):
        texts.append(letters(text))
        names += f'lib/{name} {at} {at + len(texts[-1])} {mark((PRELUDE / name).read_bytes())} {mark(text.encode())}\n'
        at += len(texts[-1])
    names, text = letters(names), ''.join(texts)
    (folder / 'prelude.chyp').write_text(f'# Written by prelude.py\ngen s.{names} : 0 -> 1\ngen s.{text} : 0 -> 1\n'
                                         f'let prelude.names = s.{names}\nlet prelude.text = s.{text}\n')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    write(Path(sys.argv[1]))
