"""Writes the whole prelude of byssus as a Chyp file, for a byssus that carries it:   python prelude.py FOLDER

FOLDER is a copy of this one. Its prelude.chyp then has two symbols: all the files one after the other, and for each file a line with its name, where it
starts and where it ends. A symbol has only letters and digits, so every other character, and every capital letter, is two letters from A to P: its two
halves of four bits. Comments, empty lines and the steps of proofs are left out: of a proof stays what it says. library.chyp reads this.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))
from byssus.loader import without_proofs  # noqa: E402

PRELUDE = Path(__file__).resolve().parent.parent.parent / 'byssus' / 'prelude'


def letters(text: str) -> str:
    return re.sub('[^a-z0-9]', lambda m: ''.join(chr(65 + half) for half in divmod(ord(m[0]), 16)), text)


def plain(text: str) -> str:
    lines = (line.split('#')[0].rstrip() for line in without_proofs(text)[0].split('\n'))
    return ''.join(line + '\n' for line in lines if line)


def write(folder: Path) -> None:
    names, texts, at = '', [], 0
    for path in sorted(PRELUDE.rglob('*.chyp'), key=lambda p: p.relative_to(PRELUDE).as_posix()):
        if 'derived' in path.parts:          # proofs of rules that other files have: a third of the text, and no program needs them
            continue
        texts.append(letters(plain(path.read_text())))
        names += f'lib/{path.relative_to(PRELUDE).as_posix()} {at} {at + len(texts[-1])}\n'
        at += len(texts[-1])
    names, text = letters(names), ''.join(texts)
    (folder / 'prelude.chyp').write_text(f'# Written by prelude.py\ngen s.{names} : 0 -> 1\ngen s.{text} : 0 -> 1\n'
                                         f'let prelude.names = s.{names}\nlet prelude.text = s.{text}\n')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    write(Path(sys.argv[1]))
