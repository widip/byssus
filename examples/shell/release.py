"""The program that users download, built from the Chyp source next to this file:

    python release.py FOLDER            writes byssus-linux-x86_64 and byssus-linux-x86_64.sha256 there
    python release.py --check FILE      builds it again, and says whether FILE is the same, byte for byte

It builds twice, in folders with other names and with sets in another order, and gives up if the bytes differ. It uses `as` and `ld` of GNU binutils,
and leaves the names of the labels out: with them, the bytes depend on the version of `ld`. Without them, 2.38, 2.42 and 2.45 gave the same.
The program carries the whole prelude, so that `import lib.list` works without a lib/ next to the file: see prelude.py.
The kernel checks how the instructions were picked, which takes long the first time on a computer.
"""
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import prelude

HERE = Path(__file__).resolve().parent
NAME = 'byssus-linux-x86_64'


def build(folder: Path, seed: int) -> bytes:
    made = folder / 'build' / 'byssus'
    shutil.copytree(HERE, folder, ignore=shutil.ignore_patterns('build', '*.py', '__pycache__'))
    prelude.write(folder)
    python = os.pathsep.join([str(HERE.parent.parent), os.environ.get('PYTHONPATH', '')])
    subprocess.run([sys.executable, '-m', 'byssus', 'compile', str(folder / 'byssus.chyp')], check=True,
                   env={**os.environ, 'PYTHONHASHSEED': str(seed), 'PYTHONPATH': python})
    subprocess.run(['as', '--64', f'{made}.s', '-o', f'{made}.o'], check=True)
    subprocess.run(['ld', '-s', '-m', 'elf_x86_64', f'{made}.o', '-o', str(made)], check=True)
    return made.read_bytes()


def main(args: list[str]) -> int:
    if len(args) not in (1, 2) or len(args) == 2 and args[0] != '--check':
        print(__doc__)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        made = build(Path(tmp) / 'one', 1)
        if made != build(Path(tmp) / 'another' / 'place', 2):
            print('two builds differ, so nothing was written; please report this')
            return 1
    mark = hashlib.sha256(made).hexdigest()
    print(f'{NAME}: {len(made)} bytes, sha256 {mark}')
    if len(args) == 2:
        same = Path(args[1]).read_bytes() == made
        print(f'{args[1]} is {"the same" if same else "NOT the same"}')
        return 0 if same else 1
    folder = Path(args[0])
    folder.mkdir(parents=True, exist_ok=True)
    (folder / NAME).write_bytes(made)
    (folder / NAME).chmod(0o755)
    (folder / f'{NAME}.sha256').write_text(f'{mark}  {NAME}\n')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
