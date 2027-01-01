"""Make the files of a release, so that anybody can make them again and compare.

    python tools/release.py FOLDER [NAME...]       writes them, with SHA256SUMS and the table for the release notes
    python tools/release.py --check SUMS [NAME...]  makes them again in an empty folder, and compares with a SHA256SUMS file

Names: source, package, search, native. The first three if none is given. Run it in a fresh clone of the tag, with `pip install setuptools==84.2.1 lark` and `as` and `ld`
of GNU binutils. `search` takes some minutes, `native` about half an hour the first time, because the kernel checks how every instruction was picked.

What makes the bytes repeat: files in order of name, no owner, one date, permissions 644 or 755, and no compression in the source archive and the
package, because compressed bytes depend on the version of zlib. The programs are linked without label names, because with them they depend on the version of `ld`.
"""
import argparse
import hashlib
import io
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERSION = '1.0.0rc11'
SETUPTOOLS = '84.2.1'
DATE = 1798588800                                # 2026-12-30, 00:00 UTC
HOW = 'python tools/release.py --check SHA256SUMS '


def tar(target, files, top):
    """files: name -> path. The same bytes for the same names, contents, links and execute bits."""
    with tarfile.open(target, 'w', format=tarfile.GNU_FORMAT) as t:
        for name in sorted(files):
            path = files[name]
            info = tarfile.TarInfo(f'{top}/{name}')
            info.mtime = DATE
            if path.is_symlink():
                info.type, info.linkname, info.mode = tarfile.SYMTYPE, os.readlink(path), 0o777
                t.addfile(info)
            else:
                data = path.read_bytes()
                info.size, info.mode = len(data), 0o755 if os.access(path, os.X_OK) and path.stat().st_mode & 0o100 else 0o644
                t.addfile(info, io.BytesIO(data))


def tracked():
    """what git has, and only if nothing was changed"""
    git = lambda *a: subprocess.run(['git', '-C', str(ROOT), *a], check=True, capture_output=True, text=True).stdout
    if Path(git('rev-parse', '--show-toplevel').strip()).resolve() != ROOT or git('status', '--porcelain', '--untracked-files=no'):
        sys.exit('this needs a clone of byssus without changes')
    return {n: ROOT / n for n in git('ls-files', '-z').split('\0') if n}


def source(out):
    tar(out / f'byssus-{VERSION}.tar', tracked(), f'byssus-{VERSION}')


def package(out):
    import setuptools
    if setuptools.__version__ != SETUPTOOLS:
        sys.exit(f'the package needs setuptools {SETUPTOOLS}, because its version is written in it: pip install setuptools=={SETUPTOOLS}')
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for name, path in tracked().items():
            if name.split('/')[0] in ('byssus', 'pyproject.toml', 'setup.py', 'README.md', 'LICENSE', 'NOTICE', 'THIRD-PARTY.md'):
                (tmp / 'in' / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, tmp / 'in' / name)
        subprocess.run([sys.executable, '-m', 'pip', 'wheel', '-q', '--no-deps', '--no-build-isolation', '-w', str(tmp / 'out'), str(tmp / 'in')], check=True)
        made, = (tmp / 'out').glob('*.whl')
        with zipfile.ZipFile(made) as old, zipfile.ZipFile(out / made.name, 'w', zipfile.ZIP_STORED) as new:
            for name in sorted(old.namelist(), key=lambda n: ('.dist-info/' in n, n)):
                info = zipfile.ZipInfo(name, (2026, 12, 30, 0, 0, 0))
                info.create_system, info.external_attr = 3, 0o100644 << 16
                new.writestr(info, old.read(name))


def search(out):
    """twice, in folders with other names and with sets in another order"""
    made = []
    for seed, name in enumerate(('a', 'another'), 1):
        with tempfile.TemporaryDirectory(prefix=name) as tmp:
            folder = Path(tmp) / 'search'
            shutil.copytree(ROOT / 'examples/search', folder, ignore=shutil.ignore_patterns('build', '__pycache__'))
            subprocess.run([sys.executable, '-m', 'byssus', 'compile', str(folder / 'search.chyp')], check=True, stdout=subprocess.DEVNULL,
                           env={**os.environ, 'PYTHONHASHSEED': str(seed), 'PYTHONPATH': str(ROOT)})
            it = folder / 'build/search'
            subprocess.run(['as', '--64', f'{it}.s', '-o', f'{it}.o'], check=True)
            subprocess.run(['ld', '-s', '-m', 'elf_x86_64', f'{it}.o', '-o', str(it)], check=True)
            made.append(it.read_bytes())
    if made[0] != made[1]:
        sys.exit('the file searcher came out different the second time')
    target = out / 'search-linux-x86_64'
    target.write_bytes(made[0])
    target.chmod(0o755)


def native(out):
    subprocess.run([sys.executable, str(ROOT / 'examples/shell/release.py'), str(out)], check=True)
    (out / 'byssus-linux-x86_64.sha256').unlink(missing_ok=True)      # SHA256SUMS has it


MAKE = {'source': source, 'package': package, 'search': search, 'native': native}
FILES = {'source': f'byssus-{VERSION}.tar', 'package': f'byssus-{VERSION}-py3-none-any.whl', 'search': 'search-linux-x86_64', 'native': 'byssus-linux-x86_64'}
ONCE = ('native',)      # attached to the release as it was built, once. `native` builds it again only when asked by name
NEEDS = {'source': 'git, Python', 'package': f'Python, setuptools {SETUPTOOLS}', 'search': 'Python, lark, `as`, `ld`', 'native': 'Python, lark, `as`, `ld`'}


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest() if hasattr(hashlib, 'file_digest') else hashlib.sha256(f.read()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true')
    p.add_argument('where')
    p.add_argument('names', nargs='*')
    a = p.parse_args()
    names = a.names or [n for n in MAKE if n not in ONCE]
    if set(names) - set(MAKE):
        p.error(f'the names are {", ".join(MAKE)}')
    if a.check:
        said = dict(reversed(line.split(maxsplit=1)) for line in Path(a.where).read_text().splitlines())
        said = {k.strip().lstrip('*'): v for k, v in said.items()}
        names = a.names or [n for n in MAKE if FILES[n] in said and n not in ONCE]
        bad = 0
        with tempfile.TemporaryDirectory() as tmp:
            for n in names:
                MAKE[n](Path(tmp))
                now, was = digest(Path(tmp) / FILES[n]), said.get(FILES[n])
                bad += now != was
                print(f'{"same     " if now == was else "DIFFERENT"} {now}  {FILES[n]}', flush=True)
        sys.exit(bool(bad))
    out = Path(a.where)
    out.mkdir(parents=True, exist_ok=True)
    for n in names:
        MAKE[n](out)
    known = {v: k for k, v in FILES.items()}
    files = sorted(f for f in out.iterdir() if f.name not in ('SHA256SUMS', 'HASHES.md'))      # also what was put there by hand, such as the proofs
    (out / 'SHA256SUMS').write_text(''.join(f'{digest(f)}  {f.name}\n' for f in files))
    def again(name):
        if known.get(name) in ONCE:
            return 'built once, from `examples/shell`. No second build was compared'
        return f'`{HOW}{known[name]}`' if name in known else 'not built: see its README'
    rows = [(f.name, digest(f), again(f.name), '' if known.get(f.name) in ONCE else NEEDS.get(known.get(f.name), '')) for f in files]
    (out / 'HASHES.md').write_text('| File | SHA-256 | Make it again and compare | Needs |\n|---|---|---|---|\n' + ''.join(f'| {n} | `{h}` | {c} | {v} |\n' for n, h, c, v in rows))
    print((out / 'SHA256SUMS').read_text(), end='')


if __name__ == '__main__':
    main()
