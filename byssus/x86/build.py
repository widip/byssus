"""Make a native program of a chyp file: native.py writes the assembly, and this does the rest.

It makes loops of recursions where it can, has the kernel check how the instructions were
picked, and calls the assembler. Everything made goes in build/."""
from __future__ import annotations

import contextlib
import glob
import hashlib
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from concurrent.futures.process import BrokenProcessPool
from functools import partial
from typing import Any

from ..check import check_file, quick
from ..diagram import Unsupported, term
from ..files import Problem, Rejected, add_prelude, load_with_rules, loaded, ours, rejected, used
from ..files import program as program_files
from ..kernel.matcher import match_rule
from ..kernel.rewrite import dpo
from ..loader import LIBRARY, Loaded, library
from ..parallel import share_out
from ..prove import ProofFailed
from ..release import note, specialize_calls
from ..rewriter import links
from ..runtime import deeply
from ..saved import cache, saved_loop
from . import meaning
from .native import LINUX, MANY, Compiler, NotLast, TooMany
from .program import Proof, compiled, picked, proof_file
from .readback import Differs, look_again
from .select import Picker

MADE = '# Made by byssus compile.'
BUILD = 'build'
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))         # the folder of byssus
BASE = 1 << 28                        # where a program without Linux is in memory: the firmware is above and below it
GROUPED = 'array_matmul_left', 'array_matmul_right'     # the rules of array_laws.chyp for a product of a product
AT_ONCE = 300_000                     # characters of proof that one process checks


def compile_program(path: str, out: str = '', system: str = LINUX, release: bool = False, threads: int = 0) -> None:
    """A native program from the `main` of a chyp file, for one of the systems in program.py. Everything made goes in build/, which can be deleted.
    For a `release`, the calls whose first inputs are written in the program are specialized to them before.
    `threads` is how many share the calls that stand side by side: 0 for as many as
    the program may use when it runs, 1 for no sharing."""
    path = os.path.abspath(path)
    folder, stem = os.path.dirname(path), os.path.splitext(os.path.basename(path))[0]
    out = out or stem
    if not out.isidentifier():
        raise Problem('--as takes a plain name')
    build = os.path.join(folder, BUILD)
    add_prelude(folder, 'process', 'jit', 'loops', 'array_native', 'x86.pick_checked', *([] if system == LINUX else [f'x86.system.{system}']), *used(path))
    os.makedirs(build, exist_ok=True)
    link_sources(folder, build, program_files(path))
    prog = loaded(path) if system == LINUX else load_with_rules(path, f'{LIBRARY}.x86.system.{system}')
    if 'main' not in prog.defs or 'start' not in prog.defs:
        raise Problem(f'{path} needs `import lib.process` and a `def main`; see lib/process.chyp')
    picker = Picker(loaded(os.path.join(library(folder), 'x86', 'pick_checked.chyp')))
    made = os.path.join(build, out if system == LINUX else f'{out}_{system}')
    target, how, program = made + '.s', made + '_picked.chyp', made if system == LINUX else os.path.join(build, out + '.efi')
    ours(target, MADE)
    ours(how, MADE)
    for old in (target, how, program):        # if this fails, nothing out of date is left to run
        if os.path.exists(old):
            os.remove(old)
    regroup(prog, folder, build, f'{out}_grouped')
    where = 'Linux' if system == LINUX else system.upper()
    as_written, done = dict(prog.defs), 0
    if release:
        done, found = specialize_calls(prog, folder, build, f'{out}_release')
        print(note(done, found))
    alone, split = dict(prog.defs), list[str]()
    if system == LINUX and threads != 1:
        if split := share_out(prog, folder, build, f'{out}_parts', threads, MADE):
            print(f'{", ".join(split)}: its calls stand side by side, so {threads or "all"} processors share them when it takes long: wrote '
                  + os.path.join(build, f'{out}_parts.chyp'))
    try:
        try:
            c = translated(prog, picker, folder, build, system)
        except Unsupported as e:
            if not split:
                raise
            print(f'with the work shared it does not compile ({str(e).splitlines()[0]}), so one processor does it')
            prog.state.defs = alone
            c = translated(prog, picker, folder, build, system)
    except Unsupported as e:
        if not done:
            raise
        print(f'the specialized program does not compile ({str(e).splitlines()[0]}), so this is the plain one')
        prog.state.defs = as_written
        c = translated(prog, picker, folder, build, system)
    with open(target, 'w') as f:
        f.write(f'{MADE}\n# {os.path.basename(path)} as a program for {where} on x86-64.\n' + c.text_out)
    count = sum(l.startswith('\t') and not l.startswith('\t.') for l in c.text_out.splitlines())
    print(f'wrote {target}: {count} instructions')
    if c.unnoticed:
        print('its lib/ is from an older version of byssus: the program will not notice when its output cannot be written')
    proofs = picked(c)
    with open(how, 'w') as f:
        f.write(f'{MADE}\n{proof_file(proofs)}')
    before = check_picked(build, proofs, picker)
    print(f'wrote {how}, and checked it: the instructions of {len(proofs)} pieces, picked by {sum(p.size for p in proofs)} rewrites'
          + (f'; {before} of the pieces were checked before' if before else ''))
    try:
        print('\n'.join(deeply(partial(meaning.compare, c, first=True)).lines()))
    except meaning.Differs as e:
        os.remove(target)
        raise Rejected(f'the instructions for {os.path.basename(path)} do not do what its chyp source says, so there is no program: {e}. Please report this') from None
    try:
        print('\n'.join(deeply(partial(look_again, c, target)).lines()))
    except Differs as e:
        os.remove(target)
        raise Rejected(f'the assembly of {os.path.basename(path)} does not do what its diagrams say, so there is no program: {e}. Please report this') from None
    assemble(target, program, system, c.libraries)


def regroup(prog: Loaded, folder: str, build: str, name: str) -> None:
    """Where a definition multiplies a product of matrices, use the rules that choose which product comes first.
    What they do is in array.chyp. The steps are written to a file in build/, and the kernel checks them."""
    path = os.path.join(build, name + '.chyp')
    ours(path, MADE)
    if os.path.exists(path):
        os.remove(path)
    again = [n for n, g in sorted(prog.defs.items()) if os.path.dirname(prog.state.where[n][0]) == folder
             and any(a == b == 'array.matmul' for a, _, b, _ in links(g))]
    if not again:
        return
    add_prelude(folder, 'array_laws')
    rules = loaded(os.path.join(library(folder), 'array_laws.chyp')).state.rules
    text, modules = '', set()
    for n in again:
        steps = [(prog.defs[n], '')]
        while found := next(((h.codomain.copy(), r) for r in GROUPED for m in match_rule(rules[r], steps[-1][0]) for h in dpo(rules[r], m)), None):
            steps.append(found)
        text += f'\nrewrite {plain(n)}_grouped :\n  {term(steps[0][0])}' + ''.join(f'\n  = {term(g)} by {r}' for g, r in steps[1:]) + '\n'
        modules.add(os.path.splitext(os.path.basename(prog.state.where[n][0]))[0])
        prog.state.defs[n] = steps[-1][0]
    with open(path, 'w') as f:
        f.write(f'{MADE}\n' + ''.join(f'import {m}\n' for m in sorted(modules)) + f'import {LIBRARY}.array_laws\n{text}')
    why, proofs = quick_check(path)
    if why or proofs < len(again):
        raise Rejected(why or f'the chyp kernel did not check {path}; please report this')
    print(f'{", ".join(again)}: a product of matrices is multiplied again, so the way with fewer multiplications is taken: wrote {path}, and checked it')


def translated(prog: Loaded, picker: Picker, folder: str, build: str, system: str) -> Compiler:
    """Compile it, again and again: with loops in place of recursions, and with more of the pairs in memory,
    until it works."""
    progs = [prog]
    renamed: dict[str, str] = {}
    origin: dict[str, str] = {}
    stack: set[str] = set()
    many = list(MANY)

    def attempt() -> Compiler:
        c = Compiler(progs, picker, renamed, origin, stack, many[0], system)
        c.text_out = compiled(c)
        return c

    def numbers_only(name: str) -> bool:
        """A loop gives 0 + f, which is f if that is a number. For a pair or a symbol it is 0."""
        c = Compiler(progs, picker, renamed, origin, set(prog.defs), system=system)
        compiled(c)
        return all(f.result == 'number' for f in c.functions.values() if any(p.name == name for p in f.pieces.values()))
    while True:
        try:
            return deeply(attempt)  # type: ignore[no-any-return]
        except NotLast as e:
            try:
                if not deeply(partial(numbers_only, e.name)):
                    raise Unsupported(f'{e.name} does not always give a number')
                made, news = make_loop(folder, build, prog, e.name)
            except Rejected:
                raise
            except (Problem, ProofFailed, Unsupported):
                print(f'{e.name} is not finished when it calls itself and cannot be made a loop, so it uses the stack')
                stack.add(e.name)
                continue
            progs.append(made)
            renamed[e.name] = f'{plain(e.name)}_loop'
            origin.update(news)
        except TooMany:
            many.pop(0)
            if not many:
                raise
        except Unsupported:
            if not renamed:
                raise
            # a loop only carries numbers; the recursion itself may do more
            stack |= renamed.keys()
            progs, renamed, origin = [prog], {}, {}


LOADER = '/lib64/ld-linux-x86-64.so.2'                                     # starts a program that uses C libraries


def shared(library: str) -> str:
    """The file of an installed C library: z -> /lib/x86_64-linux-gnu/libz.so.1. No headers are needed."""
    listed = subprocess.run([shutil.which('ldconfig', path=os.environ.get('PATH', '') + ':/usr/sbin:/sbin') or 'ldconfig', '-p'], capture_output=True, text=True).stdout
    for line in listed.splitlines():
        name, _, where = line.strip().partition(' ')
        if name.startswith(f'lib{library}.so.') and 'x86-64' in where:
            return where.split('=> ')[1]
    raise Problem(f'the C library lib{library}.so is not installed here')


def assemble(target: str, program: str, system: str, libraries: dict[str, str]) -> None:
    """The program that the assembly text describes: a file for Linux, or one that UEFI firmware can start."""
    link = ['-m', 'elf_x86_64'] if system == LINUX else ['-m', 'i386pep', '--subsystem', '10', '-e', '_start', '--image-base', hex(BASE)]
    if libraries:
        with open(target) as f:
            labels = {l.split(':')[0] for l in f if l[:1].isalpha() and ':' in l}
        for function in libraries:
            if function in labels:
                raise Problem(f'a def of this program has the name of the C function {function}; please give it another one')
        after = ['-dynamic-linker', LOADER, *(shared(l) for l in sorted({*libraries.values()}))]
    else:
        after = []
    if (platform.system(), platform.machine()) != ('Linux', 'x86_64'):
        raise Problem(f'only the assembly was written: making a program of it needs Linux on x86-64, and this is {platform.system()} on {platform.machine()}')
    if missing := [tool for tool in ('as', 'ld') if not shutil.which(tool)]:
        raise Problem(f'only the assembly was written: {" and ".join(f"`{t}`" for t in missing)} not found. Install binutils, which makes the program')
    with tempfile.TemporaryDirectory() as tmp:
        made_o = os.path.join(tmp, 'program.o')
        for command in (['as', '--64', target, '-o', made_o], ['ld', *link, made_o, *after, '-o', program]):
            r = subprocess.run(command, capture_output=True, text=True)
            if r.returncode:
                raise Problem(f'`{command[0]}` refuses {target}; please report this\n{r.stderr}')
    print(f'wrote {program}')


def check_picked(build: str, proofs: list[Proof], picker: Picker) -> int:
    """Have the chyp kernel check these theorems, except those that it has checked before, on this computer.
    Says how many those were. Forgetting them is safe: the file can be deleted."""
    base = hashlib.sha256()
    for path in [*sorted(picker.files), *sorted(glob.glob(os.path.join(HERE, 'kernel', '**', '*.py'), recursive=True)),
                 os.path.join(HERE, 'loader.py'), os.path.join(HERE, 'check.py')]:
        with open(path, 'rb') as source:
            base.update(hashlib.sha256(source.read()).digest())
    marks = {p.name: hashlib.sha256(base.digest() + repr((sorted(p.gens.items()), p.text)).encode()).hexdigest() for p in proofs}
    known = cache('checked')
    done: set[str] = set()
    if os.path.exists(known):
        with open(known) as f:
            done = set(f.read().split())
    todo = {marks[p.name]: p for p in proofs if marks[p.name] not in done}
    parts: list[list[Proof]] = [[]]
    for p in sorted(todo.values(), key=lambda p: -len(p.text)):
        if parts[-1] and sum(len(q.text) for q in parts[-1]) + len(p.text) > AT_ONCE:
            parts.append([])
        parts[-1].append(p)
    with tempfile.TemporaryDirectory(dir=build, prefix='.checking_') as tmp:
        os.symlink(os.path.join('..', LIBRARY), os.path.join(tmp, LIBRARY))
        files = {}
        for i, ps in enumerate(parts if todo else []):
            path = os.path.join(tmp, f'part{i}.chyp')
            files[path] = [marks[p.name] for p in ps]
            with open(path, 'w') as f:
                f.write(proof_file(ps))

        def checked(path: str, report: tuple[str, int]) -> None:
            why, n = report
            if why or n != len(files[path]):
                raise Rejected(why or f'the chyp kernel did not check how every instruction was picked, in {build}; please report this')
            os.makedirs(os.path.dirname(known), exist_ok=True)
            with open(known, 'a') as f:          # after each part, so that a large program can go on where it stopped
                f.write(''.join(m + '\n' for m in files.pop(path)))
        if len(files) == 1:
            checked(path, quick_check(path))
        many = min(len(files), os.cpu_count() or 1)
        while files:
            # each part in a process of its own, which gives its memory back (Python 3.10 cannot do that)
            try:
                with ProcessPoolExecutor(many, **({'max_tasks_per_child': 1} if sys.version_info >= (3, 11) else {})) as pool:
                    for path, report in zip(list(files), pool.map(quick_check, list(files))):
                        checked(path, report)
            except BrokenProcessPool:            # the system stopped one of them, because there was no memory left
                if many == 1:
                    raise Rejected(f'there is not enough memory to check how the instructions were picked, in {build}') from None
                many //= 2
    return sum(m in done for m in marks.values())


def quick_check(path: str) -> tuple[str, int]:
    """Why it does not pass, if so, and how many proofs hold."""
    report = quick(lambda: check_file(path))
    return '' if report.ok else rejected(report, 'how instructions were picked'), sum(p.ok for p in report.proofs)


def link_sources(folder: str, build: str, files: list[str]) -> None:
    """Proofs in build/ import the sources, and an import is seen from the folder of the file that has it."""
    folders = {os.path.relpath(f, folder).split(os.sep)[0] for f in files}
    for item in (LIBRARY, *sorted(folders | {f for f in os.listdir(folder) if f.endswith('.chyp') and not f.startswith('.')})):
        link = os.path.join(build, item)
        with contextlib.suppress(FileExistsError):          # from the last time, or another `compile` in this folder made it just now
            os.symlink(os.path.join('..', item), link)


def plain(name: str) -> str:
    return re.sub(r'\W', '_', name)


def make_loop(folder: str, build: str, prog: Loaded, name: str) -> tuple[Loaded, dict[str, str]]:
    """Turn a recursion into a loop, in build/, with its proof."""
    source = prog.state.where[name][0]
    if os.path.dirname(source) not in (folder, build):
        raise Problem(f'{name} calls itself before its last step, which only works in a file next to the program')
    out = f'{plain(name)}_loop'
    paths, pending, meaning, before = saved_loop(prog, source, name, out, build)
    print(f'{name} is not finished when it calls itself, so it was made a loop: wrote {paths[".chyp"]}, '
          f'and checked its proof{" before" * before}: {meaning}')
    news = {new: old for old, new in pending.items()}
    return loaded(paths['.chyp']), {**news, out: name, out + '_loop': name}
