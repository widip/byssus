"""Make a native program of a chyp file: native.py writes the assembly, and this does the rest.

It makes loops of recursions where it can, has the kernel check how the instructions were
picked, and calls the assembler. Everything made goes in build/."""
from __future__ import annotations

import contextlib
import glob
import hashlib
import multiprocessing
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from concurrent.futures.process import BrokenProcessPool
from dataclasses import replace
from functools import partial
from typing import Any, Callable, Optional, Union

from ..check import check_file, quick
from ..diagram import Unsupported, term
from ..files import Problem, Rejected, add_prelude, load_with_rules, loaded, ours, rejected, used
from ..files import program as program_files
from ..kernel.matcher import match_rule
from ..known_main import with_known
from ..kernel.rewrite import dpo
from ..loader import LIBRARY, Loaded, library, seldom_collected
from ..parallel import share_out
from ..prove import ProofFailed
from ..release import note, specialize_calls
from ..rewriter import links
from ..runtime import deeply
from ..saved import cache, saved_loop
from . import meaning
from .cores import side_by_side
from .native import LINUX, MANY, Alone, Compiler, TooMany
from .program import NeedsMore, Proof, compiled, drafts, proof_file, write_out
from .readback import Differs, Report, look_again
from .select import Picker

MADE = '# Made by byssus compile.'
BUILD = 'build'
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))         # the folder of byssus
BASE = 1 << 28                        # where a program without Linux is in memory: the firmware is above and below it
GROUPED = 'array_matmul_left', 'array_matmul_right'     # the rules of array_laws.chyp for a product of a product
MANY_FUNCTIONS, SHARES = 50, 16      # a program with so many functions is looked over by all processors, in so many shares
AT_ONCE = 300_000, 1_000_000         # characters of proof that one process checks, at least and at most: it needs 3 seconds to read the rules


REASONS = {1: 'another number of arguments', 2: 'an argument that is no number', 3: 'a number does not fit in 64 bits', 4: 'the recursion is too deep',
           5: 'no memory left for more pairs', 6: 'an operation that is not supported', 7: 'two values that have to be the same are not', 8: 'the output cannot be written',
           9: 'an argument that does not fit in 64 bits'}     # as in process.chyp


@seldom_collected()
def compile_program(path: str, out: str = '', system: str = LINUX, release: bool = False, threads: int = 0, function: str = '',
                    known: Optional[list[Union[str, int]]] = None) -> None:
    """A native program from the `main` of a chyp file, for one of the systems in program.py. Everything made goes in build/, which can be deleted.
    With `function`, that definition alone, as a function that C can call: an object file, and no program.
    For a `release`, the calls whose first inputs are written in the program are specialized to them before.
    `threads` is how many share the calls that stand side by side: 0 for as many as
    the program may use when it runs, 1 for no sharing. `known` are the arguments of the command line that are known now, and `id` for the others."""
    path = os.path.abspath(path)
    folder, stem = os.path.dirname(path), os.path.splitext(os.path.basename(path))[0]
    out = out or (plain(function) if function else stem)
    if function and system != LINUX:
        raise Problem('--for is for programs with a `main`')
    if not out.isidentifier():
        raise Problem('--as takes a plain name')
    build = os.path.join(folder, BUILD)
    add_prelude(folder, 'process', 'jit', 'loops', 'array_native', 'x86.pick_checked', *([] if system == LINUX else [f'x86.system.{system}']), *used(path))
    os.makedirs(build, exist_ok=True)
    link_sources(folder, build, program_files(path))
    prog = load_with_rules(path, f'{LIBRARY}.process') if function else loaded(path) if system == LINUX else load_with_rules(path, f'{LIBRARY}.x86.system.{system}')
    if known:
        prog = with_known(path, known, out, build)
    if function and function not in prog.defs:
        raise Problem(f'{path} does not define {function}')
    if 'main' not in prog.defs and not function or 'start' not in prog.defs or 'start' not in prog.defs:
        raise Problem(f'{path} needs `import lib.process` and a `def main`; see lib/process.chyp')
    picker = Picker(loaded(os.path.join(library(folder), 'x86', 'pick_checked.chyp')))
    made = os.path.join(build, out if system == LINUX else f'{out}_{system}')
    target, how, program = made + '.s', made + '_picked.chyp', made + '.o' * bool(function) if system == LINUX else os.path.join(build, out + '.efi')
    ours(target, MADE)
    ours(how, MADE)
    for old in (target, how, program):        # if this fails, nothing out of date is left to run
        if os.path.exists(old):
            os.remove(old)
    regroup(prog, folder, build, f'{out}_grouped')
    alone = Alone(function, out) if function else None
    where = 'Linux' if system == LINUX else system.upper()
    as_written, done = dict(prog.defs), 0
    if release:
        done, found = specialize_calls(prog, folder, build, f'{out}_release', function or 'main')
        print(note(done, found))
    unshared, split = dict(prog.defs), list[str]()
    if system == LINUX and threads != 1 and not function:
        if split := share_out(prog, folder, build, f'{out}_parts', threads, MADE):
            print(f'{", ".join(split)}: its calls stand side by side, so {threads or "all"} processors share them when it takes long: wrote '
                  + os.path.join(build, f'{out}_parts.chyp'))
    try:
        try:
            c = translated(prog, picker, folder, build, system, alone)
        except Unsupported as e:
            if not split:
                raise
            print(f'with the work shared it does not compile ({str(e).splitlines()[0]}), so one processor does it')
            prog.state.defs = unshared
            c = translated(prog, picker, folder, build, system, alone)
    except Unsupported as e:
        if not done:
            raise
        print(f'the specialized program does not compile ({str(e).splitlines()[0]}), so this is the plain one')
        prog.state.defs = as_written
        c = translated(prog, picker, folder, build, system, alone)
    with open(target, 'w') as f:
        f.write(f'{MADE}\n' + (about(c, os.path.basename(path)) if function else f'# {os.path.basename(path)} as a program for {where} on x86-64.\n') + c.text_out)
    count = sum(l.startswith('\t') and not l.startswith('\t.') for l in c.text_out.splitlines())
    print(f'wrote {target}: {count} instructions')
    if c.unnoticed:
        print('its lib/ is from an older version of byssus: the program will not notice when its output cannot be written')
    proofs, same, again = looked_over(c, target)
    with open(how, 'w') as f:
        f.write(f'{MADE}\n{proof_file(proofs)}')
    before = check_picked(build, proofs, picker)
    print(f'wrote {how}, and checked it: the instructions of {len(proofs)} pieces, picked by {sum(p.size for p in proofs)} rewrites'
          + (f'; {before} of the pieces were checked before' if before else ''))
    try:
        print('\n'.join(same.lines()))
    except meaning.Differs as e:
        os.remove(target)
        raise Rejected(f'the instructions for {os.path.basename(path)} do not do what its chyp source says, so there is no program: {e}. Please report this') from None
    try:
        if isinstance(again, Differs):
            raise again
        print('\n'.join(again.lines()))
    except Differs as e:
        os.remove(target)
        raise Rejected(f'the assembly of {os.path.basename(path)} does not do what its diagrams say, so there is no program: {e}. Please report this') from None
    assemble(target, program, system, c.libraries, bool(function))
    if function:
        print(f'from C: {in_c(c)[0]}')


def looked_over(c: Compiler, target: str) -> tuple[list[Proof], meaning.Meaning, Union[Report, Differs]]:
    """What has to be known about a program before it is made, apart from the kernel's check: the proofs of how its instructions were picked, how it
    compares with the source, and what the assembly says when it is read back. None of them changes the program, so each works on its own."""
    proofs, steps = drafts(c)

    def read_back() -> Union[Report, Differs]:
        try:
            return look_again(c, target)
        except Differs as e:
            return e
    shares = [slice(i, None, SHARES) for i in range(SHARES)] if len(c.functions) >= MANY_FUNCTIONS else [slice(None)]
    work: list[Callable[[], Any]] = [read_back, *(partial(meaning.compare, c, first=True, share=s) for s in shares), *(partial(write_out, steps[s]) for s in shares)]
    jobs: list[Callable[[], Any]] = [partial(deeply, job) for job in work]
    again, *rest = side_by_side(jobs) if len(shares) > 1 else [job() for job in jobs]
    for share, texts in zip(shares, rest[len(shares):]):
        for p, text in zip(proofs[share], texts):
            p.head, p.text = text
    return proofs, meaning.together(c, rest[:len(shares)]), again


def in_c(c: Compiler) -> list[str]:
    """What C has to be told about a function that was compiled alone, and what it means."""
    assert c.alone
    first = next(f for f in c.functions.values() if f.label == c.starts)
    takes = ', '.join(['long'] * len(c.defs[c.root].inputs())) or 'void'
    if first.stops:
        why = [f'{k} if {REASONS[k]}' if k in (3, 4) else f'{k} for {REASONS[k]}' for k in sorted(c.found_troubles())]
        said = [f'struct {{ long value, trouble; }} {c.alone.symbol}({takes});',
                'trouble is 0 when there is a value, and otherwise says why there is none' + (': ' + ', '.join(why) if len(why) < 6 else '')]
    else:
        said = [f'long {c.alone.symbol}({takes});']
    if 'stack.floor' in c.text_out:
        said.append('It has a stack of its own, so only one thread at a time can call it')
    if re.search(r'\$[a-z][\w.]*|\.quad\t[a-z]', c.text_out):
        said.append('It uses fixed addresses: link it with `gcc -no-pie`')
    return said


def about(c: Compiler, file: str) -> str:
    assert c.alone
    return f'# {c.alone.name} of {file} for x86-64, as a function that C can call:\n' + ''.join(f'#     {l}\n' for l in in_c(c))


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


def translated(prog: Loaded, picker: Picker, folder: str, build: str, system: str, alone: Optional[Alone] = None) -> Compiler:
    """Compile it, again and again: with loops in place of recursions, and with more of the pairs in memory,
    until it works."""
    progs = [prog]
    renamed: dict[str, str] = {}
    origin: dict[str, str] = {}
    stack: set[str] = set()
    many = list(MANY)
    c: Compiler

    def attempt() -> None:
        nonlocal alone, c
        c = Compiler(progs, picker, renamed, origin, stack, many[0], system, alone)
        try:
            c.text_out = compiled(c)
        except NeedsMore:
            assert alone
            alone = replace(alone, wrapped=True)
            attempt()

    def on_stack(name: str) -> None:
        print(f'{name} is not finished when it calls itself and cannot be made a loop, so it uses the stack')
        stack.add(name)

    def loop() -> bool:
        """Make a loop for the first recursion that can be one, in the order in which they were found. A loop gives 0 + f, which is f if
        that is a number. For a pair or a symbol it is 0. Without a new loop the program is right as it is."""
        others = {p.name for f in c.functions.values() if f.result != 'number' for p in f.pieces.values()}
        for name in c.asked:
            try:
                if name in others:
                    raise Unsupported(f'{name} does not always give a number')
                made, news = make_loop(folder, build, prog, name)
            except Rejected:
                raise
            except (Problem, ProofFailed, Unsupported):
                on_stack(name)
                continue
            progs.append(made)
            renamed[name] = f'{plain(name)}_loop'
            origin.update(news)
            return True
        return False
    while True:
        try:
            deeply(attempt)
            if not loop():
                return c
        except Rejected:
            raise
        except Unsupported as e:
            for name in c.asked:
                on_stack(name)
            if isinstance(e, TooMany):
                many.pop(0)
                if not many:
                    raise
            elif not renamed:
                raise
            else:                                # a loop only carries numbers; the recursion itself may do more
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


def assemble(target: str, program: str, system: str, libraries: dict[str, str], part: bool = False) -> None:
    """The program that the assembly text describes: a file for Linux, or one that UEFI firmware can start. Or only a `part` of a program, for a linker."""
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
    if missing := [tool for tool in ('as', 'ld')[:1 if part else 2] if not shutil.which(tool)]:
        raise Problem(f'only the assembly was written: {" and ".join(f"`{t}`" for t in missing)} not found. Install binutils, which makes the program')
    with tempfile.TemporaryDirectory() as tmp:
        made_o = os.path.join(tmp, 'program.o')
        for command in [['as', '--64', target, '-o', program]] if part else [['as', '--64', target, '-o', made_o], ['ld', *link, made_o, *after, '-o', program]]:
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
    marks = {p.name: hashlib.sha256(base.digest() + repr((sorted(p.gens.items()), p.head + p.text, [l.text for l in p.needs])).encode()).hexdigest() for p in proofs}
    if len(marks) != len(proofs):
        raise Rejected('two theorems about how instructions were picked have the same name, so one would go unchecked; please report this')
    known = cache('checked')
    done: set[str] = set()
    if os.path.exists(known):
        with open(known) as f:
            done = set(f.read().split())
    todo = {marks[p.name]: p for p in proofs if marks[p.name] not in done}
    size = {m: len(p.head + p.text) for m, p in todo.items()}
    least, most = AT_ONCE
    room = min(max(sum(size.values()) // (4 * (os.cpu_count() or 1)), least), most)
    parts: list[list[Proof]] = [[]]
    now = 0
    for m, p in sorted(todo.items(), key=lambda mp: -size[mp[0]]):
        if parts[-1] and now + size[m] > room:
            parts.append([])
            now = 0
        parts[-1].append(p)
        now += size[m]
    with tempfile.TemporaryDirectory(dir=build, prefix='.checking_') as tmp:
        os.symlink(os.path.join('..', LIBRARY), os.path.join(tmp, LIBRARY))
        files, count = {}, {}
        for i, ps in enumerate(parts if todo else []):
            path = os.path.join(tmp, f'part{i}.chyp')
            files[path] = [marks[p.name] for p in ps]
            with open(path, 'w') as f:
                f.write(text := proof_file(ps))
            count[path] = text.count('\nrewrite ')

        def checked(path: str, report: tuple[str, int]) -> None:
            why, n = report
            if why or n != count[path]:
                raise Rejected(why or f'the chyp kernel did not check how every instruction was picked, in {build}; please report this')
            os.makedirs(os.path.dirname(known), exist_ok=True)
            with open(known, 'a') as f:          # after each part, so that a large program can go on where it stopped
                f.write(''.join(m + '\n' for m in files.pop(path)))
        if len(files) == 1:
            checked(path, quick_check(path))
        many = min(len(files), os.cpu_count() or 1)
        while files:
            # new processes, without what is in the memory of this one. Each reads the rules once, for all the parts that it gets
            try:
                with ProcessPoolExecutor(many, multiprocessing.get_context('spawn')) as pool:
                    for path, report in zip(list(files), pool.map(quick_check, list(files))):
                        checked(path, report)
            except BrokenProcessPool:            # the system stopped one of them, because there was no memory left
                if many == 1:
                    raise Rejected(f'there is not enough memory to check how the instructions were picked, in {build}') from None
                many //= 2
    return sum(m in done for m in marks.values())


def quick_check(path: str) -> tuple[str, int]:
    """Why it does not pass, if so, and how many proofs hold. What they use of byssus's own library is not tried again if it held before (proved.py)."""
    report = quick(lambda: check_file(path, again=False))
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
