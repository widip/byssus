"""byssus: check, run and specialize chyp programs."""
from __future__ import annotations

import argparse
import filecmp
import glob
import json
import os
import random
import re
import shutil
import sys
import time
from importlib import metadata
from typing import Any, Callable, Optional

from .accumulate import write_loop
from .x86.syntax import AsmError
from .x86.assembly import VERSIONS, draw_asm, optimize, prove_equal
from .x86.build import compile_program
from .x86.native import LINUX
from .x86.program import STARTS
from .boot import boot
from .compiled import WHERE, for_shell, ran, shell
from .codebase import checked_with_library, has_main, main_file, only_function, start, with_library
from .check import FileReport, check_file, chyp_files, quick, samples, short_lists, within
from .diagram import Unsupported, term
from . import languages
from .draw import diagram, frames, load_closed, page, svg
from .x86.discover import Discover
from .x86.counter import with_counter
from .x86.execute import MADE as MADE_RUN, Execution, execute, only_calls, written
from .files import Problem, Rejected, add_prelude, loaded, ours, rejected
from .inputs import InputError
from .laws import check_laws
from .loader import LIBRARY, Loaded, check_proofs, home
from . import moves, ready
from .mutate import SLOW, SURVIVED, Judge, Mutant, mutants, program_folder, try_mutants
from .loader import library
from .prove import ProofFailed, proof_text
from .python.files import beside, is_python, readable
from .runtime import Runtime, RunError, Stopped, deeply
from .specialize import PRELUDE, export, with_supercompiler
from .values import show_inputs, show_value

MADE = '# Made by byssus specialize.'
MADE_RULES = '# Made by byssus discover.'


def cmd_new(a: argparse.Namespace) -> int:
    os.makedirs(a.dir, exist_ok=True)
    template = os.path.join(os.path.dirname(PRELUDE), 'template')
    for folder, to in (PRELUDE, os.path.relpath(library(a.dir), a.dir)), (template, '.'):
        for path in sorted(glob.glob(os.path.join(folder, '**', '*.*'), recursive=True)):
            if os.path.relpath(path, folder).startswith('compiler' + os.sep):
                continue                 # byssus's own, not for programs
            name = os.path.normpath(os.path.join(to, os.path.relpath(path, folder)))
            if os.path.exists(os.path.join(a.dir, name)):
                print(f'kept     {name}')
            else:
                os.makedirs(os.path.dirname(os.path.join(a.dir, name)), exist_ok=True)
                shutil.copy(path, os.path.join(a.dir, name))
                print(f'created  {name}')
    return 0


def report_json(r: FileReport) -> dict[str, Any]:
    return {
        'file': r.path, 'ok': r.ok,
        'errors': [{'file': f, 'line': l, 'message': m} for f, l, m in r.errors],
        'warnings': [{'file': f, 'line': l, 'message': m} for f, l, m in r.warnings],
        'proofs': [{'name': p.name, 'line': p.line, 'ok': p.ok, 'detail': p.detail} for p in r.proofs],
        'rules_tested': r.tested, 'rules_assumed': r.assumed, 'rules_trusted': r.trusted, 'proves_program': r.covers, 'meaning': r.meaning,
    }


def cmd_check(a: argparse.Namespace) -> int:
    with readable(a.target) as source, checked_with_library(source.path) as (target, name), ready.nothing_kept():
        return check_all(a, target, (lambda text: a.target if text == target else name(text)) if source.python else name)


def check_all(a: argparse.Namespace, target: str, name: Callable[[str], str]) -> int:
    files = chyp_files(target)
    if not files:
        raise Problem(f'no .chyp files in {a.target}')
    left_out = set() if a.lib else as_shipped(target, files)
    files = [f for f in files if f not in left_out]
    reports = []
    for path in files:
        r = quick(lambda: check_file(path))
        r.path = path = name(path)
        r.errors, r.warnings = ([(name(f), line, name(msg)) for f, line, msg in found] for found in (r.errors, r.warnings))
        reports.append(r)
        if a.json:
            continue
        good = sum(p.ok for p in r.proofs)
        notes = []
        if r.proofs:
            notes.append(f'{good} of {len(r.proofs)} proofs hold')
        if r.covers and r.ok:
            notes.append(f'every definition in {r.covers} is proved')
        if r.tested:
            notes.append(f'{r.tested} rules tried by running them')
        if r.assumed:
            notes.append(f'assumes: {", ".join(r.assumed)}')
        print(f'{"ok  " if r.ok else "FAIL"} {path}' + (f'  ({"; ".join(notes)})' if notes else ''))
        if r.ok and r.trusted:
            print(f'     only if these rules hold, which were tried on examples and are not proved: {", ".join(r.trusted)}')
        if r.meaning and r.ok:
            print(f'     proved: {r.meaning}')
        for f, line, msg in r.errors:
            print(f'     {f}:{line}: {msg}')
        for f, line, msg in r.warnings:
            print(f'     note {f}:{line}: {msg}')
        for p in r.proofs:
            if not p.ok:
                print(f'     {path}:{p.line}: {p.name}: {p.detail}')
    if a.json:
        print(json.dumps([report_json(r) for r in reports], indent=1))
    if left_out:
        print(f'left out: {len(left_out)} files in {LIBRARY}/ that are as byssus ships them (--lib checks them too)', file=sys.stderr if a.json else sys.stdout)
    return 0 if all(r.ok and not (a.strict and (r.trusted or r.assumed)) for r in reports) else 1


def cmd_laws(a: argparse.Namespace) -> int:
    with checked_with_library(a.dir) as (folder, name):
        ok, lines = quick(lambda: check_laws(folder, a.seal, as_shipped(folder, chyp_files(folder))))
    print('\n'.join(name(l) for l in lines))
    return 0 if ok else 1


def as_shipped(target: str, files: list[str]) -> set[str]:
    """The files of every library below a directory that is as byssus ships it. If one file of a library was changed, all of it is
    checked, because the change can be wrong for a file that uses it. So is a library that was asked for by name."""
    found: set[str] = set()
    for folder in {f[:at + len(LIBRARY) + 1] for f in files if (at := f.rfind(os.sep + LIBRARY + os.sep)) >= len(target.rstrip(os.sep))}:
        ours = {f: os.path.join(PRELUDE, os.path.relpath(f, folder)) for f in files if f.startswith(folder + os.sep)}
        ours = {f: o for f, o in ours.items() if os.path.exists(o)}
        if all(filecmp.cmp(f, o, shallow=False) for f, o in ours.items()):
            found |= ours.keys()
    return found


def cmd_run(a: argparse.Namespace) -> int:
    if os.path.isdir(a.file) or not a.rest or a.rest[0] == '--':
        start(a.file, a.rest if os.path.isdir(a.file) else a.rest[1:], a.release)
    if a.release:
        raise Problem(f'--release is for a whole program: byssus run --release {a.file} -- ARGUMENT...')
    if not is_python(a.file) and ran(a.file, a.rest):
        return 0
    with readable(a.file) as source, with_library(source.path) as path:
        rt = Runtime(loaded(path))
        name = source.name(a.rest[0])
        if name not in rt.prog.defs and 'main' in rt.prog.defs:
            raise Problem(f'{a.file} does not define {a.rest[0]}. To run its main with arguments: byssus run {a.file} -- {" ".join(a.rest)}')
        print(source.show(deeply(lambda: rt.call(name, source.inputs(rt, a.rest[1:])))))
    return 0


def cmd_draw(a: argparse.Namespace) -> int:
    if is_python(a.file):
        with readable(a.file) as source, with_library(source.path) as path:
            return cmd_draw(argparse.Namespace(**{**vars(a), 'file': path, 'name': source.name(a.name), 'out': a.out or f'{a.name}.svg'}))
    prog = loaded(a.file)
    if a.language:
        made, what = languages.drawing(prog, a.name, a.language)
        out = a.out or f'{a.name}.svg'
        with open(out, 'w', encoding='utf-8') as f:
            f.write(made)
        print(f'wrote {out}: {what}')
        return 0
    graph = diagram(prog, a.name)
    if graph is None and a.name in prog.state.rules or a.name in prog.state.theorems:
        check_proofs(prog.state)
        walk = frames(prog.state, a.name)
        if not walk:
            raise Problem(f'{a.name} is a rule without a proof that holds in {a.file}, so there are no steps to draw')
        made = page(a.name, walk)
        out = a.out or f'{a.name}.html'
        what = f'{len(walk) - 1} steps'
    elif graph is None:
        raise Problem(f'{a.file} has no def, let or proof with the name {a.name}')
    else:
        if not a.open:
            graph = diagram(load_closed(a.file, a.name), a.name) or graph
        made = svg(graph, title=a.name)
        out = a.out or f'{a.name}.svg'
        what = f'{graph.num_edges()} boxes'
    with open(out, 'w', encoding='utf-8') as f:
        f.write(made)
    print(f'wrote {out}: {what}')
    return 0


def cmd_specialize(a: argparse.Namespace) -> int:
    given = beside(a.file)
    a.file, a.name = given.path, given.name(a.name)
    prog = loaded(a.file)
    if a.name not in prog.defs:
        raise Problem(f'{a.name} has no definition in {a.file}')
    if not a.out.isidentifier():
        raise Problem(f'--as takes a plain name, not {a.out!r}')
    folder = os.path.dirname(os.path.abspath(a.file))
    source = os.path.splitext(os.path.basename(a.file))[0]
    target = os.path.join(folder, a.out + '.chyp')
    proof = os.path.join(folder, a.out + '_proof.chyp')
    for p in (target, proof):
        if os.path.exists(p):
            with open(p) as f:
                if not f.read(len(MADE)) == MADE:
                    raise Problem(f'{p} exists and was not made by byssus; choose another name')
    if any(n == a.out or n.startswith(a.out + '_') for n in prog.defs):
        raise Problem(f'{a.file} already uses names starting with {a.out}; choose another name')
    rt = with_supercompiler(prog, a.whole)
    known = deeply(lambda: given.inputs(rt, a.known))
    shown = show_inputs(known, 300)
    add_prelude(folder, 'bits', 'laws')
    start = time.time()
    module = deeply(lambda: export(rt, a.name, known, a.out, a.runs, a.whole))
    about = f'{MADE[2:]}\n{a.name} of {source}.chyp, with known input: {shown}'
    with open(target, 'w') as f:
        f.write(module.text(about, source))
    boxes = module.boxes()
    print(f'wrote {target}: {len(module.functions)} definitions, {boxes} boxes, {time.time() - start:.2f}s')
    if os.path.exists(proof):
        os.remove(proof)      # it was about the previous version
    if a.no_proof:
        return 0
    try:
        text = deeply(lambda: proof_text(
            prog, Runtime(prog), module, f'{about}\nThe theorems say that {a.out}.chyp computes the same thing.', source, a.name, known))
    except (ProofFailed, Unsupported) as e:
        print(f'NOT PROVED: {str(e).splitlines()[0]}')
        print(agree(prog, rt, a.name, known, target, a.out))
        return 2
    with open(proof, 'w') as f:
        f.write(text)
    print(f'wrote {proof}: {len(module.functions) + 1} theorems')
    if not a.no_check:
        r = quick(lambda: check_file(proof))
        if not r.ok:
            print(rejected(r, 'the proof'))
            return 1
        print(f'checked: {sum(p.ok for p in r.proofs)} proofs hold')
        if r.meaning:
            print(f'proved: {r.meaning}')
    return 0


def cmd_asm(a: argparse.Namespace) -> int:
    name = a.out or a.function
    target = draw_asm(a.file, a.function, name, os.path.dirname(os.path.abspath(a.file)), a.memory)
    print(f'wrote {target}: {len(loaded(target).defs)} definitions, the processor\'s included')
    return 0


def cmd_optimize(a: argparse.Namespace) -> int:
    if a.file.endswith('.chyp') or os.path.isdir(a.file):
        if a.function != 'main':
            raise Problem(f'of a chyp file, optimize takes `main`: the whole program, for arguments that are known. For {a.function} alone there is `byssus specialize`')
        if not a.known:
            raise Problem('say what the arguments of the program are: a number, or id for one that is not known yet')
        compile_program(main_file(a.file) if os.path.isdir(a.file) else a.file, a.out, known=a.known)
        return 0
    optimize(a.file, a.function, a.known, a.out, a.pointer, a.void, a.march, a.away)
    return 0


def cmd_equal(a: argparse.Namespace) -> int:
    prove_equal((a.file1, a.function1), (a.file2, a.function2), a.known, a.out, a.dir, a.pointer, a.back, a.void)
    return 0


def cmd_loop(a: argparse.Namespace) -> int:
    folder = os.path.dirname(os.path.abspath(a.file))
    if not a.out.isidentifier() or a.out == a.name:
        raise Problem('--as takes a plain name, different from the function')
    if a.name not in loaded(a.file).defs:
        raise Problem(f'{a.file} does not define {a.name}')
    add_prelude(folder, 'loops')
    o, paths, meaning = write_loop(os.path.abspath(a.file), a.name, a.out, folder)
    print(f'wrote {paths[".chyp"]}: {len(o.parts)} definitions, after {o.count} rewrites')
    print(f'wrote {paths["_proof.chyp"]}, and checked it: {meaning}')
    return 0


def cmd_boot(a: argparse.Namespace) -> int:
    return boot(a.file, a.args, a.window)


def cmd_compile(a: argparse.Namespace) -> int:
    if os.path.isdir(a.file):
        a.file = main_file(a.file)
    source = beside(a.file, numbers=True)
    function = source.name(a.name or '')
    if not function and os.path.isfile(source.path) and not has_main(source.path):
        function = only_function(source)
    if function and not a.out:
        a.out = re.sub(r'\W', '_', source.spoken(function))
    compile_program(source.path, a.out or '', a.system, a.release, a.threads, function)
    return 0


def cmd_execute(a: argparse.Namespace) -> int:
    folder = os.path.dirname(os.path.abspath(a.file))
    if not os.path.isfile(a.file):
        raise Problem(f'no such file: {a.file}')
    add_prelude(folder, 'x86.system.linux', 'laws')
    stem = os.path.splitext(os.path.basename(a.file))[0]
    with open(a.file) as f:
        text = f.read()
    if a.counter:
        if a.out:
            raise Problem('--as goes with the proof, which --counter does not write')
        add_prelude(folder, 'x86.system.counter', 'processor_known', 'processor_laws', 'laws')
        s = with_counter(folder, stem, text, a.start)
        deeply(lambda: [None for _ in s.states(a.limit)])
        show_written(written(s.printed))
        print(f'[{s.count} lines executed, exit status {s.status}]\n'
              f'wrote {os.path.join(folder, stem)}_counter.chyp; this run is not proved', file=sys.stderr)
        return 0
    o = execute(folder, stem, text, a.start, a.limit)
    show_written(o.output())
    report(o, folder)
    if a.out:
        small = os.path.join(folder, a.out + '.s')
        ours(small, MADE_RUN)
        text = f'{MADE_RUN}\n# Only the system calls that {stem}.s does.\n{only_calls(o.status, o.output())}'
        with open(small, 'w') as f:
            f.write(text)
        print(f'wrote {small}', file=sys.stderr)
        p = execute(folder, a.out, text, '_start', a.limit)
        report(p, folder)
        if (p.status, p.printed) != (o.status, o.printed):
            raise Problem(f'{small} does not do the same; please report this')
        print(f'{stem} and {a.out} end with the same output and status', file=sys.stderr)
    return 0


def show_written(output: list[tuple[int, bytes]]) -> None:
    for to, data in output:
        (sys.stderr if to == 2 else sys.stdout).write(data.decode('utf-8', 'replace'))
    sys.stdout.flush()


def report(o: Execution, folder: str) -> None:
    print(f'[{len(o.trace)} lines executed, exit status {o.status}]\n'
          f'wrote {os.path.join(folder, o.out)}.chyp, and checked it: {o.count_all} rewrites', file=sys.stderr)


def cmd_discover(a: argparse.Namespace) -> int:
    path = os.path.abspath(a.file)

    def stated() -> Discover:
        prog = loaded(path)
        return Discover({n: r for n, r in prog.state.rules.items()
                         if prog.state.where.get(n, ('', 0))[0] == path and not n.endswith('_def')})
    if a.orders:
        count, differ = deeply(lambda: stated().orders())
        for one, two, g, first, second in differ:
            print(f'{one}, {two}: {term(g)}\n     {one} first: {term(first)}\n     {two} first: {term(second)}')
        print(f'{len(differ)} of {count} overlaps end differently, depending on which rule goes first')
        return 0
    if not a.out:
        raise Problem('discover takes --as NAME, or --orders')
    out = os.path.join(os.path.dirname(path), a.out + '.chyp')
    ours(out, MADE_RULES)

    def combine() -> Discover:
        d = stated()
        for _ in range(a.rounds):
            if not d.round():
                break
        return d
    d: Discover = deeply(combine)
    about = f'{MADE_RULES[2:]}\nRules that follow from two rules of {os.path.basename(path)}, each with its proof.'
    lib = home(path)
    inside = os.path.basename(lib) == LIBRARY or lib == PRELUDE
    module = os.path.splitext(os.path.relpath(path, lib))[0].replace(os.sep, '.')
    with open(out, 'w') as f:
        f.write(d.file([LIBRARY * inside + '.' * inside + module], about))
    r = quick(lambda: check_file(out))
    if not r.ok:
        print(rejected(r, 'a rule'))
        return 1
    print(f'wrote {out}, and checked it: {len(d.found)} new rules from {len(d.rules) - len(d.found)}')
    return 0


def cmd_mutate(a: argparse.Namespace) -> int:
    path = os.path.abspath(a.file)
    judge = Judge(path)
    found = mutants(path, a.only)
    todo = [m for m in found if judge.different(m)]
    same = len(found) - len(todo)
    if a.sample and a.sample < len(todo):
        todo = sorted(random.Random(0).sample(todo, a.sample), key=lambda m: m.start)
    say = sys.stderr if a.json else sys.stdout
    print(f'{len(todo)} changes to try' + f' ({same} more give the same diagram, or none)' * bool(same), file=say, flush=True)
    if a.list:
        for m in todo:
            print(m)
        return 0
    count = [0]

    def done(m: Mutant) -> None:
        count[0] += 1
        print(f'[{count[0]}/{len(todo)}] {m.result:8} {m}', file=say, flush=True)
    try_mutants(path, todo, os.path.abspath(a.dir or program_folder(path)), a.test or ['byssus check .'], a.jobs, done)
    left = [m for m in todo if m.result == SURVIVED]
    for m in left:
        m.differs = judge.example(m)
    if a.json:
        print(json.dumps([{'line': m.line, 'in': m.where, 'old': m.old, 'new': m.new, 'result': m.result, 'by': m.by,
                           'differs': m.differs} for m in todo], indent=1))
        return 1 if left else 0
    slow = sum(m.result == SLOW for m in todo)
    print(f'\n{len(todo) - len(left)} of {len(todo)} changes were noticed' + f', {slow} of them because the tests did not end' * bool(slow))
    for title, some in (('Not noticed, and the answers differ. A test is missing:', [m for m in left if m.differs]),
                        ('Not noticed, and no sample input shows a difference. It may mean the same:', [m for m in left if not m.differs])):
        if some:
            print(title)
        for m in some:
            print(f'  {a.file}:{m}' + f'\n      {m.differs}' * bool(m.differs))
    return 1 if left else 0


def agree(prog: Loaded, rt: Runtime, name: str, known: list[Any], path: str, out: str) -> str:
    """Compare the two programs on sample inputs, when there is no proof."""
    made = Runtime(loaded(path))
    rng = random.Random(1)
    n = len(prog.defs[name].inputs()) - len(known)
    tried = 0
    lists = short_lists(rng, 50)
    for i in range(100):
        rest = list(samples(rng, max(n, 1)))
        if i % 2:
            rest = [*(rng.randrange(8) for _ in rest[1:]), next(lists)]
        x: Any = rest[-1]
        for v in reversed(rest[:-1]):
            x = (v, x)
        full = known + rest if n else [(known[0], rest[0])]
        try:
            left, right = quick(lambda: within(1.0, lambda: (rt.call(name, full), made.call(out, [x]))))
        except Exception:
            continue
        tried += 1
        if left != right:
            return f'and it DISAGREES with {name} on {show_value(x, 200)}: do not use it'
    return f'it agrees with {name} on {tried} sample inputs, which is evidence and not a proof'


def version() -> str:
    try:
        return metadata.version('byssus')
    except metadata.PackageNotFoundError:
        return 'from a folder that is not installed'


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(prog='byssus', description=__doc__, epilog='Without a command, or with only a .chyp file: the shell. ' + WHERE)
    ap.add_argument('--version', action='version', version=f'byssus {version()}')
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('new', help='start a program directory')
    p.add_argument('dir')
    p.set_defaults(fn=cmd_new)
    p = sub.add_parser('check', help='check every .chyp file in a directory: errors, proofs, assumptions')
    p.add_argument('target', nargs='?', default='.')
    p.add_argument('--lib', action='store_true', help=f'also check the files in {LIBRARY}/ that are as byssus ships them')
    p.add_argument('--strict', action='store_true', help='exit with 1 also when a proof rests on a rule of yours that is not proved')
    p.add_argument('--json', action='store_true')
    p.set_defaults(fn=cmd_check)
    p = sub.add_parser('moves', help='show a proof as a diagram, and the rules that fit it; --take writes one as the next step')
    moves.arguments(p)
    p.set_defaults(fn=moves.show)
    p = sub.add_parser('laws', help='check that a program keeps its laws: laws.chyp says them, proof.chyp proves them')
    p.add_argument('dir', nargs='?', default='.')
    p.add_argument('--seal', help='refuse laws other than the ones with this seal, which the last line of an earlier run shows')
    p.set_defaults(fn=cmd_laws)
    p = sub.add_parser('run', help='run a program, or one definition', formatter_class=argparse.RawDescriptionHelpFormatter,
                       usage='byssus run [--release] DIRECTORY [ARGUMENT ...]\n'
                             '       byssus run [--release] FILE [-- ARGUMENT ...]\n'
                             '       byssus run FILE NAME [INPUT ...]',
                       description='The first two compile the program with a `main` and start it with these arguments. The directory needs only the\n'
                                   'files of the program: no lib/, no build step. The third runs one definition, without compiling. Its inputs are\n'
                                   'chyp diagrams: n.5, n.m5 (minus 5), s.red, quote.f (the program f), "n.2 * n.3 ; cons" (a pair).\n'
                                   'A file in Python is translated first, and its inputs are as in Python: 5, "(2, 3)".')
    p.add_argument('--release', action='store_true', help='specialize first, as in `compile --release`')
    p.add_argument('file', help='a directory, or a .chyp or .py file')
    p.set_defaults(fn=cmd_run)
    p = sub.add_parser('draw', help='draw a definition as SVG, or a proof as a page with one diagram for each step')
    p.add_argument('file')
    p.add_argument('name')
    p.add_argument('-o', dest='out', help='file to write (default: NAME.svg, or NAME.html for a proof)')
    p.add_argument('--open', action='store_true', help='draw what small shared names such as unpair stand for, instead of one box for each')
    p.add_argument('--in', dest='language', choices=languages.LANGUAGES, help="draw it in one of Selinger's graphical languages; both sides of a rule, "
                   'and whether they are the same drawing there')
    p.set_defaults(fn=cmd_draw)
    p = sub.add_parser('specialize', help='supercompile a definition for known first inputs')
    p.add_argument('file')
    p.add_argument('name')
    p.add_argument('known', nargs='+', help='chyp diagrams, as for run')
    p.add_argument('--as', dest='out', required=True, help='name of the new program')
    p.add_argument('--runs', action='store_true',
                   help='suppose that the program surely runs, and work out every call that only needs known inputs. '
                        'That the result is the same program is tested, '
                        'and as a rule not proved')
    p.add_argument('--whole', action='store_true',
                   help='follow a call together with what waits for it, and use in each branch what its test has shown, '
                        'after Turchin. Fewer steps, often more definitions. Tested, not proved')
    p.add_argument('--no-proof', action='store_true')
    p.add_argument('--no-check', action='store_true', help='write the proof without checking it')
    p.set_defaults(fn=cmd_specialize)
    p = sub.add_parser('asm', help='draw a function of an x86-64 assembly file as a chyp program')
    p.add_argument('file', help='what `gcc -S` writes')
    p.add_argument('function')
    p.add_argument('--as', dest='out', help='name of the chyp program (default: the function)')
    p.add_argument('--memory', action='store_true', help='take memory as the first input and return it too')
    p.set_defaults(fn=cmd_asm)
    p = sub.add_parser('optimize', help='optimize an assembly function with chyp rewrite rules')
    p.add_argument('file')
    p.add_argument('function')
    p.add_argument('known', nargs='*', help='what the arguments are, as chyp diagrams: n.5 for a known one, id for any, '
                   '"id * id * n.32 ; x86_places" for two pointers to 32 bytes that have none in common')
    p.add_argument('--as', dest='out', required=True, help='name of the new function')
    p.add_argument('--pointer', type=int, action='append', metavar='N',
                   help='argument N points to memory away from the stack; only needed where that is not found')
    p.add_argument('--march', choices=VERSIONS, default='x86-64',
                   help='the processor it is for, as for gcc: popcnt from x86-64-v2 on, and blsr, blsi and andn from x86-64-v3 on')
    p.add_argument('--void', action='store_true', help='the function returns nothing, it only stores')
    p.add_argument('--away', action='store_true', help="a condition that you give: no pointer that the function is given leads to its own stack, however far a loop goes. It is asked for when it is needed")
    p.set_defaults(fn=cmd_optimize)
    p = sub.add_parser('equal', help='prove that two assembly functions give the same answers')
    p.add_argument('file1')
    p.add_argument('function1')
    p.add_argument('file2')
    p.add_argument('function2')
    p.add_argument('known', nargs='*', help='what the arguments of both are, as for optimize')
    p.add_argument('--pointer', type=int, action='append', metavar='N', help='as for optimize')
    p.add_argument('--as', dest='out', required=True, help='name of the theorem and its file')
    p.add_argument('--dir', default='.', help='where to write it')
    p.add_argument('--back', action='store_true', help='also write the walk from the second function back to the first')
    p.add_argument('--void', action='store_true', help='the function returns nothing, it only stores')
    p.set_defaults(fn=cmd_equal)
    p = sub.add_parser('execute', help='run a whole x86-64 Linux program by rewriting, one step per line')
    p.add_argument('file', help='assembly with a _start')
    p.add_argument('--start', default='_start', help='where it starts')
    p.add_argument('--limit', type=int, default=2000, help='stop after this many lines (default: 2000)')
    p.add_argument('--as', dest='out', help='also write a program that only does the same system calls')
    p.add_argument('--counter', action='store_true',
                   help='keep the program counter in the state, which also does jumps to computed addresses, but proves nothing')
    p.set_defaults(fn=cmd_execute)
    p = sub.add_parser('discover', help='combine the rewrite rules of a file into new ones, with proofs')
    p.add_argument('file')
    p.add_argument('--as', dest='out', help='name of the new file')
    p.add_argument('--orders', action='store_true', help='write nothing, and list where the order of two rules matters')
    p.add_argument('--rounds', type=int, default=1, help='combine the new rules again (default: 1 round)')
    p.set_defaults(fn=cmd_discover)
    p = sub.add_parser('loop', help='turn a recursion with a pending * or + into a loop')
    p.add_argument('file')
    p.add_argument('name')
    p.add_argument('--as', dest='out', required=True, help='name of the new program')
    p.set_defaults(fn=cmd_loop)
    p = sub.add_parser('compile', help='make a native x86-64 program of a file with a `main`, or a function that C can call of one without')
    p.add_argument('file', help='a .chyp or .py file, or a directory where one file has a `main`')
    p.add_argument('name', nargs='?', help='compile only this definition, from numbers to a number, as a function that C can call. '
                   'Not needed for a file without a `main` where nothing else uses it')
    p.add_argument('--release', action='store_true',
                   help='before, specialize the calls whose first inputs are written in the program, as `specialize --whole` does. Tested, not proved')
    p.add_argument('--as', dest='out', help='name of the program, in build/ (default: the name of the file)')
    p.add_argument('--for', dest='system', choices=sorted(STARTS), default=LINUX,
                   help='the system that it runs on: linux (default), or qemu, a machine without an operating system')
    p.add_argument('--threads', type=int, default=0, metavar='N',
                   help='how many processors share the work of a program that calls itself several times side by side (default: all it may use; 1: no sharing)')
    p.set_defaults(fn=cmd_compile)
    p = sub.add_parser('boot', help='start a program that was compiled with --for qemu, in QEMU')
    p.add_argument('--window', action='store_true', help='open the window of QEMU: the keys that are pressed there go to the program')
    p.add_argument('file', help='the .efi file in build/')
    p.add_argument('args', nargs=argparse.REMAINDER, help='the arguments of the program')
    p.set_defaults(fn=cmd_boot)
    p = sub.add_parser('mutate', help='break a file on purpose, one small change at a time, and see whether its tests notice')
    p.add_argument('file')
    p.add_argument('--test', action='append', metavar='COMMAND',
                   help='what to run in a copy of the directory; it must fail when something is wrong (default: byssus check .). '
                        'Can be given more than once: the quickest first')
    p.add_argument('--dir', help='the directory to copy (default: the one of the program)')
    p.add_argument('--only', action='append', metavar='NAME', help='only change this def, let or rule')
    p.add_argument('--sample', type=int, metavar='N', help='try only N of the changes, picked at random')
    p.add_argument('--jobs', type=int, default=os.cpu_count() or 1, help='how many to try at once')
    p.add_argument('--list', action='store_true', help='only list the changes')
    p.add_argument('--json', action='store_true')
    p.set_defaults(fn=cmd_mutate)
    argv = sys.argv[1:] if argv is None else argv
    if for_shell(argv):
        return shell(argv)
    rest: list[str] = []
    if argv[:1] == ['run']:                  # what comes after the file is for the program, options too
        at = next((i for i, x in enumerate(argv[1:], 2) if not x.startswith('-')), len(argv))
        argv, rest = argv[:at], argv[at:]
    a, more = ap.parse_known_args(argv, argparse.Namespace(rest=rest))
    if more and getattr(a, 'known', None) == [] and all(re.fullmatch(r'-\d+|[^-].*', x) for x in more):
        a.known, more = more, []             # until Python 3.12 argparse doesn't take these after an option, as in `f.s f --as g id n.5`
    if more:
        ap.error('unrecognized arguments: ' + ' '.join(more))
    try:
        return int(a.fn(a))
    except Rejected as e:
        print(e)
        return 1
    except (AsmError, ProofFailed, Problem, RunError, InputError, Unsupported) as e:
        print(e, file=sys.stderr)
        return 1
    except OSError as e:
        print(f'{e.filename}: {e.strerror}' if e.filename else e, file=sys.stderr)
        return 1
    except Stopped as e:
        print(f'the program stopped, and gave {show_value(e.args[0], 300)} as the reason', file=sys.stderr)
        return 1


