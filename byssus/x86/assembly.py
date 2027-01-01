"""Files of assembly: draw their functions, optimize them, and prove two of them equal."""
from __future__ import annotations

import glob
import os
import re
import shutil
import tempfile
from dataclasses import dataclass, replace
from typing import Any, Optional

from ..check import check_file, quick
from ..diagram import Diagram, term
from ..files import Problem, Rejected, add_prelude, load_with_rules, ours, rejected
from ..kernel.matcher import find_iso
from ..loader import LIBRARY, PRIMS, library
from ..rewriter import names
from ..runtime import deeply
from ..specialize import PRELUDE
from .decode import Source
from .draw import Program, assemble
from .emit import assembly, on_stack, picks, same_program
from .frame import STACK, Frames
from .given import Given, read_given
from .optimize import Optimizer, equality, rule_files, way_back
from .said import Apart
from .overlap import Pointers
from . import overlap

MADE = '# Made by byssus from assembly.'
VERSIONS = {'x86-64': 1, 'x86-64-v2': 2, 'x86-64-v3': 3}          # processors, as gcc's -march calls them
SHORT = 16           # instructions in one definition, for `byssus equal`


def draw_asm(path: str, function: str, name: str, folder: str, memory: bool = False, reads: bool = False,
             tag: str = '', data: Optional[list[tuple[int, int, int]]] = None,
             short: int = 0, void: bool = False, kept: bool = False, least: int = 0) -> str:
    """Write the diagram of an assembly function, next to the prelude it needs."""
    if not os.path.isfile(path):
        raise Problem(f'no such file: {path}')
    target = os.path.join(folder, name + '.chyp')
    ours(target, MADE)
    with open(path) as f:
        text, k = assemble(f.read(), function, name, memory, reads, tag, data, short, void, kept, least)
    add_prelude(folder, 'x86.control.sysv', 'x86.vector.instructions', 'x86.optimize', 'x86.registers.found')
    with open(target, 'w') as f:
        f.write(f'{MADE}\n# The function {function} of {os.path.basename(path)}, with {k} argument(s).\n{text}')
    return target


@dataclass
class Use:
    """How functions use memory, which decides how they are drawn."""
    writes: bool             # memory goes in and comes out
    reads: bool              # memory only goes in
    kept: bool               # what they leave on their own stack has to be taken out of it
    pointers: list[int]
    arguments: int           # how many they take, at least


def frames(path: str, function: str) -> Frames:
    if not os.path.isfile(path):
        raise Problem(f'no such file: {path}')
    with open(path) as f:
        return Frames(Program(Source(f.read()), function, False))


GIVEN_BACK = ('rbx', 'rbp', 'r12', 'r13', 'r14', 'r15')         # what a function has to leave as it was


def own_stack(f: Frames) -> bool:
    """Whether a function puts something on its own stack."""
    return any(u[:2] == ('store', STACK) for u in f.uses[f.p.entry])


def memory_use(sources: list[tuple[str, str]], given: Given, pointers: Optional[list[int]], void: bool) -> Use:
    """What these functions load and store, or a Problem if one uses memory in a way that cannot be drawn."""
    found = [frames(*s) for s in sources]
    for (_, name), f in zip(sources, found):
        if above := f.above():
            kind, _, at, size = above[0]
            what = 'its return address' if at is not None and at < 8 else 'the stack of its caller, where a seventh argument would be'
            raise Problem(f'{name} {kind}s {what}, which is not supported yet')
        end = f.ends[f.p.entry]
        if end is not None and end.regs[STACK] != (STACK, 8):
            raise Problem(f'{name} does not return with the stack pointer that it was called with')
        if len(sources) > 1 and end is not None and (lost := [r for r in GIVEN_BACK if end.regs[r] != (r, 0)]):
            raise Problem(f'{name} changes {" and ".join(lost)}, which its caller still needs, and does not give {"it" if len(lost) == 1 else "them"} back')
    writes = any(f.outside('store') for f in found)
    reads = pointers is not None or bool(given.pointers) or any(f.outside('load') for f in found)
    if void and not writes:
        raise Problem('--void is for a function that stores something for its caller, and this one does not')
    if given.apart and not writes:
        given.apart.clear()                  # nothing is stored, so that does not matter
    into = {i for f in found for i in f.pointers()} | set(pointers or []) | set(given.pointers)
    kept = writes and any(map(own_stack, found))
    # one may ignore an argument that the other needs, or that the caller says something about
    most = max(given.pointers, default=0) if len(sources) == 1 else max(*(f.p.inputs() for f in found), *given.pointers, 0)
    return Use(writes, reads and not writes, kept, sorted(i for i in into if i > len(given.known)), most)


def optimizer(path: str, function: str, known: list[Any], out: str, use: Use, apart: list[Apart], data: str = '', version: int = 1) -> Optimizer:
    # the rules are the ones in the directory, so that they can be extended there
    prog = load_with_rules(path, 'lib.x86.optimize')
    if use.writes:
        return Pointers(prog, function, known, out, use.pointers, apart, version)
    return Optimizer(prog, function, known, out, use.pointers if use.reads else None, data, version)


AWAY = "no pointer that it is given leads to the function's own stack, however far a loop goes"


def optimize(file: str, name: str, inputs: list[Any], out: str, pointers: Optional[list[int]] = None,
             void: bool = False, march: str = 'x86-64', away: bool = False) -> None:
    """Write an optimized version of the function `name`, for what the diagrams in `inputs` say about its arguments, and the proof."""
    given = read_given(inputs)
    known = given.known
    folder = os.path.dirname(os.path.abspath(file))
    if not out.isidentifier() or out == name:
        raise Problem('--as takes a plain name, different from the function')
    paths = {k: os.path.join(folder, out + k) for k in ('.chyp', '_proof.chyp', '.s')}
    for p in paths.values():
        ours(p, MADE)
    # a diagram may not be called like a box or a file of the prelude
    drawn = name + '_asm' if name in PRIMS or os.path.exists(os.path.join(PRELUDE, name + '.chyp')) else name
    use = memory_use([(file, name)], given, pointers, void)
    writes, reads, pointers = use.writes, use.reads, use.pointers
    source = draw_asm(file, name, drawn, folder, writes, reads, void=void, kept=use.kept, least=use.arguments)
    print(f'wrote {source}')

    def attempt(choosing: bool) -> tuple[bool, bool]:
        """Whether it was written, and whether a test was written as a choice."""
        def rewrite(path: str, function: str, values: list[Any], use: Use, apart: list[Apart]) -> Optimizer:
            o = optimizer(path, function, values, out, use, apart, version=VERSIONS[march])
            o.choosing = choosing
            o.run_rules()
            return o
        o = deeply(lambda: rewrite(source, drawn, known, use, given.apart))
        said = ' '.join(map(str, inputs)) or 'nothing'
        about = f'{MADE[2:]}\n{name} of {os.path.basename(file)}, with known arguments: {said}'
        with open(paths['.chyp'], 'w') as f:
            f.write(o.program(about))
        print(f'wrote {paths[".chyp"]}: {sum(p.body.num_edges() for p in o.parts)} boxes, after {o.count} rewrites')
        with open(paths['_proof.chyp'], 'w') as f:
            f.write(o.proof(about, drawn))
        r = quick(lambda: check_file(paths['_proof.chyp'], again=False))
        if not r.ok:
            raise Rejected(rejected(r, 'the proof'))
        print(f'wrote {paths["_proof.chyp"]}, and checked it: {r.meaning}')
        if os.path.exists(paths['.s']):
            os.remove(paths['.s'])         # it was about the previous version
        add_prelude(folder, 'x86.pick')
        rules = picks(library(folder))
        left = [p - len(known) for p in pointers]
        apart = [Apart(tuple(p - len(known) for p in a.pointers), a.size) for a in given.apart]
        gone = on_stack(o.parts, rules, left if writes else ()) if away and (reads or writes) else 0
        given_too = f'# given, not proved: {AWAY}\n' if gone else ''
        text = f'{MADE}\n# {name} with known arguments: {said}\n{given_too}' + assembly(o.parts, rules, reads or writes, left if writes else (), apart, away)

        # read the new assembly back: its diagram must rewrite to the same one
        with tempfile.TemporaryDirectory() as tmp:
            lib = os.path.join(tmp, LIBRARY)
            shutil.copytree(PRELUDE, lib)
            used = library(folder)
            for path in glob.glob(os.path.join(used, '**', '*.chyp'), recursive=True):        # the rules may have been changed there
                to = os.path.join(lib, os.path.relpath(path, used))
                if used != folder or os.path.exists(to):
                    os.makedirs(os.path.dirname(to), exist_ok=True)
                    shutil.copy(path, to)
            for f_name in rule_files(folder):                 # and some may be next to the program
                if not os.path.exists(os.path.join(lib, f_name)):
                    shutil.copy(os.path.join(folder, f_name), tmp)
            back = os.path.join(tmp, out + '.s')
            with open(back, 'w') as f:
                f.write(text)
            kept = writes and own_stack(frames(back, out))           # it may have put registers there, and numbers
            again = deeply(lambda: rewrite(draw_asm(back, out, out + '_read', tmp, writes, reads, void=void, kept=kept, least=max(0, use.arguments - len(known))), out + '_read', [],
                                           replace(use, pointers=left), apart))
            if not same_program(o.parts, again.parts, rules, reads or writes, left if writes else (), away):
                return False, o.chosen or again.chosen
        with open(paths['.s'], 'w') as f:
            f.write(text)
        count = sum(l.startswith('\t') and not l.startswith('\t.') for l in text.splitlines())
        print(f'wrote {paths[".s"]}: {count} instructions, which mean the same when read back')
        if gone:
            print(f'given with --away, not proved: {AWAY}. So {gone} stores to that stack are left out')
        return True, o.chosen

    done, chosen = attempt(True)
    if not done and chosen:                  # the choices were not found again
        done, _ = attempt(False)
    if not done:
        raise Rejected('FAIL the assembly does not mean the same when read back, so it was not written')


def data_module(name: str, tables: dict[int, tuple[int, int]]) -> str:
    """A chyp file with one box that stores the tables of assembly files in a memory."""
    d = Diagram(1)
    m = d.inputs[0]
    for at, (size, v) in sorted(tables.items(), reverse=True):
        m = d.box(f'x86_store{8 * size}', [d.value(v), d.value(at), m])[0]
    g = d.graph([m])
    gens = sorted({str(g.edge_data(e).value) for e in g.edges() if not g.source(e)})
    return (f'{MADE}\n# The tables that the assembly files keep next to the code, put in the given memory.\n'
            + 'import lib.x86\n' + ''.join(f'gen {n} : 0 -> 1\n' for n in gens) + f'\ndef {name} = {term(g)}\n')


def prove_equal(first: tuple[str, str], second: tuple[str, str], inputs: list[Any], out: str, folder: str,
                pointers: Optional[list[int]] = None, back: bool = False,
                void: bool = False) -> None:
    """Rewrite two assembly functions to the same diagram, and write that as one proof."""
    given = read_given(inputs)
    use = memory_use([first, second], given, pointers, void)
    folder = os.path.abspath(folder)
    os.makedirs(folder, exist_ok=True)
    if not out.isidentifier():
        raise Problem('--as takes a plain name')
    path = os.path.join(folder, out + '.chyp')
    ours(path, MADE)
    drawn = []
    tables: dict[int, tuple[int, int]] = {}
    for file, function in (first, second):
        name = f'{re.sub(r"[^A-Za-z0-9_]", "_", os.path.splitext(os.path.basename(file))[0])}_{function}'
        data: list[tuple[int, int, int]] = []
        source = draw_asm(file, function, name, folder, use.writes, use.reads, name + '.', data, SHORT, void, use.kept, use.arguments)
        for at, size, v in data:
            if tables.setdefault(at, (size, v)) != (size, v):
                raise Problem('the two functions use different tables, which is not supported yet')
        drawn.append((name, source))
    if tables:
        # both functions are given the same memory, which holds the tables of both files
        with open(os.path.join(folder, f'{out}_data.chyp'), 'w') as f:
            f.write(data_module(f'{out}_data', tables))
        for _, source in drawn:
            with open(source) as f:
                text = f.read()
            with open(source, 'w') as f:
                f.write(re.sub(r'^import ', f'import {out}_data\nimport ', text, count=1, flags=re.M))

    def rewritten(searching: bool, by_digits: bool) -> list[tuple[str, Optimizer]]:
        sides = []
        for k, (name, source) in enumerate(drawn, 1):
            o = optimizer(source, name, given.known, f'{out}_side{k}', use, given.apart, f'{out}_data' if tables else '', max(VERSIONS.values()))
            o.for_equality()
            o.value_names = f'val{k}_'           # both are in one proof
            o.searching, o.by_digits = searching, by_digits
            deeply(o.run_rules)
            if len(o.parts) > 1:
                raise Problem('NOT PROVED: a loop or a test is left')
            sides.append((name, o))
        return sides
    (one, left), (two, right) = rewritten(True, False)
    # only one of them gets its products from 32-bit ones, so open those of the other too
    if ('x86_mulu32' in names(left.result)) != ('x86_mulu32' in names(right.result)):
        (one, left), (two, right) = rewritten(False, True)
    if not find_iso(left.result, right.result):
        raise Problem(f'NOT PROVED: {first[1]} and {second[1]} were rewritten to different diagrams')
    said = ' '.join(map(str, inputs)) or 'nothing'
    about = (f'{MADE}\n# {first[1]} of {os.path.basename(first[0])} and {second[1]} of '
             f'{os.path.basename(second[0])} are equal, with known arguments: {said}\n')
    modules = sorted({one, two})
    if isinstance(left, Pointers) and isinstance(right, Pointers):
        proof, here, there = overlap.equality(out, left, right, modules, False)
        backwards = overlap.equality(out, left, right, modules, True)[0] if back else ''
    else:
        proof, here, there = equality(out, left, right, modules), term(left.whole), term(right.whole)
        backwards = way_back(out, left, right) if back else ''
    with open(path, 'w') as f:
        f.write(about + proof)
    way = os.path.join(folder, f'{out}_back.chyp')
    if back:
        ours(way, MADE)
        with open(way, 'w') as f:
            f.write(f'{MADE}\n# The walk from the second function back to the first.\n' + backwards)
    r = quick(lambda: check_file(path))
    if not r.ok:
        raise Rejected(rejected(r, 'the proof'))
    if back and not (r := quick(lambda: check_file(way))).ok:
        raise Rejected(rejected(r, 'the way back'))
    print(f'proved, in {path}, by {len(left.parts[0].steps) + len(right.parts[0].steps) - 2} rewrites:')
    print(f'     {here}\n   = {there}')
    if r.assumed:
        print(f'     assumes: {", ".join(r.assumed)}')
    print('     This is about what they compute. That neither of them stops the processor, by a division by 0 or an address where nothing is,\n     is not part of the proof.')
