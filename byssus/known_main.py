"""A whole program for command line arguments that are known before it is compiled: `byssus optimize power.chyp main 5 id --as power5`.

`main` of power.chyp is `two.arguments ; power * id ; print`. With 5 for the first argument it becomes

    def main.known = one.argument ; power5_power * id ; print

where power5_power is `power` specialized to 5, with a proof. Both are written to build/, and then the program is compiled as any other.
On trust is that `one.argument ; n.5 * id * id` is `two.arguments` of a program that was started with 5 first: it follows from what they do.
"""
from __future__ import annotations

import multiprocessing
import os
import re
import traceback
from typing import Any, Optional, Union

from .check import check_file, quick
from .diagram import Diagram, Unsupported, term
from .export import giving
from .files import MAIN_READS, Problem, loaded, ours
from .kernel.graph import Graph
from .loader import PRIMS, Loaded, constant
from .prove import ProofFailed, proof_text
from .release import SMALL, TIMES, Calls, compared, packed, replaced
from .rewriter import redraw
from .runtime import RunError, Runtime, Stopped, deeply
from .specialize import export, with_supercompiler
from .values import show_inputs
from .x86.given import Given, arguments

MADE = '# Made by byssus optimize.'
SECONDS = 20                     # for one call. After that it stays as it is


def read_known(texts: list[Union[str, int]]) -> list[Optional[int]]:
    """What each argument is: a number, or None for `id`, which is any."""
    out: list[Optional[int]] = []
    for text in map(str, texts):
        out += [int(text)] if re.fullmatch(r'-?[0-9]+', text.strip()) else arguments(text, len(out), Given())
    for k, v in enumerate(out, 1):
        if v is not None and not -2**63 <= v < 2**63:
            raise Problem(f'argument {k} is {v}, which does not fit in 64 bits, so the program would only say that')
    return out


def runs(box: str) -> bool:
    """These boxes run also if nobody uses what they give: that may stop the program, or never end. The others are numbers and operations."""
    return constant(box) is None and (box not in PRIMS or box in ('run', 'stop', 'checked'))


def filled(main: Graph, known: list[Optional[int]]) -> Graph:
    """`main` with these arguments written in it. What reads the arguments only asks for the others."""
    d, wire = redraw(main, keep=runs)
    n = len(known)
    readers = [k for k, (box, _, _) in enumerate(d.boxes) if box in MAIN_READS]
    if len(readers) != 1:
        raise Problem(f'main has to get its arguments from one of {", ".join(MAIN_READS)}, so that it is clear which are known')
    box = d.boxes[readers[0]][0]
    if MAIN_READS.index(box) != n:
        raise Problem(f'main reads its arguments with {box}, and here {"is" if n == 1 else "are"} {n}. Write id for one that is not known')
    new = Diagram(len(main.inputs()))
    now = dict(zip(d.inputs, new.inputs))
    for k, (box, ins, outs) in enumerate(d.boxes):
        if k != readers[0]:
            now.update(zip(outs, new.box(box, [now[v] for v in ins], len(outs))))
            new.stay.update(now[v] for v in outs if v in d.stay)
            continue
        left = n - sum(v is not None for v in known)
        got = list(new.box(MAIN_READS[left], [now[v] for v in ins], left + 1))
        now[outs[-1]] = got.pop()
        for v, out in zip(known, outs):
            now[out] = got.pop(0) if v is None else new.value(v)
    return new.graph([now[wire[v]] for v in main.outputs()])


def known_first(g: Graph, defs: dict[str, Graph], calls: Calls) -> tuple[Graph, dict[str, Graph]]:
    """Where a box gets a known number after one that is not known, a new box that takes the known ones first. And what those boxes are."""
    d, wire = redraw(g, keep=runs)
    made: dict[str, Graph] = {}
    label = {w: box for box, _, outs in d.boxes for w in outs}
    for k, (box, ins, outs) in enumerate(d.boxes):
        if box not in defs or len(outs) != 1 or not calls.reached(box) & calls.again:
            continue
        known = [isinstance(constant(label.get(w, '')), int) for w in ins]
        order = sorted(range(len(ins)), key=lambda i: not known[i])
        if any(known) and order != list(range(len(ins))):
            name = f'{box}.known.{"".join(str(i + 1) for i in order)}'
            inner = Diagram(len(ins))
            made[name] = inner.graph(inner.box(box, [inner.inputs[order.index(i)] for i in range(len(ins))]))
            d.boxes[k] = name, [ins[i] for i in order], outs
    return d.graph([wire[v] for v in g.outputs()]), made


def specialized(prog: Loaded, name: str, known: tuple[Any, ...], every: bool, out: str, build: str) -> str:
    """Write the program for this call, and its proof if there is one. Says how sure it is that they are the same."""
    path, proof = os.path.join(build, out + '.chyp'), os.path.join(build, out + '_proof.chyp')
    source = os.path.splitext(os.path.basename(prog.path))[0]
    about = f'{MADE[2:]}\n{name}, with this known: {show_inputs(list(known), 300)}'
    calls = Calls(prog)
    for p in (path, proof):
        ours(p, MADE)
        if os.path.exists(p):
            os.remove(p)
    if every:
        module = deeply(lambda: giving(calls.rt.run_code(calls.rt.quotes[name], packed(list(known))), out))
    else:
        module = deeply(lambda: export(with_supercompiler(prog), name, list(known), out))
    if module.boxes() > max(SMALL, TIMES * calls.size(name)):
        raise Unsupported(f'the program for it has {module.boxes()} boxes, which is too many')
    with open(path, 'w') as f:
        f.write(module.text(about))
    if every:
        return 'worked out by running it'
    try:
        text = deeply(lambda: proof_text(prog, Runtime(prog), module,
            f'{about}\nThe theorems say that {out}.chyp computes the same thing.', source, name, list(known)))
        with open(proof, 'w') as f:
            f.write(text)
        report = quick(lambda: check_file(proof))
        if report.ok and report.meaning:
            return f'proved, in {proof}: {report.meaning}'
    except (ProofFailed, Unsupported):
        pass
    if os.path.exists(proof):
        os.remove(proof)
    if why := compared(calls.rt, Runtime(loaded(path)), name, known, out):
        raise Unsupported(why)
    return 'compared on samples, not proved'


def in_time(prog: Loaded, *call: Any) -> tuple[bool, str]:
    """`specialized` in a process of its own, because nobody can say how long it takes. Whether there is a program, and how sure it is or why not."""
    fork = multiprocessing.get_context('fork')
    here, there = fork.Pipe(False)

    def work() -> None:
        try:
            there.send((True, specialized(prog, *call)))
        except (Unsupported, RunError, Problem, Stopped, ProofFailed) as e:
            there.send((False, str(e).splitlines()[0] if str(e) else type(e).__name__))
        except Exception:                        # a mistake of ours, which nobody would notice as a program that stays as it is
            there.send((None, traceback.format_exc()))
    p = fork.Process(target=work, daemon=True)
    p.start()
    there.close()
    try:
        done, why = here.recv() if here.poll(SECONDS) else (False, f'the supercompiler was not done in {SECONDS} seconds')
        if done is None:
            raise RuntimeError(why)
        return done, why
    except EOFError:
        return False, 'the supercompiler broke off'
    finally:
        p.kill()
        p.join()


def with_known(path: str, known: list[Union[str, int]], out: str, build: str) -> Loaded:
    """The program for these arguments. The files are in build/."""
    prog = loaded(path)
    if 'main' not in prog.defs:
        raise Problem(f'{path} has no `def main`')
    target = os.path.join(build, out + '_main.chyp')
    ours(target, MADE)
    if os.path.exists(target):
        os.remove(target)
    numbers = read_known(known)
    calls = Calls(prog)
    g, turned = known_first(filled(prog.defs['main'], numbers), prog.defs, calls)
    source = os.path.splitext(os.path.basename(path))[0]
    shown = ' '.join('id' if v is None else str(v) for v in numbers)
    head = f'{MADE}\n# main of {source}.chyp, for the arguments {shown}: id is one that is not known yet.\nimport {source}\n'
    base, first_file = prog, path
    if turned:                                   # in a file of its own, because the proofs import it
        first_file = os.path.join(build, out + '_turned.chyp')
        ours(first_file, MADE)
        with open(first_file, 'w') as f:
            f.write(f'{MADE}\n# These take the arguments that are known before the others.\nimport {source}\n'
                    + ''.join(f'\ndef {n} = {term(b)}' for n, b in turned.items()) + '\n')
        base = loaded(first_file)
        head = head.replace(f'import {source}\n', f'import {out}_turned\n')

    def write(g: Graph, more: list[str]) -> Loaded:
        boxes = {str(g.edge_data(e).value): (len(g.source(e)), len(g.target(e))) for e in g.edges()}
        there = base.state.graphs
        gens = ''.join(f'gen {n} : {a} -> {b}\n' for n, (a, b) in sorted(boxes.items())
                       if constant(n) is not None and n not in there)
        with open(target, 'w') as f:
            f.write(head + ''.join(f'import {m}\n' for m in more) + f'\n{gens}\ndef main.known = {term(g)}\n')
        made = loaded(target)
        made.state.defs['main'], made.codes['main'] = made.defs['main.known'], made.codes['main.known']
        return made
    made = write(g, [])
    names: list[str] = []
    stay: set[str] = set()
    while True:
        # one after the other, because each changes the diagram that the next is found in
        found = next((f for f in Calls(made).found(os.path.dirname(path)) if f[0] == 'main' and repr(f[2:]) not in stay), None)
        if found is None:
            return made
        _, e, box, first, every = found
        if every and len(first) > 1:
            first, every = first[:-1], False     # the last one can stay as it is: it is worked out while compiling
        name = f'{out}_{re.sub(r"[^A-Za-z0-9_]", "_", box)}' + (f'_{len(names) + 1}' if names else '')
        works, said = in_time(base, box, first, every, name, build)
        if not works:
            print(f'{box} with {show_inputs(list(first), 60)} stays as it is: {said}')
            stay.add(repr(found[2:]))
            continue
        names.append(name)
        print(f'{box} is specialized to {show_inputs(list(first), 60)}: {said}')
        d, wire = redraw(g := replaced(made.defs['main'], e, len(first), name), keep=runs)
        g = d.graph([wire[v] for v in g.outputs()])          # without the numbers that nobody needs now
        made = write(g, names)
