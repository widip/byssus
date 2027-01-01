"""A whole native program: its functions from `_start` on, its data and memory, and the proof of how its instructions were picked."""
from __future__ import annotations

import re
from collections import Counter
from dataclasses import dataclass
from typing import Optional

from ..diagram import Unsupported, term
from ..rewriter import names
from ..shapes import rows
from .native import ARGS, CELL, COUNTING, LINUX, NAME, SYMBOL, TROUBLES, Compiler, Function, pack, pair_count
from .registers import REG
from .lines import LOW, REGISTERS as POOL
from .write import Writer, row_count, written

ENTRY = 'start'                                  # in process.chyp
ROOM = 32                                        # bytes, for `room`
HEAP = 1 << 30                                   # bytes for pairs. Linux only gives what is used
MACHINE = 1 << 24                                # bytes for machine code that the program makes itself
STACK = 1 << 28                                  # bytes, when there is recursion. Linux only gives what is used
SPARE = 1 << 16                                  # what is left for functions that do not recur
STARTS = {LINUX: ('rsp', 'Linux starts here: rsp points to argc'),      # system -> what `enter` gets, and a remark
          'qemu': ('rdx', 'the firmware calls this: rdx points to its table')}
ARGUMENTS = 1 << 15                              # bytes, for `qemu.line`
PARTS = 256                                      # bytes, for `parts.room`
LINE = 1 << 12                                   # bytes, for `read.room`
PATHS = 1 << 14                                  # bytes, for `file.room`


@dataclass
class Proof:
    """How the instructions of one piece were picked, as a chyp theorem."""
    name: str
    text: str                                    # what comes after the name
    gens: dict[str, tuple[int, int]]             # the boxes in it that x86/pick_checked.chyp does not have
    size: int                                    # how many rewrites


def picked(c: Compiler) -> list[Proof]:
    """The rewriting of every piece, from a diagram of numbers to one of instructions."""
    out = []
    used: Counter[str] = Counter()
    for f in c.functions.values():
        for k, p in f.pieces.items():
            if not p.steps or f.left is not None and k not in f.left:
                continue
            gens = c.picker.others(p.drawn)
            for _, others, _ in p.steps:
                gens.update(others)
            name = 'picked.' + re.sub(r'\W', '.', p.name)
            used[name] += 1
            if used[name] > 1:
                name += f'.v{used[name]}'
            text = f'  {term(p.drawn)}\n' + ''.join(f'  = {text} by {r}\n' for text, _, r in p.steps)
            out.append(Proof(name, text, gens, len(p.steps)))
    return out


def proof_file(proofs: list[Proof]) -> str:
    """A chyp file with these theorems. The chyp kernel checks each step."""
    gens = {n: ab for p in proofs for n, ab in p.gens.items()}
    lines = ['# How the instructions were picked, piece by piece: a diagram of numbers, and the same',
             '# in boxes that are instructions. The rules are in lib/x86/pick_checked.chyp.', 'import lib.x86.pick_checked', '',
             *(f'gen {n} : {a} -> {b}' for n, (a, b) in gens.items()), '']
    return '\n'.join(lines) + '\n' + '\n'.join(f'rewrite {p.name} :\n{p.text}' for p in proofs)


def settle_stops(c: Compiler) -> dict[str, Writer]:
    """Which functions may really stop, now that all are compiled: a check counted while they were drawn, and may be of a number
    that nobody needs. Gives what write.py has found for each of them."""
    writers = {f.label: Writer(c, f) for f in c.functions.values()}
    find_stops(c, writers)
    dead_ends(c, writers)
    return writers


def dead_ends(c: Compiler, writers: dict[str, Writer]) -> None:
    """Where the program always stops because a number never fits in 64 bits, drop the code after that: in the piece itself, in the functions
    that call one that always stops, and the functions that nothing calls then."""
    c.reasons = {f.label: reasons(c, f, {f.label: f for f in c.functions.values()}) for f in c.functions.values()}
    todo = [f for f in c.functions.values() if writers[f.label].always_stops()]
    while todo:
        cut = {w.f.label: w for w in (Writer(c, f) for f in todo) if w.short}
        writers.update(cut)
        new = {n for n, w in cut.items() if not w.comes_back() and w.f.first[0] != ('quote', ENTRY)} - c.hopeless
        c.hopeless |= new
        todo = [f for f in c.functions.values() if writers[f.label].calls(new)]
    if not any(w.short for w in writers.values()):
        return
    for f in c.functions.values():
        if writers[f.label].short:
            f.left, f.short = set(writers[f.label].blocks) & f.pieces.keys(), writers[f.label].short
    find_stops(c, writers)


def reasons(c: Compiler, f: Function, functions: dict[str, Function]) -> set[int]:
    """Why a function may stop, with those that it calls."""
    found: set[int] = set()
    seen, todo = {f.label}, [f]
    while todo:
        g = todo.pop()
        found |= c.troubles_of([g])
        if any(p.end == 'leave' for p in g.pieces.values()):
            return set(TROUBLES)                 # it goes on in a function that is only known when it runs
        new = {n.split('.', 1)[1] for n in g.boxes if n.startswith('call.')} - seen
        seen |= new
        todo += [functions[n] for n in new]
    return found


def leave_out(c: Compiler, first: Function, writers: dict[str, Writer], entries: dict[str, Function]) -> None:
    """Drop the functions that nothing calls any more."""
    functions = {f.label: f for f in c.functions.values()}
    boxes = {n: {op.box for b in w.blocks.values() for op in b.ops} for n, w in writers.items()}
    todo = [first.label, *(f.label for f in entries.values() if c.bodies or c.cells)]
    seen = set(todo)
    while todo:
        label = todo.pop()
        new = {n.split('.', 1)[1] for n in boxes[label] if n.startswith(('call.', 'checked.', 'code.'))}
        new |= {entries[m].label for n in boxes[label] if n.startswith(('quoted.', 'named.')) and (m := n.split('.', 1)[1]) in entries}
        new |= {p.goto for p in functions[label].pieces.values() if p.goto}
        new &= functions.keys() - seen
        seen |= new
        todo += new
    c.behind = {k: f for k, f in c.functions.items() if f.label not in seen}
    c.functions = {k: f for k, f in c.functions.items() if f.label in seen}


def find_stops(c: Compiler, writers: dict[str, Writer]) -> None:
    users: dict[str, set[str]] = {}
    for f in c.functions.values():
        f.boxes = writers[f.label].needed()
        for n in f.boxes:
            if n.startswith('call.'):
                users.setdefault(n[5:], set()).add(f.label)
    stops = {f.label for f in c.functions.values() if f.asked or f.recurs or any(b.piece.end in ('stop', 'leave') for b in writers[f.label].blocks.values())
             or any(n.endswith(('.jo', '.jne')) for n in f.boxes)}
    todo = list(stops)
    while todo:
        new = users.get(todo.pop(), set()) - stops
        stops |= new
        todo += new
    for f in c.functions.values():
        f.stops = f.label in stops


def reads(texts: dict[str, str], label: str, register: str) -> bool:
    """Whether a function may look at what is in this register when it starts."""
    own = {n for n, (whole, _) in REG.items() if whole == register}
    asked, starts = {label}, [label]
    while starts:
        name = starts.pop()
        if name not in texts:
            return True                          # a C library, or an address
        lines = texts[name].splitlines()
        labels = {l[:-1]: i for i, l in enumerate(lines) if l.endswith(':')}
        todo, seen = [0], set()
        while todo:
            i = todo.pop()
            if i in seen or i >= len(lines):
                continue
            seen.add(i)
            line = re.sub(r'#.*', '', lines[i]).rstrip()
            if not line or line.endswith(':'):
                todo.append(i + 1)
                continue
            op, _, given = line.strip().partition('\t')
            if op in ('ret', 'hlt'):
                continue
            if op == 'syscall' or op.startswith('rep'):
                return True
            if op == 'call' or op == 'jmp' and given not in labels:
                if given not in asked:
                    asked.add(given)
                    starts.append(given)
                continue                         # after a call it is another number
            if op[0] == 'j':
                todo += [labels[given]] if given in labels else []
                todo += [i + 1] if op != 'jmp' else []
                if given not in labels:
                    return True
                continue
            found = re.findall(r'%(\w+)', given)
            if own & set(found):
                if op in ('movq', 'movabsq', 'leaq') and given.endswith(f'%{register}') and sum(r in own for r in found) == 1:
                    continue                     # it gets another number
                return True
            todo.append(i + 1)
    return False


def compiled(c: Compiler) -> str:
    """The whole program, from `_start`."""
    program = ('quote', ENTRY)
    start = pack([('quote', 'main'), ('w', 0), ('pair', ('mem', 0), ('out', 0))])
    first, _ = c.function(program, start)
    if first.stops:
        raise Unsupported(f'{ENTRY} itself may stop, and nothing would say why')
    given, remark = STARTS[c.system]
    entries: dict[str, Function] = {}
    pairs: list[str] = []
    while True:
        new = sorted({n.split('.', 1)[1] for f in c.functions.values() for p in f.pieces.values()
                      for n in names(p.picked) if n.startswith(('quoted.', 'named.'))} | c.quoted.keys() - entries.keys())
        new = [n for n in new if n not in entries]
        if new:
            entries[new[0]] = c.entry(new[0])
            if c.bodies:
                c.value(c.rt.codes[c.spoken(new[0])])
        elif len(pairs) < len(c.cells):          # what is in them may lead to more pairs, and more names
            pair = list(c.cells)[len(pairs)]
            pairs.append(f'{c.cells[pair]}:\n\t.quad\t' + ', '.join(str(x) for v in pair for x in c.value(v)) + '\n')
        else:
            break
    if any(any(rows(x)) for f in c.functions.values() for k in f.pieces for x in k):
        for name in ('keep', 'drop'):
            c.function(('quote', 'heap.array.' + name), ('pair', ('w', 0), ('mem', 0)))
            assert not c.functions[row_count(name)].stops
    if any(p.pairs for f in c.functions.values() for p in f.pieces.values()):
        for name in COUNTING:
            c.function(('quote', 'heap.' + name), pack([('w', 0)] * (2 if name in ('keep', 'drop') else 1) + [('mem', 0)]))
            assert not c.functions[pair_count(name)].stops
            c.wipes[c.functions[pair_count(name)].label] = set(POOL)
    # Now it is known why the program may stop, so compile the start again, with only the messages for that
    writers = settle_stops(c)
    if cut := any(w.short for w in writers.values()):
        leave_out(c, first, writers, entries)
        entries = {n: f for n, f in entries.items() if any(f is g for g in c.functions.values())}
    c.troubles = c.found_troubles()
    c.forget(first.first)
    first, _ = c.function(program, start)
    writers = {n: w for n, w in writers.items() if any(w.f is f for f in c.functions.values())}
    boxes = {n for f in c.functions.values() for p in f.pieces.values() if f.label not in writers or not cut for n in names(p.picked)}
    if cut:
        boxes |= {op.box for w in writers.values() for b in w.blocks.values() for op in b.ops}
    c.texts = {t: l for t, l in c.texts.items() if 'text.' + l.removeprefix('.L') in boxes}
    for f in c.functions.values():
        for k, form in f.uses.items():
            if k in c.behind:
                continue                         # it is called only behind a number that never fits
            if k not in c.functions or form not in (None, c.functions[k].result) or f.calls.get(k, c.functions[k].label) != c.functions[k].label:
                raise Unsupported(f'{f.name} was compiled for another version of what it calls; please report this')
    recurs = any(f.recurs for f in c.functions.values())
    c.starts = first.label
    order = [first, *(f for f in c.functions.values() if f is not first)]
    texts = {}
    for name in COUNTING if c.wipes else ():
        if pair_count(name) not in c.functions:
            continue
        f = c.functions[pair_count(name)]
        texts[f.label] = text = written(c, f, writers.get(f.label))
        calls = re.findall(r'call\t(\S+)', text)
        c.wipes[f.label] = {*ARGS[:len(f.inputs) - 1], *(r for r in POOL if any('%' + n in text for n in [low[r] for low in LOW.values()]))}.union(
            *(c.wipes[n] for n in calls))
    texts = {f.label: texts.get(f.label) or written(c, f, writers.get(f.label)) for f in order}
    # argc and argv are only passed on if the program may look at them
    head = f'\t.text\n\t.globl\t_start\n_start:                                  # {remark}\n' + f'\tmovq\t%{given}, %rdi\n' * reads(texts, first.label, 'rdi')
    parts = [head + '\tmovq\t$stack.top, %rsp\n' * recurs, *texts.values()]
    if c.texts:
        parts.append('\n\t.section\t.rodata\n' + ''.join(
            f'{l}:\n\t.ascii\t"{t.replace("_", " ")}\\n"\n' for t, l in ((t.rstrip(chr(10)), l) for t, l in c.texts.items())))
    if entries:
        # the pair (tag . name) that a quoted program is. Before the text of the name is where its code is
        parts.append('\n\t.section\t.rodata\n')
        for n, f in entries.items():
            quote, name, text = c.address('quoted.' + n), c.address('named.' + n), c.spoken(n)
            parts[-1] += (f'\t.balign\t8\n{quote}:\n\t.quad\t{SYMBOL}, {c.symbol(c.rt.quotes[text][0])}, {NAME}, {name}\n'
                          + (f'\t.quad\t{c.value(c.rt.codes[text])[1]}\n' if c.bodies else '') +
                          f'\t.quad\t{f.label}, {len(text.encode())}\n{name}:\n\t.ascii\t"{text}"\n')
    if pairs:                                    # the programs of the definitions, as `body` gives them
        parts.append('\n\t.section\t.rodata\n\t.balign\t8\n' + ''.join(pairs))
    used = c.symbols                             # c.symbols keeps all: `compare` in meaning.py reads diagrams from before the unused ones went
    if cut and not entries and not pairs:
        used = {s: l for s, l in used.items() if 'symbol.' + l.removeprefix('.L') in boxes}
    if used:
        parts.append('\n\t.section\t.rodata\n' + ''.join(
            f'\t.balign\t8\n\t.quad\t{len(s.encode())}\n{l}:\n\t.ascii\t"{s}"\n' for s, l in used.items()))
    if any('heap.' in p and '(%rip)' in p for p in parts):
        parts.append(f'\n\t.data\n\t.balign\t8\nheap.free:\n\t.quad\theap\nheap.cells:\n\t.quad\t0\nheap.array.free:\n\t.quad\t0\n'
                     f'\n\t.bss\n\t.balign\t{CELL}\nheap.nil:\n\t.zero\t{CELL}\nheap:\n\t.zero\t{HEAP}\nheap.end:\n')
    if any('jit.memory.free(%rip)' in p for p in parts):
        # a part of memory where bytes can be written and also be run as instructions
        parts.append('\n\t.data\n\t.balign\t8\njit.memory.free:\n\t.quad\tjit.memory\n'
                     f'\n\t.section\t.jit,"awx",@nobits\n\t.balign\t4096\njit.memory:\n\t.zero\t{MACHINE}\njit.memory.end:\n')
    if any('read.room(%rip)' in p for p in parts):
        parts.append(f'\n\t.bss\nread.room:\n\t.zero\t{LINE}\n')
    if any('parts.room(%rip)' in p for p in parts):
        parts.append(f'\n\t.bss\n\t.balign\t16\nparts.room:\n\t.zero\t{PARTS}\n')
    if any('file.room(%rip)' in p for p in parts):
        parts.append(f'\n\t.bss\n\t.balign\t16\nfile.room:\n\t.zero\t{PATHS}\n')
    if any('\troom(%rip)' in p or ' room(%rip)' in p for p in parts):
        parts.append(f'\n\t.bss\nroom:\n\t.zero\t{ROOM}\n')
    if any('qemu.line(%rip)' in p for p in parts):
        parts.append(f'\n\t.bss\n\t.balign\t8\nqemu.line:\n\t.zero\t{ARGUMENTS}\n')
    if recurs:
        parts.append(f'\n\t.bss\n\t.balign\t16\nstack:\n\t.zero\t{SPARE}\nstack.floor:\n\t.zero\t{STACK}\nstack.top:\n')
    return '\n'.join(parts) + '\t.section\t.note.GNU-stack,"",@progbits\n'
