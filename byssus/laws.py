"""Laws that a program must keep: people write them, and whoever changes the program has to prove them again.

    program files   anybody may change them
    laws.chyp       imports the program and says the laws, as rules without proofs
    given.chyp      if needed: definitions that the laws use, and rules that are taken on trust
    proof.chyp      a `rewrite` or `theorem` for each law, with the same name and the same sides. Nobody has to read it

`byssus laws DIR` ends with one line: all laws are proved, or which are not. The seal in that line is made of everything that people have to
read: the two files above, and what given.chyp imports. `--seal` refuses any other, so keep it where the author of the program can't write.
"""
from __future__ import annotations

import hashlib
import os
from typing import Optional

from .check import by_form, check_file, labels, meant
from .files import Problem
from .kernel.matcher import find_iso
from .kernel.parts import ApplyTacticPart, RewritePart
from .loader import LIBRARY, PRIMS, Loaded, load, parse_file, used_rules

LAWS, GIVEN, PROOF = 'laws.chyp', 'given.chyp', 'proof.chyp'


def reached(path: str) -> set[str]:
    """This file and all that it imports, as real paths."""
    return {p for p, _ in parse_file(path).imported}


def same_meaning(laws: Loaded, proof: Loaded, name: str) -> str:
    """A box that the law can reach and that is another one in the proof, or ''."""
    rule = laws.state.rules[name]
    seen: set[str] = set()
    todo = [rule.lhs, rule.rhs]
    while todo:
        for box in {str(meant(l)) for l in labels(todo.pop())} - seen:
            seen.add(box)
            here, there = (os.path.realpath(p.state.where[box][0]) if box in p.defs else '' for p in (laws, proof))
            if here != there:
                return box
            if here:
                todo.append(laws.defs[box])
    return ''


def check_laws(folder: str, seal: Optional[str], shipped: set[str]) -> tuple[bool, list[str]]:
    """Whether every law holds, and the lines to print. `shipped`: the files of the library that are as byssus ships them."""
    at = {n: os.path.join(folder, n) for n in (LAWS, GIVEN, PROOF)}
    if not os.path.exists(at[LAWS]):
        raise Problem(f'{folder} has no {LAWS}')
    laws = load(at[LAWS])
    if laws.errors:                               # a program can break them too, by giving a name of theirs another meaning
        return False, [*(f'     {os.path.relpath(f, folder)}:{line}: {msg}' for f, line, msg in laws.errors), f'NOT PROVED  {LAWS} can\'t be read']
    names = [n for n in laws.state.stated if laws.state.where[n][0] == laws.path]
    if not names:
        raise Problem(f'{at[LAWS]} says no laws. Write each one as `rule NAME : ... = ...`')
    library = {os.path.realpath(f) for f in shipped}
    given = reached(at[GIVEN]) if os.path.exists(at[GIVEN]) else set()
    read = sorted({os.path.realpath(at[LAWS]), *given} - library)
    digest = hashlib.sha256()
    for f in read:
        with open(f, 'rb') as file:
            digest.update(hashlib.sha256(os.path.relpath(f, os.path.realpath(folder)).encode() + b'\0' + file.read()).digest())
    now = digest.hexdigest()[:16]

    general: list[str] = []                      # what is wrong with all of them
    wrong: dict[str, str] = {}
    if seal and seal != now:
        general.append(f'the laws are not the ones that were sealed: {now}, not {seal}')
    trust: set[str] = set()
    steps = 0
    if not os.path.exists(at[PROOF]):
        general.append(f'there is no {PROOF}')
    else:
        proof = load(at[PROOF])
        report = check_file(at[PROOF], proof)
        general += [f'{os.path.relpath(f, folder)}:{line}: {msg}' for f, line, msg in report.errors]
        general += [f'{PROOF}:{p.line}: {p.name} does not hold: {p.detail}' for p in report.proofs if not p.ok]
        steps = sum(1 for parts in ([proof.state.parts], (proof.state.steps_of(n) for n in used_rules(proof.state)[1])) for ps in parts for p in ps if isinstance(p, (RewritePart, ApplyTacticPart)))
        files = {p for p, _ in proof.state.imported}
        if os.path.realpath(at[LAWS]) in files:
            general.append(f'{PROOF} imports {LAWS}, and there the laws are rules, so they would prove themselves')
        for f in sorted({*files, *(p for p, _ in laws.state.imported)} - library):
            if f'{os.sep}{LIBRARY}{os.sep}' in f:
                general.append(f'{os.path.relpath(f, os.path.realpath(folder))} is not as byssus ships it')
        for p in (laws, proof):
            for box in p.defs:
                own, first = p.state.where[box], p.state.first.get(box, ('', 0))[0]
                if os.path.realpath(own[0]) not in library and (box in PRIMS or os.path.realpath(first) in library):
                    general.append(f'{os.path.relpath(own[0], folder)}:{own[1]}: {box} is a box of byssus, so its meaning can\'t be changed')
        st = proof.state
        for n in used_rules(st)[0] & set(st.stated):
            home = os.path.realpath(st.where[n][0])
            if by_form(st.rules[n]):
                continue                         # results can be copied and erased, and `quote.f` runs f: check_file has judged these
            trust.add(n)
            if home not in library | given:
                general.append(f'{os.path.relpath(st.where[n][0], folder)}:{st.where[n][1]}: the proofs use the rule {n}, which nobody has proved. '
                               f'Only {GIVEN} may take something on trust')
        for n in names:
            told, done = laws.state.rules[n], st.theorems.get(n) or (st.rules.get(n) if n not in st.stated else None)
            if done is None:
                wrong[n] = 'has no proof'
            elif not (find_iso(told.lhs, done.lhs) and find_iso(told.rhs, done.rhs)):
                wrong[n] = 'something else is proved under this name'
            elif box := same_meaning(laws, proof, n):
                wrong[n] = f'{box} is another box in the proof'
    lines = [f'     {g}' for g in dict.fromkeys(general)] + [f'     {n}: {why}' for n, why in wrong.items()]
    total = f'{len(names)} law{"s" * (len(names) != 1)}'
    if general or wrong:
        what = f'{len(wrong)} of {total}: {", ".join(wrong)}' if wrong and not general else 'the proof can\'t be accepted, so no law counts as proved'
        return False, [*lines, f'NOT PROVED  {what}  (seal {now})']
    return True, [*lines, f'PROVED  all {total}, in {steps:,} step{"s" * (steps != 1)}, with {len(trust)} rule{"s" * (len(trust) != 1)} taken on trust  (seal {now})']
