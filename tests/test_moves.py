"""prelude/compiler/moves.chyp: setting several registers at once, by running what comes out."""
import re
from itertools import permutations, product
from pathlib import Path
from random import Random

import byssus
from byssus.x86.lines import REGISTER, REGISTERS as NAMES, moved


def after(lines, names):
    """What is in each register, for the four instructions that are used."""
    has = {r: r for r in names}
    for line in lines:
        op, args = line.split(' ', 1)
        a, b = args.split(', ')
        b = b[1:]
        if op == 'xchgq':
            has[a[1:]], has[b] = has[b], has[a[1:]]
        else:
            assert op == ('movabsq' if a[0] == '$' and not -2**31 <= int(a[1:]) < 2**31 else 'movq')
            has[b] = int(a[1:]) if a[0] == '$' else has[a[1:]]
    return has


def right(moves, names):
    lines = moved((REGISTER[to], ('n', x) if isinstance(x, int) else ('r', REGISTER[x])) for to, x in moves)
    assert after(lines, names) == {**{r: r for r in names}, **dict(moves)}, (moves, lines)
    assert len(lines) <= sum(to != given for to, given in moves)
    return lines


def test_every_way_to_set_up_to_three_of_four_registers():
    names = NAMES[:4]
    for k in range(4):
        for to in permutations(names, k):
            for given in product([*names, 7], repeat=k):
                right(list(zip(to, given)), names)


def test_many_registers():
    random = Random(0)
    for _ in range(3000):
        to = random.sample(NAMES, random.randint(4, 12))
        right(list(zip(to, random.sample(to, len(to)))), NAMES)                     # they go round
        right(list(zip(to, random.choices([*NAMES, -1, 2**40], k=len(to)))), NAMES)


def test_a_swap_and_what_needs_nothing():
    assert right([('rax', 'rcx'), ('rcx', 'rax')], NAMES) == ['xchgq %rax, %rcx']
    assert right([('rax', 'rax')], NAMES) == [] == right([], NAMES)


def test_no_compiler_file_meets_a_definition_twice():
    """Chyp reads a file again for every import, and refuses a second definition of the same name. Only files of boxes may come twice."""
    prelude = Path(byssus.__file__).parent / 'prelude'

    def brought(path):
        text = path.read_text()
        for name in re.findall(r'^import lib\.(\S+)', text, re.M):
            file = prelude / (name.replace('.', '/') + '.chyp')
            yield from brought(file)
            yield file
    for path in sorted((prelude / 'compiler').glob('*.chyp')):
        files = [f for f in brought(path) if re.search(r'^(def|let) ', f.read_text(), re.M)]
        assert len(files) == len(set(files)), path.name
