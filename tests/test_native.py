"""Native programs against the Python runtime, which is the reference."""
import os
import random
import re
import shutil
import subprocess

import pytest

from byssus.x86 import build
from byssus.cli import main
from byssus.loader import Translator, load
from byssus.runtime import Runtime, Stopped, _poke, deeply
from edges import FEW, HIGH, LOW

HERE = os.path.dirname(os.path.abspath(__file__))
PRELUDE = os.path.join(HERE, '..', 'byssus', 'prelude')
EXAMPLES = os.path.join(HERE, '..', 'examples', 'native')
needs_tools = pytest.mark.skipif(not (shutil.which('as') and shutil.which('ld')) or os.uname().machine != 'x86_64',
                                 reason='needs as and ld on x86-64')
EDGES = [*FEW, 10, 47, 58, 2**31, -2**31 - 1, 3037000500]          # the characters next to the digits, and a square that is too large
STACK = 1 << 20


def memory(args):
    """What Linux leaves at the stack pointer: argc, argv, and the texts."""
    mem = _poke(((STACK, 8), len(args)), 0)
    at = STACK + 8 * (len(args) + 2)
    for i, a in enumerate(args):
        mem = _poke(((STACK + 8 + 8 * i, 8), at), mem)
        for c in a.encode():
            mem, at = _poke(((at, 1), c), mem), at + 1
        at += 1
    return mem


def reference(path, *args):
    """Exit status, output and errors, by running `start` in Python."""
    prog = load(str(path))
    assert not prog.errors, prog.errors
    rt = Runtime(prog)
    status, printed = deeply(lambda: rt.call('start', [rt.quotes['main'], STACK, (memory(['p', *args]), 0)]))
    text = {1: b'', 2: b''}
    found = []
    while isinstance(printed, tuple):
        printed, entry = printed
        found.append(entry)
    for to, data in reversed(found):
        if isinstance(data, str):
            text[to] += (data.replace('_', ' ') + '\n').encode()
        while isinstance(data, tuple):
            text[to] += str(getattr(data[0], 'name', data[0])).encode() if not isinstance(data[0], int) else bytes([data[0]])
            data = data[1]
    return status, text[1], text[2]


def native(path, *args):
    folder, name = os.path.split(str(path))
    r = subprocess.run([os.path.join(folder, 'build', os.path.splitext(name)[0]), *args], capture_output=True, timeout=20)
    return r.returncode, r.stdout, r.stderr


@pytest.fixture
def folder(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    for f in os.listdir(EXAMPLES):
        if f.endswith('.chyp'):
            shutil.copy(os.path.join(EXAMPLES, f), tmp_path)
    return tmp_path


TOO_BIG = (1, b'', b'a number does not fit in 64 bits\n')
BIG_ARGUMENT = (1, b'', b'an argument does not fit in 64 bits\n')


@needs_tools
@pytest.mark.parametrize('name, runs, too_big', [
    ('power', ['5 3', '0 7', '5 -3', '62 2', '63 -2', '1 0', f'1 {HIGH}', f'1 {LOW}', '5', '', '1 2 3', 'x 1', '1 1x', '- 1'],
     ['63 2', '64 2', f'2 {HIGH}', f'1 {HIGH + 1}', f'1 {LOW - 1}', '1 99999999999999999999999']),
    ('gcd', ['1071 462', '-12 18', '12 -18', '0 0', f'{LOW} -1', f'{HIGH} {LOW}'], []),
    ('fact', ['0', '1', '20'], ['21']),
    ('fib', ['0', '1', '2', '10', '-5'], []),
    ('ackermann', ['0 0', '2 3', '3 4'], []),
    ('reverse', ['1 5', '3 2', '-2 1'], [f'{HIGH} {HIGH}']),
    ('steps', ['4 5', '0 3', '-1 2'], [f'2 {HIGH}']),
    ('collatz', ['1', '27', '837799', '0'], [str(HIGH)]),
])
def test_examples(folder, name, runs, too_big):
    path = folder / f'{name}.chyp'
    assert main(['compile', str(path)]) == 0
    for args in runs:
        assert native(path, *args.split()) == reference(path, *args.split()), args
    for args in too_big:
        fits = all(LOW <= int(a) <= HIGH for a in args.split())
        assert native(path, *args.split()) == (TOO_BIG if fits else BIG_ARGUMENT), args


def test_rules_at_the_edges_of_64_bits(folder):
    """`byssus check` tries small numbers. These are where the processor wraps."""
    prog = load(str(folder / 'lib' / 'x86/pick_checked.chyp'))
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch.setdefault('?', -1)

    def result(code, args):
        x = args[-1]
        for a in reversed(args[:-1]):
            x = (a, x)
        try:
            return rt.run_code(code, x)
        except Stopped as e:
            return 'stopped', e.args[0]
    count = 0
    for name, rule in prog.state.rules.items():
        if not name.startswith(('pick_', 'turn_')) or name.startswith('turn_copies_'):         # those are theorems about copying, from category/
            continue
        left, right = tr.translate('?', rule.lhs), tr.translate('?', rule.rhs)
        n = len(rule.lhs.inputs())
        in_memory = any(w in name for w in ('load', 'store'))
        first = [*EDGES, STACK, STACK + 8, STACK + 40] if in_memory else EDGES
        for args in ([a] for a in first) if n == 1 else ([a, b, *EDGES[3:n + 1]] for a in first for b in EDGES):
            if in_memory:
                args = [*args[:-1], memory(['p', 'some', 'text'])]
            if 'jump' in name and n > 1:
                args = [*args[:2], 1, *args[3:]][:n]
            assert result(left, args) == result(right, args), (name, args)
        count += 1
    assert count == 74


def test_arithmetic(folder):
    rt = Runtime(load(str(folder / 'lib' / 'x86/pick_checked.chyp')))

    def call(name, a, b):
        try:
            return rt.call(name, [a, b])
        except Stopped as e:
            return 'stopped', e.args[0]
    for a in EDGES:
        for b in EDGES:
            for name, v in (('add', a + b), ('sub', a - b), ('mul', a * b), ('div', a // b if b else 0), ('mod', a % b if b else 0)):
                assert call('native_' + name, a, b) == (v if LOW <= v <= HIGH else ('stopped', 3)), (name, a, b)


CONSTANTS = [0, 1, -1, 2, 3, 4, 8, 10, -3, 7, 2**31, 2**62, HIGH, LOW]
BOXES = ['NAT_add', 'NAT_sub', 'NAT_mul', 'NAT_div', 'NAT_mod', 'eq', 'lt', 'band', 'bor', 'bxor']


def random_program(rng):
    """Numbers, tests and a loop at random. Arithmetic is marked with NAT_."""
    defs, gens = [], {'n.0', 'n.1', 'n.7', 'quote.l.on', 'quote.l.end'}

    def expr(depth):
        r = rng.random()
        if depth == 0 or r < .12:
            c = rng.choice(CONSTANTS)
            label = f'n.{c}' if c >= 0 else f'n.m{-c}'
            k = rng.randrange(3)
            if k == 2:
                gens.add(label)
            return ('fst', 'snd', f'(del ; {label})')[k]
        a, b = expr(depth - 1), expr(depth - 1)
        if r < .75:
            return f'(copy ; {a} * {b} ; {rng.choice(BOXES)})'
        if r < .85:
            return f'(copy ; copy * id ; {a} * {b} * {expr(depth - 1)} ; ite)'
        k = len(defs)
        defs.extend(['', ''])
        for i in (k, k + 1):
            gens.add(f'quote.br{i}')
            defs[i] = f'def br{i} = {expr(depth - 1)}'
        return f'(copy ; ({a} * quote.br{k} * quote.br{k + 1} ; ite) * id ; run)'
    body, step = expr(rng.choice([2, 3, 4])), expr(2)
    less = f'(copy ; (fst ; id * n.1 ; NAT_sub) * {step} ; cons)'
    again = rng.choice([
        f'{less} ; l',                                                           # a loop
        f'copy ; ({less} ; l) * {step} ; {rng.choice(BOXES)}',                     # one call, and then something else
        f'copy ; ({less} ; l) * (copy ; (fst ; id * n.2 ; NAT_sub) * {step} ; cons ; l) ; {rng.choice(BOXES)}',      # two calls
        f'copy ; {less} * ({less} ; l) ; (copy ; fst * snd) * id ; id * (NAT_add) ; cons ; l',    # a call for the input of the last call
        f'copy ; ({less} ; l) * fst ; NAT_mul',
    ])
    gens.add('n.2')
    defs += ['def l.end = snd',
             f'def l.on = {again}',
             'def l = copy ; ((fst ; n.0 * id ; lt) * quote.l.on * quote.l.end ; ite) * id ; run',
             f'def f = cons ; copy ; ({body} ; id * n.7 ; NAT_mod) * snd ; cons ; l ; id * n.1 ; NAT_add',
             'def main = two.arguments ; f * id ; print']
    return '\n'.join(['import lib.run', 'import lib.process', *(f'gen {g} : 0 -> 1' for g in sorted(gens)), 'gen l : 1 -> 1', *defs, ''])


@needs_tools
@pytest.mark.parametrize('seed', range(4))
def test_random_programs(folder, seed):
    rng = random.Random(seed)
    exact, limited = folder / 'exact.chyp', folder / 'limited.chyp'
    for _ in range(12):
        text = random_program(rng)
        exact.write_text(text.replace('NAT_', ''))
        limited.write_text(text.replace('NAT_', 'native_'))
        assert main(['compile', str(exact)]) == 0
        for _ in range(6):
            args = [str(rng.choice([*EDGES, rng.randrange(LOW, HIGH)])) for _ in 'ab']
            got, want = native(exact, *args), reference(limited, *args)
            # a number that nothing uses may be too big: then the answer is the exact one
            assert got == want or want == TOO_BIG and got == reference(exact, *args), (text, args)


def random_list_program(rng, programs=False):
    """Values of any form: numbers, symbols and pairs, taken apart and compared without looking first.
    With `programs`, quoted programs are values too, and any value is run."""
    defs, gens = [], {'n.0', 'n.1', 'n.2', 'n.7', 's.nil'}
    leaves = ['id', 'fst', 'snd', '(fst ; fst)', '(snd ; fst)', '(snd ; snd)', '(del ; n.0)', '(del ; n.2)', '(del ; s.nil)', '(del ; s.tree)']
    gens.add('s.tree')
    if programs:
        leaves += [f'(del ; quote.p{i})' for i in range(4)] * 2
        gens |= {f'quote.p{i}' for i in range(4)}

    def expr(depth):
        k = rng.random()
        if depth == 0 or k < .1:
            return rng.choice(leaves)
        a, b = expr(depth - 1), expr(depth - 1)
        if programs and rng.random() < .35:
            return f'(copy ; {a} * {b} ; {rng.choice(["run", "run", "pev", "comp"])})'
        if k < .45:
            return f'(copy ; {a} * {b} ; cons)'
        if k < .6:
            return f'(copy ; {a} * {b} ; {rng.choice(["NAT_add", "NAT_sub", "eq", "eq", "lt", "bxor"])})'
        if k < .7:
            return f'({a} ; {rng.choice(["pairp", "fst", "snd"])})'
        if k < .85:
            return f'(copy ; copy * id ; ({a} ; pairp) * {b} * {expr(depth - 1)} ; ite)'
        n = len(defs)
        defs.extend(['', ''])
        for i in (n, n + 1):
            gens.add(f'quote.br{i}')
            defs[i] = f'def br{i} = {expr(depth - 1)}'
        return f'(copy ; ({a} * quote.br{n} * quote.br{n + 1} ; ite) * id ; run)'
    if programs:
        pure = ['fst', 'snd', 'pairp', 'copy ; cons', '(id * n.2 ; NAT_add)', '(copy ; (id * s.nil ; eq) * snd ; cons)', 'copy ; snd * fst ; run',
                'copy ; ((id * n.1 ; lt) * n.0 * (id * n.2 ; NAT_sub) ; ite)', 'copy ; copy * id ; (fst ; pairp) * snd * fst ; ite']
        defs += [f'def p{i} = {rng.choice(pure)} ; {rng.choice(pure)}' for i in range(4)]
    # (rounds . value): a loop, or a call that is not the last step
    loop = [f'def go.on = copy ; (fst ; id * n.1 ; NAT_sub) * {expr(3)} ; cons ; go', f'def go.end = {rng.choice(["snd", "id", expr(2)])}']
    if rng.random() < .5:
        loop[0] = f'def go.on = copy ; (copy ; (fst ; id * n.1 ; NAT_sub) * {expr(2)} ; cons ; go) * {expr(1)} ; {rng.choice(["cons", "sw ; cons", "eq", "NAT_add"])} ; {expr(1)}'
    # a walk through all pairs of a value
    walk = [f'def walk.on = copy ; (fst ; walk) * (snd ; {rng.choice(["walk", "id"])}) ; {rng.choice(["cons", "sw ; cons", "NAT_add", "eq"])}', f'def walk.end = {expr(1)}']
    gens |= {f'quote.{w}.{e}' for w in ('go', 'walk') for e in ('on', 'end')}
    defs += [*loop, 'def go = copy ; ((fst ; n.0 * id ; lt) * quote.go.on * quote.go.end ; ite) * id ; run',
             *walk, 'def walk = copy ; (pairp * quote.walk.on * quote.walk.end ; ite) * id ; run',
             f'def f = cons ; copy ; (snd ; id * n.7 ; NAT_mod) * {expr(3)} ; cons ; copy ; go * (go ; walk) ; cons',
             'def main = two.arguments ; f * id ; print.value']
    return '\n'.join(['import lib.run', 'import lib.process', *(f'gen {g} : 0 -> 1' for g in sorted(gens)),
                      'gen go : 1 -> 1', 'gen walk : 1 -> 1', *defs, ''])


@needs_tools
@pytest.mark.parametrize('seed', range(8))
def test_random_list_programs(folder, seed):
    rng = random.Random(seed)
    exact, limited = folder / 'exact.chyp', folder / 'limited.chyp'
    for _ in range(10):
        text = random_list_program(rng, programs=seed >= 4)
        exact.write_text(text.replace('NAT_', ''))
        limited.write_text(text.replace('NAT_', 'native_'))
        assert main(['compile', str(exact)]) == 0
        for _ in range(4):
            args = [str(rng.choice([*range(-9, 10), *EDGES])), str(rng.randrange(-20, 30))]
            got, want = native(exact, *args), reference(limited, *args)
            assert got == want or want == TOO_BIG and got == reference(exact, *args), (text, args)


def test_pairs_in_memory(folder):
    """heap.chyp in the Python runtime, with real addresses: what is put in a pair comes out again."""
    rt = Runtime(load(str(folder / 'lib' / 'heap.chyp')))
    free, end, start = rt.call('heap.free', []), rt.call('heap.end', []), 1 << 13
    start = end - 3 * 32
    mem, made = _poke(((free, 8), start), 0), []
    for four in ([0, 7, 2, 4096], [1, start, 0, -1], [0, LOW, 1, start + 32]):
        where, mem = rt.call('heap.pair', [*four, mem])
        made.append((where, four))
    assert [w for w, _ in made] == [start, start + 32, start + 64]
    signed = [[v - 2**64 if v > HIGH else v for v in (*rt.call('heap.first', [w, mem]), *rt.call('heap.second', [w, mem]))]
              for w, _ in made]
    assert signed == [four for _, four in made]
    with pytest.raises(Stopped) as e:
        rt.call('heap.pair', [0, 0, 0, 0, mem])
    assert e.value.args[0] == 5


def refused(folder, capsys, text):
    path = folder / 'bad.chyp'
    path.write_text('import lib.run\nimport lib.process\n' + text)
    assert main(['compile', str(path)]) == 1
    assert not (folder / 'build' / 'bad').exists()
    said = capsys.readouterr()
    return said.out + said.err


def test_refusals(folder, capsys):
    assert 'def main' in refused(folder, capsys, '')
    never = 'gen f : 1 -> 1\ndef f = id * n.1 ; add ; f ; id * n.1 ; add\ndef main = one.argument ; f * id ; print\n'
    assert 'never gives an answer' in refused(folder, capsys, never)
    world = ('gen f : 1 -> 1\ngen quote.f.on : 0 -> 1\ngen quote.f.off : 0 -> 1\ndef f.off = del ; n.0\n'
             'def f.on = snd\ndef f = copy ; (fst * quote.f.on * quote.f.off ; ite) * id ; run\n')
    assert 'the world' in refused(folder, capsys, world + 'def main = one.argument ; cons ; f ; n.0 * id ; cons\n')


def test_wrong_rules_that_stop_are_refused(folder):
    """Stopping is an outcome of its own: it equals no answer, and no other reason."""
    from byssus.check import check_file, quick
    path = folder / 'rules.chyp'
    for rule, holds in (('n.3 ; stop = n.3 ; stop', True), ('n.3 ; stop = n.4 ; stop', False), ('n.3 ; stop = n.3', False),
                        ('stop = id', False), ('add ; stop = mul ; stop', False)):
        path.write_text(f'import lib.x86.pick_checked\nrule r : {rule}\n')
        assert quick(lambda: check_file(str(path))).ok == holds, rule


@needs_tools
@pytest.mark.parametrize('new, why', [
    ('rule pick_sub : sub ; fits = sw ; x86.addq.jo\n', 'rule pick_sub is false'),
    ('rewrite pick_sub : sub ; fits\n  = sw ; x86.addq.jo by fits_def\n', 'pick_sub, which this file uses, is not proved')], ids=['a rule', 'a proof'])
def test_a_wrong_rule_for_an_instruction_is_caught(folder, capsys, new, why):
    rules = folder / 'lib' / 'x86/arithmetic/pick_checked.chyp'
    text = rules.read_text()
    wrong = re.sub(r'^rewrite pick_sub :.*\n(?:  = .*\n)+', new, text, flags=re.M)
    assert wrong != text
    rules.write_text(wrong)
    assert why in refused(folder, capsys, 'def main = two.arguments ; sub * id ; print\n')


DIVMOD = """import lib.run
import lib.process
gen dm : 2 -> 1
gen quote.dm.less : 0 -> 1
gen quote.dm.more : 0 -> 1
def dm.less = fst ; n.0 * id ; cons
def dm.more = copy ; (copy ; fst * snd ; sub) * snd ; dm ; copy ; (fst ; id * n.1 ; add) * snd ; cons
def dm = copy * copy ; id * sw * id ; lt * cons ; (id * quote.dm.less * quote.dm.more ; ite) * id ; run
def main = two.arguments ; dm * id ; (copy ; (fst ; id * n.10 ; mul) * snd ; add) * id ; print
"""
MUTUAL = """import lib.run
import lib.process
gen f : 1 -> 1
gen m : 1 -> 1
gen quote.f.on : 0 -> 1
gen quote.f.off : 0 -> 1
gen quote.m.on : 0 -> 1
gen quote.m.off : 0 -> 1
def f.off = del ; n.1
def m.off = del ; n.0
def f.on = copy ; id * (id * n.1 ; sub ; f ; m) ; sub
def m.on = copy ; id * (id * n.1 ; sub ; m ; f) ; sub
def f = copy ; (id * quote.f.on * quote.f.off ; ite) * id ; run
def m = copy ; (id * quote.m.on * quote.m.off ; ite) * id ; run
def main = one.argument ; (copy ; (f ; id * n.8 ; mul) * m ; add) * id ; print
"""
KNOWN_TEST = """import lib.run
import lib.process
gen n.m3 : 0 -> 1
gen f : 1 -> 1
gen quote.f.on : 0 -> 1
def f.on = copy ; (id * n.1 ; sub ; f) * (del ; n.m3 * n.m3 ; lt) ; add
gen quote.f.off : 0 -> 1
def f.off = id
def f = copy ; ((id * n.1 ; lt) * quote.f.off * quote.f.on ; ite) * id ; run
def main = one.argument ; f * id ; print
"""
WALK = """import lib.run
import lib.process
gen walk : 1 -> 1
gen quote.walk.on : 0 -> 1
gen quote.walk.end : 0 -> 1
def walk.on = copy ; (fst ; walk) * snd ; add
def walk.end = n.2 * id ; cons
def walk = copy ; (pairp * quote.walk.on * quote.walk.end ; ite) * id ; run
def main = two.arguments ; (copy * id ; id * cons ; walk * walk ; cons) * id ; print.value
"""      # 0 + walk is not walk where that is a pair, so this must not become a loop
PAIRS = """import lib.run
import lib.process
gen n.7 : 0 -> 1
gen pairs : 1 -> 1
gen quote.pairs.on : 0 -> 1
def pairs.on = unpair ; (id * n.1 ; sub) * (n.7 * id ; cons) ; cons ; pairs
gen quote.pairs.off : 0 -> 1
def pairs.off = snd
def pairs = copy ; ((fst ; n.0 * id ; lt) * quote.pairs.on * quote.pairs.off ; ite) * id ; run
def main = one.argument ; (id * n.0 ; cons ; pairs ; pairp) * id ; print
"""

THEN = """import lib.run
import lib.process
gen sum : 1 -> 1
gen quote.sum.on : 0 -> 1
gen quote.sum.off : 0 -> 1
gen quote.then : 0 -> 1
gen quote.same : 0 -> 1
def then = copy ; (fst ; snd) * (copy ; (fst ; fst) * snd ; add) ; run
def sum.off = snd * n.0 ; run
def sum.on = copy ; (fst ; id * n.1 ; sub) * (quote.then * id ; pev) ; cons ; sum
def sum = copy ; ((fst ; n.0 * id ; lt) * quote.sum.on * quote.sum.off ; ite) * id ; run
def main = one.argument ; (id * quote.same ; cons ; sum) * id ; print
"""      # what is still to be done is a program, handed on
BY_HAND = """import lib.run
import lib.process
gen f : 1 -> 1
gen quote.f.on : 0 -> 1
gen quote.f.off : 0 -> 1
gen s.op : 0 -> 1
gen s.add : 0 -> 1
gen s.id : 0 -> 1
def f.on = (id * n.1 ; sub ; f) * n.0 ; cons
def f.off = (id * n.0 ; eq) * (s.id * n.0 ; cons) * (s.op * s.add ; cons) ; ite
def f = copy ; ((n.0 * id ; lt) * quote.f.on * quote.f.off ; ite) * id ; run
def main = one.argument ; (copy ; f * (copy ; cons) ; run) * id ; print.value
"""


@needs_tools
def test_programs_from_memory(folder):
    path = folder / 'p.chyp'
    path.write_text(THEN)
    assert main(['compile', str(path)]) == 0
    for n in ('0', '1', '30'):
        assert native(path, n) == reference(path, n)
    assert native(path, '3000000') == (0, b'4500001500000\n', b'')          # none of it on the stack
    path.write_text(BY_HAND)
    assert main(['compile', str(path)]) == 0
    assert native(path, '0') == reference(path, '0') == (0, b'(0)\n', b'')
    assert native(path, '2') == reference(path, '2') == (0, b'0\n', b'')
    assert native(path, '-1') == reference(path, '-1') == (0, b'-2\n', b'')
    path.write_text(BY_HAND.replace('s.add', 's.shl'))
    assert main(['compile', str(path)]) == 0
    assert native(path, '-1') == reference(path, '-1') and native(path, '-1')[0] == 0
    path.write_text(BY_HAND.replace('s.add', 's.peek'))
    assert main(['compile', str(path)]) == 0
    assert native(path, '-1') == (1, b'', b'a program from memory uses an operation that is not supported yet\n')


@needs_tools
def test_no_memory_left(folder):
    path = folder / 'pairs.chyp'
    path.write_text(PAIRS)
    assert main(['compile', str(path)]) == 0
    assert native(path, '5') == reference(path, '5') == (0, b'1\n', b'')
    assert native(path, str(2**25)) == (0, b'1\n', b'')
    assert native(path, str(2**25 + 1)) == (1, b'', b'there is no memory left for more pairs\n')


@needs_tools
@pytest.mark.parametrize('text, runs', [(WALK, ['1 5', '0 0']), (KNOWN_TEST, ['0', '7']), (DIVMOD, ['47 9', '5 9', '90 9']), (MUTUAL, ['0', '1', '5', '20'])])
def test_recursion_with_pairs_and_in_turns(folder, text, runs):
    path = folder / 'p.chyp'
    path.write_text(text)
    assert main(['compile', str(path)]) == 0
    for args in runs:
        assert native(path, *args.split()) == reference(path, *args.split())


@needs_tools
def test_too_deep(folder):
    path = folder / 'fib.chyp'
    assert main(['compile', str(path)]) == 0
    assert native(path, '100000000') == (1, b'', b'the recursion is too deep\n')


@needs_tools
def test_a_program_that_makes_programs(folder, monkeypatch):
    """The supercompiler as native code. The kernel's check of all its pieces takes minutes, so it is left out here."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    path = folder / 'special.chyp'
    assert main(['compile', str(path)]) == 0
    for args in ('0 5', '5 3', '13 -2', '62 2'):
        assert native(path, *args.split()) == reference(path, *args.split())
    assert native(path, '5', '3')[1].endswith(b' . 243)\n')
    assert native(path, '64', '2') == TOO_BIG


# (n . x), (list . x) and (n . x): numbers going down, a walk through all pairs, and a test on what is not known
RECURSIVE = """
def r0.end = snd
def r0.pair = copy ; fst * (copy ; (fst ; id * n.1 ; sub) * snd ; cons ; r0) ; cons
def r0.other = copy ; (fst ; id * n.1 ; sub) * (copy ; snd * fst ; cons ; f0) ; cons ; r0
def r0.more = copy ; ((fst ; id * n.3 ; mod ; id * n.1 ; eq) * quote.r0.pair * quote.r0.other ; ite) * id ; run
def r0 = copy ; ((fst ; id * n.1 ; lt) * quote.r0.end * quote.r0.more ; ite) * id ; run
def r1.leaf = copy ; snd * fst ; cons ; f1
def r1.pair = copy ; (copy ; (fst ; fst) * snd ; cons ; r1) * (copy ; (fst ; snd) * snd ; cons ; r1) ; cons
def r1 = copy ; ((fst ; pairp) * quote.r1.pair * quote.r1.leaf ; ite) * id ; run
def r2.end = snd
def r2.up = copy ; (fst ; id * n.1 ; sub) * (copy ; snd * fst ; add) ; cons ; r2
def r2.down = copy ; (fst ; id * n.2 ; sub) * (snd ; id * n.1 ; sub) ; cons ; r2 ; id * n.1 ; add
def r2.more = copy ; ((snd ; id * n.5 ; lt) * quote.r2.up * quote.r2.down ; ite) * id ; run
def r2 = copy ; ((fst ; id * n.1 ; lt) * quote.r2.end * quote.r2.more ; ite) * id ; run
"""
MADE_MAIN = """
# n -> one of a few forms of values
def value.number = id * n.3 ; div
def value.pair = copy ; value.number * (n.0 * id ; cons) ; cons
def value.list = value.number ; id * (n.1 * n.2 ; cons ; id * n.0 ; cons) ; cons
def value.other = copy ; ((id * n.3 ; mod ; id * n.1 ; eq) * quote.value.pair * quote.value.list ; ite) * id ; run
def value = copy ; ((id * n.3 ; mod) * quote.value.other * quote.value.number ; ite) * id ; run
# (p . (known . x)) -> the special program, what it gives, what p gives, and what the body of p gives
def test.made = copy ; (copy ; fst * (snd ; fst) ; smix.plain) * id ; cons ; copy ; fst * (copy ; fst * (snd ; snd ; snd) ; run) ; cons
def test = copy ; test.made * (copy ; (copy ; fst * snd ; run) * (copy ; (fst ; snd ; body) * snd ; run) ; cons) ; cons
def main = two.arguments ; ((copy ; (id * n.11 ; mod ; pick) * (id * n.11 ; div ; value)) * value ; id * cons ; cons ; test) * id ; print.value
"""


def random_definitions(rng, count):
    """Definitions f0, f1, ... of one input, which is taken apart as if it were a pair."""
    defs = []

    def expr(depth, before):
        k = rng.random()
        if depth == 0 or k < .1:
            return rng.choice(['id', 'fst', 'snd', '(fst ; snd)', '(snd ; fst)', '(snd ; snd)', '(del ; n.0)', '(del ; n.2)', '(del ; s.nil)'])
        a, b = expr(depth - 1, before), expr(depth - 1, before)
        if k < .3:
            return f'(copy ; {a} * {b} ; cons)'
        if k < .5:
            return f'(copy ; {a} * {b} ; {rng.choice(["add", "sub", "mul", "div", "mod", "eq", "eq", "lt", "bxor"])})'
        if k < .6:
            return f'({a} ; {rng.choice(["pairp", "fst", "snd"])})'
        if k < .7 and before:
            return f'({a} ; f{rng.randrange(before)})'
        if k < .8:
            return f'(copy ; copy * id ; ({a} ; pairp) * {b} * {expr(depth - 1, before)} ; ite)'
        n = len(defs)
        defs.extend(['', ''])
        for i in (n, n + 1):
            defs[i] = f'def br{i} = {expr(depth - 1, before)}'
        return f'(copy ; ({a} * quote.br{n} * quote.br{n + 1} ; ite) * id ; run)'
    for i in range(count):
        defs.append(f'def f{i} = {expr(rng.randrange(2, 5), i)}')
    return defs


@needs_tools
@pytest.mark.parametrize('seed', range(2))
def test_random_programs_made_while_running(folder, monkeypatch, seed):
    """Random definitions, specialized by the native program to part of their input, and run on the rest.
    The programs are also run as they are, and from their `body`."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    rng = random.Random(seed)
    programs = [*(f'f{i}' for i in range(8)), 'r0', 'r1', 'r2']
    pick = ['def pick11 = del ; n.0']
    for i, name in reversed(list(enumerate(programs))):
        pick += [f'def pick{i} = copy ; ((id * n.{i} ; eq) * quote.found{i} * quote.pick{i + 1} ; ite) * id ; run', f'def found{i} = del ; quote.{name}']
    text = '\n'.join([*random_definitions(rng, 8), RECURSIVE, *pick, 'def pick = pick0', MADE_MAIN])
    gens = [f'gen {w} : 0 -> 1' for w in sorted(set(re.findall(r'(?:quote|n|s)\.\w[\w.]*', text)))]
    path = folder / 'made.chyp'
    path.write_text('\n'.join(['import lib.run', 'import lib.process', 'import lib.mix', *gens,
                               *(f'gen r{i} : 1 -> 1' for i in range(3)), text]))
    assert main(['compile', str(path)]) == 0
    rt = Runtime(load(str(path)))
    for k in range(11 * 12):
        args = str(k), str(rng.randrange(-12, 20))
        given = rt.call('pick', [k % 11]), (rt.call('value', [k // 11]), rt.call('value', [int(args[1])]))
        (_, special), (plain, body) = rt.call('test', [given])
        assert special == plain == body, args    # native and Python have the same supercompiler, which may be wrong
        got, want = native(path, *args), reference(path, *args)
        assert got == want or got == TOO_BIG and any(abs(int(n)) > HIGH for n in re.findall(rb'\d+', want[1])), args


def test_interpreter_in_python(folder):
    """heap.run gives what `run` gives in the Python runtime, for programs of all kinds."""
    shutil.copy(PRELUDE + '/interpreter.chyp', folder / 'i.chyp')
    rt = Runtime(load(str(folder / 'i.chyp')))
    rng = random.Random(1)
    quoted = rt.quotes['heap.assoc']
    ops = ['fst', 'snd', 'pairp', 'eq', 'lt', 'add', 'sub', 'mul', 'div', 'mod', 'ite', 'run', 'assoc', 'dyn', 'pev', 'comp', 'band', 'bor', 'bxor', 'shl', 'shr', 'wrap', 'body', 'zork']

    def value(depth):
        if depth and rng.random() < .7:
            return value(depth - 1), value(depth - 1)
        return rng.choice([0, 1, 2, -3, 'red', 'id', quoted, quoted[1]])

    def program(depth):
        kind = rng.choice(['seq', 'fork', 'if', 'op', 'op', 'const', 'id', 'call'] if depth else ['op', 'op', 'const', 'id'])
        a, b, c = [program(depth - 1) if depth else 0 for _ in 'abc']
        return {'seq': ('seq', (a, b)), 'fork': ('fork', (a, b)), 'if': ('if', (a, (b, c))), 'op': ('op', rng.choice(ops)),
                'const': ('const', value(2)), 'id': ('id', 0), 'call': quoted}[kind]
    seen = set()
    for _ in range(4000):
        p, x = program(4) if rng.random() < .9 else value(4), value(3)
        want = rt.run_code(p, x)
        assert rt.call('heap.run', [p, x]) == want, (p, x)
        seen.add(want)
    assert len(seen) > 300


def test_every_operation_of_the_interpreter(folder):
    shutil.copy(PRELUDE + '/interpreter.chyp', folder / 'i.chyp')
    rt = Runtime(load(str(folder / 'i.chyp')))
    add, step = ('op', 'add'), rt.quotes['heap.run.nothing']
    two = [(a, b) for a in (0, 1, 7, -7, 12, 'red') for b in (0, 1, 3, -5, 12, 'red', 'blue', (1, 2))]
    lists = [(k, ((1, 'one'), ((2, 'two'), ((1, 'again'), rest)))) for k in (1, 2, 3, 'x') for rest in (0, 7, (3, ((3, 'three'), 0)))]
    inputs = {'ite': [(c, x) for c in (0, 1, (0, 0)) for x in (5, (5, 6))], 'run': [(add, (2, 3)), (step, 4), (5, 6)], 'pev': [(add, 2), (add, (1, 2))],
              'comp': [(add, ('op', 'pairp')), (step, add)], 'body': [step[1], step, 'red'], 'assoc': lists}
    for name in ['fst', 'snd', 'pairp', 'eq', 'lt', 'add', 'sub', 'mul', 'div', 'mod', 'ite', 'run', 'assoc', 'dyn', 'pev', 'comp', 'band', 'bor', 'bxor', 'shl', 'shr', 'wrap', 'body', 'zork', 5]:
        for x in [*inputs.get(name, []), *two, 0, 9]:
            assert rt.call('heap.run', [('op', name), x]) == rt.run_code(('op', name), x), (name, x)
    for name, reason in [('stop', 9), *((n, 6) for n in ('peek', 'poke', 'checked'))]:
        with pytest.raises(Stopped) as e:
            rt.call('heap.run', [('op', name), 9])
        assert e.value.args[0] == reason, name


RANGE = """
gen range : 2 -> 1
gen quote.range.end : 0 -> 1
gen quote.range.more : 0 -> 1
def range.end = del ; n.0
def range.more = copy ; fst * (copy ; (fst ; id * n.1 ; add) * snd ; range) ; cons
def range = cons ; copy ; ((copy ; snd * fst ; lt) * quote.range.end * quote.range.more ; ite) * id ; run
"""


def test_running_what_the_supercompiler_made(folder):
    from byssus.specialize import specialize, with_supercompiler
    path = folder / 'special.chyp'
    path.write_text(path.read_text() + RANGE)
    rt = with_supercompiler(load(str(path)))

    def compare():
        for name, known, xs in [('power', range(12), (0, 1, 3, -2)), ('range', (5,), range(9))]:
            for k in known:
                p = specialize(rt, name, [k])
                assert p[0] == 'rec'
                for x in xs:
                    assert rt.call('heap.run', [p, x]) == rt.run_code(p, x) == rt.call(name, [k, x])
    deeply(compare)


LOOP_WITH_BITS = """import lib.run
import lib.process
gen n.4 : 0 -> 1
gen f : 1 -> 1
gen quote.f.on : 0 -> 1
gen quote.f.off : 0 -> 1
def f.on = copy ; (id * n.4 ; bor) * (id * n.1 ; sub ; f) ; mul
def f.off = del ; n.1
def f = copy ; ((n.0 * id ; lt) * quote.f.on * quote.f.off ; ite) * id ; run
"""
CALLS_ANOTHER = """gen g : 1 -> 1
gen quote.g.on : 0 -> 1
gen quote.g.off : 0 -> 1
def g.on = copy ; f * (id * n.1 ; sub ; g) ; add
def g.off = del ; n.0
def g = copy ; ((n.0 * id ; lt) * quote.g.on * quote.g.off ; ite) * id ; run
"""


@needs_tools
def test_loops_with_bits_and_with_another_recursion(folder, capsys):
    path = folder / 'bits.chyp'
    path.write_text(LOOP_WITH_BITS + 'def main = one.argument ; f * id ; print\n')
    assert main(['compile', str(path)]) == 0
    assert 'f is not finished when it calls itself, so it was made a loop' in capsys.readouterr().out
    assert native(path, '5') == reference(path, '5') == (0, b'4200\n', b'')      # 5 * 4 * 7 * 6 * 5
    path.write_text(LOOP_WITH_BITS + CALLS_ANOTHER + 'def main = one.argument ; g * id ; print\n')
    assert main(['compile', str(path)]) == 0      # whether or not g can be a loop, it compiles and is right
    assert native(path, '5') == reference(path, '5')


SEVERAL_INPUTS = """import lib.process
gen quote.bits.more : 0 -> 1
gen quote.bits.end : 0 -> 1
gen bits : 3 -> 1
def bits.end = del * n.0 * del * del
def bits.more = copy * id * id ; id * id * n.1 * id * id ; id * sub * id * id ; id * bits ; bor
def bits = copy * cons ; id * cons ; (id * quote.bits.more * quote.bits.end ; ite) * id ; run
def main = one.argument ; id * n.5 * n.3 * id ; bits * id ; print
"""


@needs_tools
def test_a_recursion_whose_programs_take_several_inputs(folder, capsys):
    """It cannot be made a loop. Before, looking for one stopped the compiler with "the diagram has a cycle"."""
    path = folder / 'bits.chyp'
    path.write_text(SEVERAL_INPUTS)
    assert main(['compile', str(path)]) == 0
    assert 'bits is not finished when it calls itself and cannot be made a loop' in capsys.readouterr().out
    assert native(path, '6') == reference(path, '6') == (0, b'7\n', b'')


STOPS = """import lib.process
gen n.3 : 0 -> 1
gen quote.halt : 0 -> 1
gen quote.halt.no.number : 0 -> 1
gen quote.fine : 0 -> 1
gen quote.inside : 0 -> 1
# what stops the program comes from a list, so it is only known when it runs
def value = id * ((n.1 * n.10 ; cons) * ((n.2 * (n.8 * n.8 ; cons) ; cons) * n.0 ; cons) ; cons) ; assoc
def halt = unpair ; (value ; stop) * id ; cons
def halt.no.number = unpair ; (value ; fst ; stop) * id ; cons
def fine = unpair ; copy * id ; cons * id ; cons
def inside = copy ; ((fst ; copy ; (id * n.1 ; eq) * quote.halt * (id * n.2 ; eq ; id * quote.halt.no.number * quote.fine ; ite) ; ite) * id) ; run
def main = one.argument ; quote.inside * id * id ; checked ; unpair ; id * snd ; print
"""


@needs_tools
def test_what_stops_a_program_is_a_number_from_memory(folder):
    """Before, the program went on as if nothing had stopped it."""
    path = folder / 'stops.chyp'
    path.write_text(STOPS)
    assert main(['compile', str(path)]) == 0
    for n, trouble in ((1, 10), (2, 8), (3, 0)):
        assert native(path, str(n)) == reference(path, str(n)) == (0, f'{trouble}\n'.encode(), b'')


# the interpreter with a table of its own: b3 is (x < 33) + x, and main runs a program with the box `run` that calls it
OWN_TABLE = """
import lib.process
import lib.interpreter
import lib.list
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen n.33 : 0 -> 1
gen quote.mycall : 0 -> 1
gen quote.myop : 0 -> 1
gen quote.heap.run.do : 0 -> 1
gen s.b3 : 0 -> 1
gen s.id : 0 -> 1
gen s.op : 0 -> 1
gen s.fork : 0 -> 1
gen s.seq : 0 -> 1
gen s.add : 0 -> 1
gen s.lt : 0 -> 1
gen s.run : 0 -> 1
gen s.const : 0 -> 1
gen s.mcall : 0 -> 1
let c = cons
def mycall = copy ; fst * (copy ; (copy ; (snd ; fst) * (fst ; snd ; snd) ; heap.assoc) * (snd ; snd)) ; heap.run.with
gen quote.first : 0 -> 1
gen s.fst : 0 -> 1
gen s.snd : 0 -> 1
gen quote.second : 0 -> 1
def first = snd ; snd ; fst
def second = snd ; snd ; snd
def kinds = (s.fst * quote.first ; c) * ((s.snd * quote.second ; c) * n.0 ; c) ; c
def myop = copy ; (snd ; fst ; id * kinds ; assoc ; copy ; id * id * quote.heap.run.do ; ite) * id ; run
def p.lt = s.seq * ((s.fork * ((s.id * n.0 ; c) * (s.const * n.33 ; c) ; c) ; c) * (s.op * s.lt ; c) ; c) ; c
def p.b3 = s.seq * ((s.fork * (p.lt * (s.id * n.0 ; c) ; c) ; c) * (s.op * s.add ; c) ; c) ; c
def p.run = s.op * s.run ; c
def table = (s.b3 * p.b3 ; c) * n.0 ; c
def call = s.mcall * s.b3 ; c
def main = one.argument ; ((quote.mycall * (quote.myop * table ; c) ; c) * p.run * (call * id ; c) ; heap.run.with) * id ; print
"""


@needs_tools
def test_the_interpreter_with_a_table_of_its_own(folder):
    """Its operations are only known while running. Before, a `run` in such a program went on for ever, and filled the memory."""
    path = folder / 'table.chyp'
    path.write_text(OWN_TABLE)
    assert main(['compile', str(path)]) == 0
    for n in (5, 65):
        assert native(path, str(n)) == (0, f'{n + (n < 33)}\n'.encode(), b'')


def field(i, n):
    """Field i of (a0 . (a1 . ... an-1))."""
    return ' ; '.join(['snd'] * i + ['fst'] * (i < n - 1)) or 'id'


def state(terms):
    """x -> (t0 of x . (t1 of x . ...))"""
    return terms[0] if len(terms) == 1 else f'(copy ; ({terms[0]}) * ({state(terms[1:])}) ; cons)'


LOOP = """
import lib.run
import lib.process
gen quote.round : 0 -> 1
gen quote.done : 0 -> 1
gen quote.pair : 0 -> 1
gen quote.other : 0 -> 1
gen loop : 1 -> 1
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
"""


@needs_tools
@pytest.mark.parametrize('fields', [6, 7, 8])
def test_what_a_test_tells_is_not_used_before_the_jump(folder, fields):
    """These loops hand on more than there are registers for, so what is read goes into a new pair before the jump. That was
    done as if it were a pair, also when it is the number at the end of the list: a crash, or a wrong number elsewhere if
    there is something at that address."""
    n = fields + 1
    front = state([field(fields, n), *(field(i, n) for i in range(fields))])             # the list comes first
    back = state([field(i, n) for i in [*range(1, n), 0]])
    turn = state([f'copy ; ({field(fields, n)} ; fst) * ({field(fields - 1, n)}) ; cons', *(field(i, n) for i in range(fields - 1)), f'{field(fields, n)} ; snd'])
    path = folder / 'turns.chyp'
    path.write_text(LOOP + f"""
gen range : 1 -> 1
gen quote.range.more : 0 -> 1
gen quote.range.end : 0 -> 1
# (n . list) -> (-1 . (-2 . ... (-n . list)))
def range.end = snd
def range.more = copy ; (fst ; id * n.1 ; sub) * (copy ; (n.0 * fst ; sub) * snd ; cons) ; cons ; range
def range = copy ; ((fst ; n.0 * id ; lt) * quote.range.more * quote.range.end ; ite) * id ; run
# {fields} lists that take turns to get the next number of the last one
def other = id
def pair = {turn} ; {front} ; loop
def loop = copy ; ((fst ; pairp) * quote.pair * quote.other ; ite) * {back} ; run
def main = two.arguments ; (cons ; range ; {state(['id'] + ['del ; n.0'] * fields)} ; loop) * id ; print.value
""")
    assert main(['compile', str(path)]) == 0
    labels = subprocess.run(['nm', str(folder / 'build' / 'turns')], capture_output=True, text=True, check=True).stdout.split()
    heap = int(labels[labels.index('heap') - 2], 16)
    want = reference(path, '8', '5')[1]
    assert want.endswith(b' 5)\n')
    for end in (5, 100, 1, -7, *range(heap, heap + 32 * 12, 4)):
        assert native(path, '8', str(end)) == (0, want.replace(b' 5)', b' %d)' % end), b''), end


@needs_tools
def test_one_more_than_a_number_from_memory(folder):
    """Before the last step a pair is dropped, so there is a piece on the way. That made the compiler believe that the number is
    less than another one, and it left out the overflow check: the answer was the least number."""
    path = folder / 'last.chyp'
    path.write_text("""
import lib.process
import lib.list
gen n.5 : 0 -> 1
gen range : 1 -> 1
gen quote.range.done : 0 -> 1
gen quote.range.more : 0 -> 1
gen quote.go.more : 0 -> 1
gen quote.go.last : 0 -> 1
# (first . how many) -> a list
def range.done = del ; n.0
def range.more = unpair ; copy * (id * n.1 ; sub) ; id * (cons ; range) ; cons
def range = copy ; ((snd ; n.0 * id ; lt) * quote.range.more * quote.range.done ; ite) * id ; run
def go.more = unpair ; (id * n.1 ; add) * fst ; add
def go.last = fst ; id * n.1 ; add
def go = unpair ; (id * n.5 ; add) * copy ; id * pairp * id ; sw * id ; (id * quote.go.more * quote.go.last ; ite) * id * id ; id * cons ; run
def main = two.arguments ; (cons ; range ; go) * id ; print
""")
    assert main(['compile', str(path)]) == 0
    assert native(path, '7', '1')[1] == b'13\n'
    assert native(path, str(2**63 - 7), '1')[1] == b'%d\n' % (2**63 - 1)
    for many in '1', '2':
        code, _, why = native(path, str(2**63 - 6), many)
        assert code and b'does not fit' in why


@needs_tools
def test_a_specialized_program_with_many_inputs(folder):
    """Made by `byssus specialize`: 3 is added to each letter. It stopped with a crash for 5 letters or more."""
    path = folder / 'ups.chyp'
    shutil.copy(os.path.join(os.path.dirname(__file__), 'compiled', 'ups.chyp'), path)
    assert main(['compile', str(path)]) == 0
    for text in ('', 'a', 'abcd', 'abcde', 'abcdefghijklmnop'):
        assert native(path, text)[1].rstrip(b'\n') == bytes(ord(c) + 3 for c in text)


@needs_tools
@pytest.mark.parametrize('seed', range(4))
def test_random_loops_with_many_values(folder, monkeypatch, seed):
    """Each round moves the values around, and asks one of them whether it is a pair."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    rng = random.Random(seed)
    path = folder / 'many.chyp'
    for _ in range(5):
        n = rng.randrange(5, 10)                 # the first one says how many rounds there are left

        def term(rng=rng, n=n):
            a, b = (field(rng.randrange(1, n), n) for _ in range(2))
            return rng.choice([a, a, a, f'{a} ; fst', f'{a} ; snd', f'copy ; ({a}) * ({b}) ; cons', f'copy ; ({a}) * ({b} ; snd) ; cons'])

        def moved(first, n=n, rng=rng):
            order = rng.sample(range(1, n), n - 1)
            return state([first, *(field(i, n) if rng.random() < 0.6 else term() for i in order)])
        start = [f'n.{rng.randrange(3, 12)}', *(rng.choice(['fst', 'snd', 'id', 's.red', 'quote.done', 'n.1', 'snd ; copy ; cons']) for _ in range(n - 1))]
        path.write_text(LOOP + ''.join(f'gen {x} : 0 -> 1\n' for x in {start[0], 's.red'} - {'n.1'}) + f"""
def done = snd
def pair = {moved('fst')} ; loop
def other = {moved('fst')} ; loop
def round = copy ; (({field(rng.randrange(1, n), n)} ; pairp) * quote.pair * quote.other ; ite) * {moved('fst ; id * n.1 ; sub')} ; run
def loop = copy ; (fst * quote.round * quote.done ; ite) * id ; run
def main = two.arguments ; (cons ; {state([t if t in ('fst', 'snd', 'id') or ' ' in t else 'del ; ' + t for t in start])} ; loop) * id ; print.value
""")
        assert main(['compile', str(path)]) == 0
        for args in (('5', '100'), ('-3', '4210972'), ('0', '1')):
            assert native(path, *args) == reference(path, *args), path.read_text()


@needs_tools
def test_a_large_number_in_a_test_that_chooses(folder, monkeypatch):
    """The number to compare with, the constant that is chosen, and the copy of what is still needed: each one needs a register of its own."""
    def n(k):
        return f'n.m{-k}' if k < 0 else f'n.{k}'
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    big = [2**62, -2**31 - 1, 2**31 - 1]
    ways = [('del ; n.1', 'id'), ('id', 'del ; n.7'), ('del ; n.1', 'del ; n.1099511627776'), ('del ; n.1099511627776', 'id')]
    cases = [f'({test}) * ({yes}) * ({no})' for k in big for test in (f'id * {n(k)} ; lt', f'id * {n(k)} ; eq') for yes, no in ways]
    text = ['import lib.run', 'import lib.process', *(f'gen {n(k)} : 0 -> 1' for k in (0, 1, 7, 2**40, *big)), f'def all{len(cases)} = del ; n.0']
    text += [f'def all{i} = copy ; (copy ; copy * id ; {case} ; ite) * all{i + 1} ; cons' for i, case in reversed(list(enumerate(cases)))]
    path = folder / 'chosen.chyp'
    path.write_text('\n'.join([*text, 'def main = one.argument ; all0 * id ; print.value', '']))
    assert main(['compile', str(path)]) == 0
    for x in EDGES:
        assert native(path, str(x)) == reference(path, str(x)), x
