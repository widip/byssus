import gc
import glob
import os
import random
import re
import shutil
import sys

import pytest

from byssus import loader
from byssus.check import check_file, quick, samples
from byssus.cli import main
from byssus.files import Problem, add_prelude
from byssus.inputs import InputError, read_all, read_inputs
from byssus.loader import PRIMS, home, load, parse_file
from byssus.runtime import Runtime, Stopped, deeply
from byssus.specialize import PRELUDE, specialize, with_supercompiler
from byssus.values import show_inputs, show_value

EXAMPLES = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples')
FACT = ('if', (('arg', 0), (('mul', (('arg', 0), ('self', ('sub', (('arg', 0), ('lit', 1)))))), ('lit', 1))))


def run(rt, name, *args):
    return deeply(lambda: rt.call(name, list(args)))


@pytest.fixture(scope='module')
def lists():
    return with_supercompiler(load(f'{EXAMPLES}/basics/lists.chyp'))


@pytest.fixture(scope='module')
def futamura(tmp_path_factory):
    folder = tmp_path_factory.mktemp('futamura') / 'p'
    shutil.copytree(f'{EXAMPLES}/interpreter', folder, ignore=shutil.ignore_patterns('lib'))
    shutil.copytree(PRELUDE, folder / 'lib')
    prog = load(f'{folder}/futamura.chyp')
    assert prog.errors == []
    return Runtime(prog)


@pytest.fixture
def work(tmp_path):
    """A program directory with the prelude and the basic examples."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    for f in os.listdir(f'{EXAMPLES}/basics'):
        if f.endswith('.chyp'):
            shutil.copy(f'{EXAMPLES}/basics/{f}', tmp_path)
    return tmp_path


def write(folder, name, text):
    path = folder / name
    path.write_text(text)
    return str(path)


def check(path):
    return quick(lambda: check_file(str(path)))


# --- running

def test_values_round_trip(lists):
    for text in ('n.5', 'n.m3', 'n.0', 's.foo', 's.n.5', 'quote.step', 'n.1 * n.2 ; cons', 'n.1 * (n.2 * n.0 ; cons) ; cons',
                 '(n.1 * s.x ; cons) * (quote.map * s.y ; cons) ; cons', 'quote.step ; snd', '(quote.step ; snd) * n.1 ; cons'):
        value, = read_inputs(lists, text)
        assert show_value(value) == text
    rng = random.Random(5)
    values = [next(samples(rng, 1)) for _ in range(300)]
    assert read_inputs(lists, show_inputs(values[:40])) == values[:40]
    assert read_all(lists, [show_value(v) for v in values]) == values


def test_inputs_are_any_diagram_without_inputs(lists):
    for text, want in [('n.2 * n.3', [2, 3]), ('n.2 * n.3 ; sw', [3, 2]), ('n.1 * n.2 * n.0 ; id * cons ; cons', [(1, (2, 0))]),
                       ('n.7 ; copy', [7, 7]), ('n.7 ; step', [49]), ('id0', []), ('n.1 * quote.step * quote.step ; ite', [lists.quotes['step']]),
                       ('(n.1 * quote.step * quote.map ; ite) * n.9 ; run', [81])]:
        assert deeply(lambda: read_inputs(lists, text)) == want


@pytest.mark.parametrize('text, message', [
    ('5', 'written n.5'), ('-5', 'written n.m5'), ('foo', 'written s.foo'), ("'step", 'written quote.step'), ('(1 . 2)', 'cons for a pair'),
    ('(n.1', 'cannot read'), ('', 'cannot read'), ('n.1 n.2', 'cannot read'), ('n.1\nlet y = n.2', 'cannot read'),
    ('quote.nope', 'no definition'), ('step', 'takes 1 input'), ('n.1 ; n.2', 'does not match'), ('n.1 * nope', 'Undefined term: nope'),
])
def test_what_is_no_input(lists, text, message):
    with pytest.raises(InputError, match=re.escape(message)):
        read_inputs(lists, text)


def test_a_long_list_as_input(lists):
    long = 0
    for i in range(400):
        long = (i, long)
    assert deeply(lambda: read_inputs(lists, show_value(long, 10 ** 9))) == [long]


def test_running(lists):
    v = lambda t: read_inputs(lists, t)[0]
    three = 'n.1 * (n.2 * (n.3 * n.0 ; cons) ; cons) ; cons'
    assert show_value(run(lists, 'map', v('quote.step'), v(three))) == three.replace('n.3', 'n.9').replace('n.2', 'n.4')
    assert run(lists, 'sum.of.squares', v(three)) == 14
    power = Runtime(load(f'{EXAMPLES}/basics/power.chyp'))
    assert [run(power, 'power', n, 3) for n in range(7)] == [3 ** n for n in range(7)]
    ack = Runtime(load(f'{EXAMPLES}/basics/ackermann.chyp'))
    assert run(ack, 'ack', (2, 3)) == 9


def test_operations_are_the_same_compiled_and_as_data(work):
    """runtime.py says twice what an operation does: in Runtime.op, and as text for compiled definitions."""
    ops = {p: ins for p, (ins, outs) in PRIMS.items() if outs == 1 and p not in ('cons', 'checked')}
    text = ''.join(f'def f_{p} = {p}\n' for p in ops)
    rt = Runtime(load(write(work, 'ops.chyp', 'import lib.string\nimport lib.bits\ngen stop : 1 -> 1\n' + text)))
    assert rt.prog.errors == []
    rng = random.Random(3)
    memory = (((8, 8), -5), (((16, 2), 7), 0))
    special = ['', 64, 8, -3, 2**70, (8, 8), ((8, 8), 5), ((12, 8), 2**40), memory, rt.quotes['f_add'], rt.quotes['f_add'][1]]

    def result(fn):
        try:
            v = fn()
            return type(v), v
        except Stopped as e:
            return 'stopped', e.args[0]
    for p, ins in ops.items():
        for _ in range(500):
            args = [rng.choice(special) if rng.random() < .3 else next(samples(rng, 1)) for _ in range(ins)]
            x = args[-1]
            for a in reversed(args[:-1]):
                x = (a, x)
            assert result(lambda: rt.op(p, x)) == result(lambda: rt.call(f'f_{p}', args)), (p, args)


def test_long_lists_and_loops(lists):
    long = 0
    for _ in range(50_000):
        long = (1, long)
    assert run(lists, 'sum.of.squares', long) == 50_000


def test_endless_recursion_is_reported(work, capsys):
    p = write(work, 'loop.chyp', 'import lib.run\ngen f : 1 -> 1\ndef f = copy ; f * id ; add\n')
    assert main(['run', p, 'f', 'n.1']) == 1
    assert 'never ends' in capsys.readouterr().err


def test_import_with_a_name_is_as_in_chyp(work):
    """Chyp registers `.p.power`, which its grammar can't refer to. Accepting `p.power` would be a language of our own."""
    r = check(write(work, 'user.chyp', 'import power as p\ngen n.3 : 0 -> 1\ndef cube = n.3 * id ; p.power\n'))
    assert not r.ok and any('Undefined term: p.power' in m for _, _, m in r.errors)


# --- the supercompiler

def test_specialized_programs_agree(lists):
    three = 'n.1 * (n.2 * (n.3 * n.0 ; cons) ; cons) ; cons'
    cases = [('map', ['quote.step'], ['n.0', three, 'n.7']), ('fold', ['quote.pair.add', 'n.5'], ['n.0', three]),
             ('fold', ['quote.pair.add'], ['n.5 * (n.1 * (n.2 * n.0 ; cons) ; cons)', 'n.0 * n.0'])]
    for name, known, inputs in cases:
        given = read_all(lists, known)
        code = deeply(lambda: specialize(lists, name, given))
        for text in inputs:
            rest = read_inputs(lists, text)
            x = rest[0] if len(rest) == 1 else tuple(rest)
            assert deeply(lambda: lists.run_code(code, x)) == run(lists, name, *given, *rest)


def special(work, text, name, *known):
    """The runtime of a program, and the program `name` made for these inputs."""
    rt = with_supercompiler(load(write(work, 'given.chyp', 'import lib.run\n' + text)))
    assert rt.prog.errors == []
    return rt, specialize(rt, name, list(known))


def test_pairp_of_a_pair_that_is_partly_known(work):
    rt, p = special(work, 'def f = cons ; pairp\n', 'f', 1)
    assert rt.run_code(p, 5) == run(rt, 'f', 1, 5) == 1


def test_a_specialized_program_is_kept_when_it_is_run(work):
    rt = with_supercompiler(load(str(work / 'power.chyp')))
    cube = specialize(rt, 'power', [3])
    assert cube[0] == 'rec'
    rt, p = special(work, 'def f = id * (id * n.1 ; add) ; run\n', 'f', cube)
    assert rt.run_code(p, 4) == rt.run_code(cube, 5) == 125


def test_dyn_keeps_a_loop(work):
    """Without dyn the recursion is unrolled for the known number. With it, the loop stays."""
    text = open(work / 'power.chyp').read() + 'def slow = dyn * id ; power\n'
    rt, p = special(work, text, 'slow', 5)
    unrolled = specialize(rt, 'power', [5])
    assert "'if'" in repr(p) and "'if'" not in repr(unrolled)
    assert rt.run_code(p, 3) == rt.run_code(unrolled, 3) == 243


def test_a_program_that_gets_itself(work):
    """Nothing in the text says that this recurs: `down` is handed its own program."""
    text = '''gen quote.down : 0 -> 1
gen quote.down.on : 0 -> 1
gen quote.down.off : 0 -> 1
def down.off = del ; n.0
def down.on = copy ; (copy ; fst * (copy ; fst * (snd ; id * n.1 ; sub) ; cons) ; run) * n.2 * del ; add
def down = copy ; (snd * quote.down.on * quote.down.off ; ite) * id ; run
def f = copy * id ; id * cons ; run
'''
    rt = with_supercompiler(load(write(work, 'given.chyp', 'import lib.run\n' + text)))
    assert rt.prog.errors == [] and rt.quotes['down'][0] == 'call'
    p = specialize(rt, 'f', [rt.quotes['down']])
    assert [rt.run_code(p, n) for n in range(5)] == [0, 2, 4, 6, 8]


def test_the_limit_on_new_functions(work, monkeypatch):
    """A known number that grows below an unknown test would give functions without end."""
    lib = work / 'small'
    shutil.copytree(PRELUDE, lib)
    text = (lib / 'supercompiler.chyp').read_text()
    (lib / 'supercompiler.chyp').write_text(text.replace('n.3999', 'n.2'))
    monkeypatch.setattr('byssus.specialize.PRELUDE', str(lib))
    rt, p = special(work, '''gen up : 2 -> 1
gen quote.up.on : 0 -> 1
gen quote.up.off : 0 -> 1
def up.off = fst
def up.on = copy ; (fst ; id * n.1 ; add) * (snd ; id * n.1 ; sub) ; up
def up = cons ; copy ; (snd * quote.up.on * quote.up.off ; ite) * id ; run
''', 'up', 7)
    count, defs = 0, p[1][0]
    while defs:
        count, defs = count + 1, defs[1]
    assert count <= 4
    assert [rt.run_code(p, n) for n in range(8)] == list(range(7, 15))


STOPS = '''import lib.run
gen stop : 1 -> 1
gen n.7 : 0 -> 1
gen quote.bad : 0 -> 1
gen quote.good : 0 -> 1
def bad = del ; n.7 ; stop
def good = id
def f = id * copy ; id * (id * n.0 ; lt) * id ; id * (id * quote.bad * quote.good ; ite) * id ; id * run ; add
'''


def test_stop_waits_until_the_program_runs(work, capsys):
    path = write(work, 'stops.chyp', STOPS)
    assert main(['specialize', path, 'f', 'n.1', '--as', 'out']) == 0
    assert 'proved: out = n.1 * id ; f' in capsys.readouterr().out
    for where, name, known in (path, 'f', ['n.1']), (str(work / 'out.chyp'), 'out', []):
        assert main(['run', where, name, *known, 'n.5']) == 0
        assert capsys.readouterr().out == 'n.6\n'
        assert main(['run', where, name, *known, 'n.m5']) == 1
        assert 'stopped, and gave n.7' in capsys.readouterr().err


COUNTS = '''import lib.run
gen down : 1 -> 1
gen quote.down.on : 0 -> 1
gen quote.down.off : 0 -> 1
# n -> 2 * n, one by one
def down.off = del ; n.0
def down.on = id * n.1 ; sub ; down ; id * n.2 ; add
def down = copy ; ((n.0 * id ; lt) * quote.down.on * quote.down.off ; ite) * id ; run
# only the test on x decides if the calls happen
gen quote.twice : 0 -> 1
gen quote.none : 0 -> 1
def twice = down
def none = del ; n.0
def all = id * del ; down ; down
def some = id * (id * quote.twice * quote.none ; ite) ; sw ; run
'''


def test_runs_works_out_known_calls(work, capsys):
    path = write(work, 'counts.chyp', COUNTS)
    assert main(['specialize', path, 'all', 'n.40', '--as', 'kept', '--no-proof']) == 0
    assert main(['specialize', path, 'all', 'n.40', '--as', 'done', '--runs', '--no-proof']) == 0
    assert 'done.chyp: 1 definitions, 2 boxes' in capsys.readouterr().out
    assert 'ite' in open(work / 'kept.chyp').read()      # what the first `down` gives is forgotten, so the second one is a loop
    assert main(['specialize', path, 'some', 'n.40', '--as', 'maybe', '--runs', '--no-proof']) == 0
    for out, x, want in ('kept', 'n.7', 'n.160'), ('done', 'n.7', 'n.160'), ('maybe', 'n.1', 'n.80'), ('maybe', 'n.0', 'n.0'):
        capsys.readouterr()
        assert main(['run', str(work / (out + '.chyp')), out, x]) == 0
        assert capsys.readouterr().out == want + '\n'


def test_runs_leaves_stop_for_later(work, capsys):
    path = write(work, 'stops.chyp', STOPS)
    main(['specialize', path, 'f', 'n.m1', '--as', 'late', '--runs', '--no-proof'])
    capsys.readouterr()
    assert main(['run', str(work / 'late.chyp'), 'late', 'n.5']) == 0
    assert capsys.readouterr().out == 'n.4\n'
    assert main(['run', str(work / 'late.chyp'), 'late', 'n.m5']) == 1
    assert 'stopped, and gave n.7' in capsys.readouterr().err


def random_program(rng, depth):
    if depth == 0 or rng.random() < 0.2:
        return rng.choice([('arg', 0), ('lit', rng.randrange(4))])
    kind = rng.choice(['add', 'sub', 'mul', 'if'])
    parts = [random_program(rng, depth - 1) for _ in range(3)]
    return (kind, (parts[0], (parts[1], parts[2]))) if kind == 'if' else (kind, (parts[0], parts[1]))


def recursive(body, base):
    """f(x) = if x then body[f(x - 1)] else base"""
    call = ('self', ('sub', (('arg', 0), ('lit', 1))))
    return ('if', (('arg', 0), (('add', (body, call)), base)))


def test_first_projection_on_random_programs(futamura):
    rng = random.Random(7)
    compiler = run(futamura, 'compiler')
    for i in range(60):
        p = random_program(rng, 4)
        if i % 2:
            p = recursive(p, random_program(rng, 2))
        target = run(futamura, 'compile', p)
        assert deeply(lambda: futamura.run_code(compiler, p)) == target
        for x in range(5):
            assert deeply(lambda: futamura.run_code(target, x)) == run(futamura, 'interp', (p, x))


def test_futamura_projections_agree(futamura):
    assert run(futamura, 'compile.and.run', (FACT, 6)) == 720
    assert run(futamura, 'compilers.agree') == 1
    assert run(futamura, 'targets.agree', FACT) == 1
    assert run(futamura, 'generator.agrees') == 1


# --- proofs

@pytest.mark.parametrize('file, name, known, meaning', [
    ('power.chyp', 'power', ['n.5'], 'n.5 * id ; power'),
    ('lists.chyp', 'map', ['quote.step'], 'quote.step * id ; map'),
    ('lists.chyp', 'fold', ['quote.pair.add'], None),
    ('ackermann.chyp', 'ack', ['n.2'], 'n.2 * id ; cons ; ack'),
    ('match.chyp', 'match', ['n.1 * (n.1 * (n.2 * n.0 ; cons) ; cons) ; cons'], None),
])
def test_specialize_writes_a_checked_proof(work, file, name, known, meaning):
    assert main(['specialize', str(work / file), name, *known, '--as', 'out', '--no-check']) == 0
    r = check(work / 'out_proof.chyp')
    assert r.ok, (r.errors, [p for p in r.proofs if not p.ok])
    assert r.covers == 'out.chyp' and r.assumed == []
    assert meaning is None or r.meaning == f'out = {meaning}'


def test_specialize_a_program_that_looks_into_a_symbol(work):
    """The new file says where `symsize` and `symbyte` come from, and gives each as many inputs as it takes."""
    (work / 'letters.chyp').write_text("""import lib.run
import lib.string
def last = id * (copy ; id * (symsize ; id * n.1 ; sub) ; symbyte) ; add
def size = id * symsize ; add
""")
    for name in ('last', 'size'):
        assert main(['specialize', str(work / 'letters.chyp'), name, 'n.5', '--as', f'out_{name}']) == 0
    rt = Runtime(load(str(work / 'out_last.chyp')))
    assert not rt.prog.errors and rt.call('out_last', ['abc']) == 5 + ord('c')
    assert Runtime(load(str(work / 'out_size.chyp'))).call('out_size', ['abc']) == 8


def test_a_changed_program_loses_its_proof(work):
    assert main(['specialize', str(work / 'power.chyp'), 'power', 'n.3', '--as', 'out', '--no-check']) == 0
    path = work / 'out.chyp'
    text = path.read_text()
    path.write_text(text.replace('mul', 'add', 1))
    r = check(work / 'out_proof.chyp')
    assert not r.ok and 'does not state the definition' in r.errors[0][2]


def test_a_changed_proof_step_fails(work):
    assert main(['specialize', str(work / 'power.chyp'), 'power', 'n.3', '--as', 'out', '--no-check']) == 0
    path = work / 'out_proof.chyp'
    lines = path.read_text().splitlines()
    i = next(i for i, l in enumerate(lines) if l.endswith('by ite_1'))
    lines[i] = lines[i].replace('by ite_1', 'by ite_0')
    path.write_text('\n'.join(lines))
    assert not check(path).ok


@pytest.mark.parametrize('file', ['pure/texts', 'machine/laws'])
def test_laws_hold_when_run(file, tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    r = check(shutil.copy(f'{PRELUDE}/{file}.chyp', tmp_path / 'laws.chyp'))
    assert r.ok and r.tested > 0 and r.assumed == []


@pytest.mark.parametrize('text, message', [
    ('rule wrong : add = mul\n', 'is false'),
    ('theorem t : fst = snd\n', 'missing or incomplete'),
    ('rewrite t : fst = snd by dyn_id\n', 'does not hold'),
    ('rewrite t : fst = fst by nothing\n', 'not defined'),
    ('def f = nowhere\n', 'Undefined term'),
    ('gen quote.g : 0 -> 1\ndef f = quote.g * id ; run\n', 'quotes g'),
    ('def f = add ; copy ; add ; fst fst\n', 'Parse error'),
])
def test_mistakes_are_reported(work, text, message):
    r = check(write(work, 'bad.chyp', 'import lib.laws\n' + text))
    found = ' '.join([e[2] for e in r.errors] + [p.detail for p in r.proofs if not p.ok])
    assert not r.ok and message in found


def test_unproved_theorem_does_not_pass_quietly(work):
    r = check(write(work, 'bad.chyp', 'import lib.laws\ntheorem t : fst = snd\nrewrite u : fst = snd by t\n'))
    assert not r.ok


@pytest.mark.parametrize('given, message', [
    ('rule t : fst = snd\n', 't is false'),
    ('rewrite t : fst = snd by dyn_id\n', 't, which this file uses, is not proved'),
    ('rule far : fst = snd\nrewrite t : fst = snd by far\n', 'far is false'),
])
def test_a_proof_does_not_rest_on_a_wrong_import(work, given, message):
    given = write(work, 'given.chyp', 'import lib.laws\n' + given)
    r = check(write(work, 'uses.chyp', 'import given\nrewrite u : fst = snd by t\n'))
    assert not r.ok and all(p.ok for p in r.proofs)
    assert [(f, message in m) for f, _, m in r.errors] == [(given, True)]


def test_a_proof_can_use_a_rewrite_of_an_import(work):
    write(work, 'given.chyp', 'import lib.laws\nrewrite t : dyn ; dyn = dyn by dyn_id\nrewrite s : dyn = dyn ; dyn by -t\n'
          'rewrite r : dyn ; dyn\n  = dyn by t\n  = id by dyn_id\n')
    for rule, sides in ('t', 'dyn ; dyn = dyn'), ('s', 'dyn = dyn ; dyn'), ('r', 'dyn ; dyn = id'):
        r = check(write(work, 'uses.chyp', f'import given\nrewrite u : {sides} by {rule}\n'))
        assert r.ok and r.assumed == [], r.errors


PROVED = 'theorem t : dyn ; dyn = id\nproof\n  rewrite LHS\n    = dyn by dyn_id\n    = id by dyn_id\nqed\n'


@pytest.mark.parametrize('minus', ['', '-'])
@pytest.mark.parametrize('imported', [False, True])
def test_a_theorem_is_not_a_rule(work, imported, minus):
    """As in Chyp, which only takes a `rule`, a `rewrite` or a definition after `by`, and crashes on a theorem."""
    write(work, 'given.chyp', 'import lib.laws\n' + PROVED)
    sides = 'id = dyn ; dyn' if minus else 'dyn ; dyn = id'
    r = check(write(work, 'uses.chyp', ('import given\n' if imported else 'import lib.laws\n' + PROVED) + f'rewrite u : {sides} by {minus}t\n'))
    assert not r.ok and any('t is a theorem' in m and 'rewrite t' in m for _, _, m in r.errors)


def forget():
    """What this process remembers of the files that others import: after a few hundred files it is 10 GB."""
    loader.beginnings.clear()
    loader.befores.clear()
    gc.collect()


def test_no_shipped_file_uses_a_theorem_as_a_rule():
    """The files of the library have no errors at all, see test_every_file_of_the_library_can_be_opened_alone."""
    files = glob.glob(f'{EXAMPLES}/**/*.chyp', recursive=True)
    assert len(files) > 100
    for f in files:
        if '/lib/' not in f:
            assert [e for e in parse_file(f).errors if 'is a theorem' in e[2]] == [], f
            forget()


def test_assumptions_of_imports_are_listed(work):
    write(work, 'given.chyp', 'import lib.laws\ngen f : 1 -> 1\nrule f_f : f ; f = f\nrule other : f ; f ; f = f\n')
    r = check(write(work, 'uses.chyp', 'import given\nrewrite u : f ; f ; f = f ; f by f_f\n'))
    assert r.ok and r.assumed == ['f_f']


def test_specialize_refuses_a_wrong_law(work, capsys):
    laws = work / 'lib' / 'machine' / 'laws.chyp'
    laws.write_text(laws.read_text().replace('ite_1 : n.1 * id * id ; ite = id * del', 'ite_1 : n.1 * id * id ; ite = del * id'))
    assert main(['specialize', str(work / 'power.chyp'), 'power', 'n.3', '--as', 'out']) != 0
    assert 'proved: out' not in capsys.readouterr().out


def test_untestable_rules_are_listed(work):
    r = check(write(work, 'x.chyp', 'import lib.laws\ngen f : 1 -> 1\nrule f_f : f ; f = f\n'))
    assert r.ok and r.assumed == ['f_f']


def test_new_directory(tmp_path, capsys):
    assert main(['new', str(tmp_path / 'p')]) == 0
    assert main(['check', str(tmp_path / 'p')]) == 0
    assert main(['run', str(tmp_path / 'p' / 'hello.chyp'), 'scale', 'n.3', 'n.4']) == 0
    assert capsys.readouterr().out.strip().endswith('n.13')


def test_the_guide_is_right(work):
    r = check(write(work, 'guide.chyp', '''import lib.laws
gen quote.neg : 0 -> 1
gen quote.same : 0 -> 1
def neg = n.0 * id ; sub
def same = id
def abs = copy ; ((id * n.0 ; lt) * quote.neg * quote.same ; ite) * id ; run
def double = copy ; add
rewrite double_copy :
  double ; copy
  = copy ; add ; copy by double_def
  = copy ; copy * copy ; id * sw * id ; add * add by copy_add
'''))
    assert r.ok
    rt = Runtime(load(r.path))
    assert [run(rt, 'abs', n) for n in (-4, 0, 4)] == [4, 0, 4]


def test_specialize_keeps_files_it_did_not_make(work, capsys):
    before = (work / 'match.chyp').read_text()
    assert main(['specialize', str(work / 'power.chyp'), 'power', 'n.3', '--as', 'match']) == 1
    assert (work / 'match.chyp').read_text() == before


def test_loop(tmp_path, capsys):
    """A recursion with a pending * or + becomes a loop, with a proof."""
    shutil.copy(f'{EXAMPLES}/basics/power.chyp', tmp_path)
    add_prelude(str(tmp_path), 'run', 'pure.wires', 'machine.common')
    (tmp_path / 'rec.chyp').write_text('''import lib.run
gen fact : 1 -> 1
gen quote.fact.zero : 0 -> 1
gen quote.fact.step : 0 -> 1
def fact.zero = del ; n.1
def fact.step = copy ; (id * n.1 ; sub ; fact) * id ; mul
def fact = copy ; (id * quote.fact.step * quote.fact.zero ; ite) * id ; run
''')
    assert main(['loop', str(tmp_path / 'power.chyp'), 'power', '--as', 'fast']) == 0
    assert 'fast = n.1 * power ; mul' in capsys.readouterr().out
    rt = Runtime(load(str(tmp_path / 'fast.chyp')))
    assert [rt.call('fast', [n, 3]) for n in range(20)] == [3**n for n in range(20)]
    assert main(['loop', str(tmp_path / 'rec.chyp'), 'fact', '--as', 'f']) == 0
    assert Runtime(load(str(tmp_path / 'f.chyp'))).call('f', [10]) == 3628800


class OnlyImports:
    """Chyp's own grammar, for the imports of a text and nothing else: drawing the whole library for each file took 19 minutes."""

    def __init__(self, grammar):
        self.grammar = grammar

    def parse(self, text):
        return self.grammar.parse(''.join(piece for piece in loader.STATEMENT.split(text) if piece.startswith('import ')))


def test_chyp_itself_finds_the_imports(monkeypatch):
    """Chyp looks for every import from the folder of the file that it checks."""
    from byssus.kernel import parser
    monkeypatch.setattr(parser, 'parse_cache', {})
    monkeypatch.setattr(parser, 'GRAMMAR', OnlyImports(parser.GRAMMAR))
    assert any('not found' in m for _, _, m in parser.parse('# a\nimport lib.list\nimport lib.nowhere\n', f'{EXAMPLES}/basics/none.chyp').errors)
    for folder in ('basics', 'assembly', 'linux', 'interpreter'):
        for f in sorted(os.listdir(f'{EXAMPLES}/{folder}')):
            if f.endswith('.chyp') and not f.endswith('_run.chyp') and f != 'fast_proof.chyp':
                path = f'{EXAMPLES}/{folder}/{f}'
                with open(path) as file:
                    errors = parser.parse(file.read(), path).errors
                assert not [m for _, _, m in errors if 'not found' in m], path


def test_the_examples_fit_the_library(tmp_path):
    """Some examples use the instructions themselves, so these change when the wires of the processor do."""
    for folder in ('assembly', 'linux', 'search'):
        shutil.copytree(f'{EXAMPLES}/{folder}', tmp_path / folder, ignore=shutil.ignore_patterns('lib', 'build'))
        os.symlink(os.path.abspath(PRELUDE), tmp_path / folder / 'lib')
        for f in sorted((tmp_path / folder).glob('*.chyp')):
            assert load(str(f)).errors == [], f


def test_the_examples_have_the_same_prelude():
    for folder in os.listdir(EXAMPLES):
        lib = f'{EXAMPLES}/{folder}/lib'
        for f in glob.glob('**/*.chyp', root_dir=lib, recursive=True):
            with open(f'{lib}/{f}') as a, open(f'{PRELUDE}/{f}') as b:
                assert a.read() == b.read(), f'examples/{folder}/lib/{f} is not the one of the prelude'


def test_specialize_with_a_program_that_stays(tmp_path, capsys):
    """The new file needs the def of a program that is part of the result, so it imports the old file."""
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'a.chyp').write_text('import lib.laws\ngen quote.sq : 0 -> 1\ndef sq = copy ; mul\ndef t = eq\n')
    assert main(['specialize', str(tmp_path / 'a.chyp'), 't', 'quote.sq', '--as', 'b']) == 0
    assert 'proved: b = quote.sq * id ; t' in capsys.readouterr().out
    assert Runtime(load(str(tmp_path / 'b.chyp'))).call('b', [3]) == 0


def test_a_program_with_two_inputs_that_gets_a_pair(tmp_path, capsys):
    """`run` gives it one pair, so the proof has to take that apart."""
    (tmp_path / 'lib').symlink_to(PRELUDE)
    (tmp_path / 'a.chyp').write_text('import lib.laws\ngen quote.minus : 0 -> 1\ndef minus = sub\ndef h = quote.minus * cons ; run ; copy ; add\n')
    assert main(['specialize', str(tmp_path / 'a.chyp'), 'h', 'n.10', '--as', 'b']) == 0
    assert 'proved: b = n.10 * id ; h' in capsys.readouterr().out
    assert 'rule run_quote_minus : quote.minus * id ; run = copy ; fst * snd ; minus\n' in (tmp_path / 'b_proof.chyp').read_text()
    assert Runtime(load(str(tmp_path / 'b.chyp'))).call('b', [3]) == 14


def test_the_proofs_in_the_examples_fit_the_library():
    """A proof that byssus wrote states its own rules, and must be written again when the library gets one with the same name."""
    found = sorted(glob.glob(f'{EXAMPLES}/*/*_proof.chyp'))
    assert len(found) > 5
    for f in found:
        assert load(f).errors == [], f


@pytest.mark.parametrize('part', range(8))
def test_every_file_of_the_library_can_be_opened_alone(part):
    """The files in lib/x86/ import `lib.x86...` too, and none of them defines something twice. In parts, for several processors.
    test_derived_prelude checks the files in derived/."""
    files = sorted((f for f in glob.glob('**/*.chyp', root_dir=PRELUDE, recursive=True) if not f.startswith('derived/')), key=lambda f: -os.path.getsize(f'{PRELUDE}/{f}'))
    assert len(files) > 200
    for f in files[part::8]:
        assert load(f'{PRELUDE}/{f}').errors == [], f
        assert home(f'{PRELUDE}/{f}') == PRELUDE
        forget()


def test_a_library_from_before_x86_had_a_folder_is_not_mixed_with_this_one(work):
    shutil.rmtree(work / 'lib' / 'x86')
    (work / 'lib' / 'instructions.chyp').write_text('import lib.x86')
    with pytest.raises(Problem, match='older byssus'):
        add_prelude(str(work), 'x86.control.sysv')
    assert not (work / 'lib' / 'x86').exists()


def test_directory_without_lib(tmp_path):
    """Before there was a lib/ folder, the prelude was next to the programs."""
    for f in glob.glob('**/*.chyp', root_dir=PRELUDE, recursive=True):
        (tmp_path / f).parent.mkdir(parents=True, exist_ok=True)
        with open(f'{PRELUDE}/{f}') as file:
            (tmp_path / f).write_text(file.read().replace('import lib.', 'import '))
    with open(f'{EXAMPLES}/basics/power.chyp') as file:
        (tmp_path / 'power.chyp').write_text(file.read().replace('import lib.', 'import '))
    assert main(['specialize', str(tmp_path / 'power.chyp'), 'power', 'n.3', '--as', 'cube']) == 0
    assert not (tmp_path / 'lib').exists()
    (tmp_path / 'laws.chyp').write_text('import nowhere\n')
    r = check(str(tmp_path / 'cube_proof.chyp'))
    assert [(os.path.basename(f), line) for f, line, m in r.errors if 'nowhere' in m] == [('laws.chyp', 1)]


def test_import_without_lib_says_so(work):
    r = check(write(work, 'bad.chyp', 'import run\n'))
    assert 'did you mean lib.run?' in r.errors[0][2]


def test_a_name_in_the_library_has_one_meaning():
    """a program that imports two files with different meanings of a name is refused. `truth` is in a file that only the laws import"""
    said = {}
    for path in glob.glob(os.path.join(PRELUDE, '**', '*.chyp'), recursive=True):
        with open(path) as f:
            for name, text in re.findall(r'(?m)^(?:def|let|rule|theorem)\s+(\S+)([^\n]*)', f.read()):
                said.setdefault(name, {}).setdefault(' '.join(text.split('#')[0].split()), path)
    assert [n for n, texts in said.items() if len(set(texts.values())) > 1] == ['truth']
