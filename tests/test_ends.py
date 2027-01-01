"""Programs that are not known to end, and may not be erased."""
import pathlib
import shutil

import pytest

from byssus.check import check_file
from byssus.ends import erasable, names, not_known_to_end
from byssus.loader import load
from byssus.specialize import PRELUDE
from byssus.values import Name
from byssus.x86 import native
from byssus.x86.build import loaded
from byssus.x86.native import Compiler
from byssus.x86.select import Picker

EXAMPLES = pathlib.Path(__file__).parent.parent / 'examples' / 'basics'
FOREVER = """import lib.laws
gen forever : 0 -> 1
def forever = forever ; id * n.1 ; add
rule copy_forever : forever ; copy = forever * forever
rule drop_forever : forever ; del = id0
rule minus_itself : copy ; sub = del ; n.0
rule next_minus   : copy ; (id * n.1 ; add) * id ; sub = del ; n.1
"""
ZERO_IS_ONE = FOREVER + """rewrite zero_is_one : n.0
  = forever ; del ; n.0 by -drop_forever
  = forever ; copy ; sub by -minus_itself
  = forever * forever ; sub by copy_forever
  = forever * forever ; (id * n.1 ; add) * id ; sub by forever_def
  = forever ; copy ; (id * n.1 ; add) * id ; sub by -copy_forever
  = forever ; del ; n.1 by next_minus
  = n.1 by drop_forever
"""


@pytest.fixture
def write(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')

    def put(name, text):
        (tmp_path / name).write_text(text)
        return str(tmp_path / name)
    return put


def refused(path):
    r = check_file(path)
    assert all(p.ok for p in r.proofs), r.proofs          # the steps are right, what they rest on is not
    assert r.ok is not bool(r.errors)
    return [m for _, _, m in r.errors]


def test_zero_is_one(write):
    path = write('zero.chyp', ZERO_IS_ONE)
    error, = refused(path)
    assert error == 'rule drop_forever erases forever, which is not known to end: it calls itself, and its input is not seen to get smaller'
    error, = refused(write('uses.chyp', 'import zero\nrewrite one_is_zero : n.1 = n.0 by -zero_is_one\n'))
    assert error.startswith('rule drop_forever erases forever')


def test_copying_is_fine(write):
    """If f never ends, neither side of `f ; copy = f * f` does."""
    assert not refused(write('two.chyp', FOREVER.replace('rule drop_forever : forever ; del = id0\n', '')
                             + 'rewrite two : forever ; copy = forever * forever by copy_forever\n'))


def test_a_definition_that_erases_a_call_to_itself(write):
    """Such a call has to run too, unless it gets a smaller input."""
    path = write('own.chyp', """import lib.run
gen n.1 : 0 -> 1
gen loop : 1 -> 1
gen one : 1 -> 1
gen two : 1 -> 1
gen down : 1 -> 1
gen quote.down.end : 0 -> 1
gen quote.down.more : 0 -> 1
def loop = copy ; loop * id ; del * id
def one = copy ; two * id ; del * id
def two = one
def down.end = id
def down.more = copy ; (id * n.1 ; sub ; down) * id ; del * id
def down = copy ; (n.1 * id ; lt) * id ; (id * quote.down.more * quote.down.end ; ite) * id ; run
""")
    prog = load(path)
    assert not prog.errors
    assert {n: len(es) for n, es in prog.stays.items()} == {'loop': 1, 'one': 1}


@pytest.mark.parametrize('rule, why', [
    ('run ; del = del * del', 'runs a program that it gets'),
    ('quote.forever.one * id ; run ; del = del', 'calls forever.one'),
    ('hides ; del = del', 'calls forever.one'),                                          # only opening it shows what it erases
    ('gets ; del = del * del', 'runs a program that it gets'),
    ('itself ; del = id0', 'runs a program that is only known while running'),
    ('quote.fine * id ; gets ; del = del', ''),
    ('quote.gets * (quote.fine * id ; cons) ; run ; del = del', ''),
    ('quote.gets * quote.fine * id ; pev * id ; run ; del = del', ''),
    ('fixpoint ; del = del', ''),                                                        # makes a program, runs nothing
])
def test_what_may_be_erased(write, rule, why):
    errors = refused(write('rule.chyp', f"""import lib.computer_laws
gen quote.forever.one : 0 -> 1
def forever.one = id * n.1 ; add ; quote.forever.one * id ; run
def hides = copy ; id * (forever.one ; del)
def gets = run
gen quote.gets : 0 -> 1
def fine = id * n.1 ; add
gen quote.fine : 0 -> 1
gen quote.up : 0 -> 1
def up = copy ; fst * snd ; run ; id * n.1 ; add
def itself = quote.up * n.0 ; fixpoint * id ; run
rule r : {rule}
"""))
    assert [why in e for e in errors] == [True] * bool(why), errors


def test_a_program_that_stops(write):
    """`agree` gives its input if both are the same and stops if not. Erasing it erases that test."""
    error, = refused(write('stops.chyp', """import lib.laws
import lib.native
rule agree_ends : agree ; del = del * del
"""))
    assert 'leaves the whole program' in error


RUN_ITE = """import lib.laws
gen quote.forever.one : 0 -> 1
def forever.one = id * n.1 ; add ; quote.forever.one * id ; run
def fine = id * n.1 ; add
gen quote.fine : 0 -> 1
rule run_fine : quote.fine * id ; run = fine
rule drop_quote : quote.forever.one ; del = id0
"""


@pytest.mark.parametrize('program, right', [('quote.fine', True), ('quote.forever.one', False), ('id', False)])
def test_choosing_a_program_before_or_after_running_it(write, program, right):
    """Running both never ends if the one that is not chosen does not, so that is another program."""
    errors = refused(write('one.chyp', RUN_ITE + f"""
rewrite both : id * {program} * quote.fine * id ; ite * id ; run
  = id * {program} * quote.fine * copy ; id * id * sw * id ; id * run * run ; ite by run_ite
"""))
    assert ['both uses run_ite' in e for e in errors] == [True] * (not right)


def test_a_definition_that_runs_both(write):
    """The same, with names for the two sides."""
    error, = refused(write('named.chyp', RUN_ITE + """
def lazy = id * quote.forever.one * quote.fine * id ; ite * id ; run
def strict = id * quote.forever.one * quote.fine * copy ; id * id * sw * id ; id * run * run ; ite
rewrite same : lazy
  = id * quote.forever.one * quote.fine * id ; ite * id ; run by lazy_def
  = id * quote.forever.one * quote.fine * copy ; id * id * sw * id ; id * run * run ; ite by run_ite
  = strict by -strict_def
"""))
    assert 'same uses run_ite' in error


def test_the_program_that_is_not_chosen(write):
    """It is erased here after it was run, which would prove `forever.one ; del = del`."""
    error, = refused(write('two.chyp', RUN_ITE + """
rewrite dropped : fine
  = quote.fine * id ; run by -run_fine
  = quote.fine * quote.forever.one * id ; id * del * id ; run by -drop_quote
  = n.1 * quote.fine * quote.forever.one * id ; ite * id ; run by -ite_1
  = n.1 * quote.fine * quote.forever.one * copy ; id * id * sw * id ; id * run * run ; ite by run_ite
  = quote.fine * quote.forever.one * copy ; id * sw * id ; run * run ; id * del by ite_1
"""))
    assert 'this step erases' in error
    errors = refused(write('uses.chyp', 'import two\nrewrite too : fine = quote.fine * quote.forever.one * copy ; id * sw * id ; run * run ; id * del by dropped\n'))
    assert any('this step erases' in e for e in errors)             # also where `check` has forgotten the diagrams of the imported proof


def test_the_same_in_two_steps(write):
    """The erasing is in another theorem, which does not use run_ite itself."""
    errors = refused(write('three.chyp', RUN_ITE + """
rewrite later : n.1 * quote.fine * quote.forever.one * copy ; id * id * sw * id ; id * run * run ; ite
  = quote.fine * quote.forever.one * copy ; id * sw * id ; run * run ; id * del by ite_1
rewrite dropped : n.1 * quote.fine * quote.forever.one * id ; ite * id ; run
  = n.1 * quote.fine * quote.forever.one * copy ; id * id * sw * id ; id * run * run ; ite by run_ite
"""))
    assert any('this step erases' in e for e in errors)


REC = """import lib.run
gen f : 1 -> 1
gen n.3 : 0 -> 1
gen quote.more : 0 -> 1
gen quote.end : 0 -> 1
def end = id
def f = copy ; ({test}) * id ; (id * quote.more * quote.end ; ite) * id ; run
def more = {more}
"""


@pytest.mark.parametrize('ends, test, more', [
    (True, 'n.0 * id ; lt', 'id * n.1 ; sub ; f'),
    (True, 'n.0 * id ; lt', 'id * n.2 ; div ; f'),
    (True, 'pairp', 'snd ; f'),
    (True, 'pairp', 'copy ; (fst ; f) * (snd ; f) ; cons'),
    (True, 'id', 'snd ; f'),                                     # the end of a list is 0
    (True, 'snd', 'copy ; snd * (copy ; fst * snd ; mod) ; cons ; f'),                 # gcd
    (True, 'id * n.3 ; lt', 'id * n.1 ; add ; f'),
    (False, 'id', 'id * n.1 ; sub ; f'),                         # -1, -2, ...
    (False, 'id', 'id * n.2 ; div ; f'),                         # -1 / 2 is -1
    (False, 'n.0 * id ; lt', 'id * n.1 ; add ; f'),
    (False, 'n.0 * id ; lt', 'id * n.1 ; div ; f'),
    (False, 'n.0 * id ; lt', 'f'),
    (False, 'id * n.3 ; lt', 'id * n.1 ; sub ; f'),
    (False, 'del * n.1', 'snd ; f'),
    (False, 'pairp', 'copy ; snd * fst ; cons ; f'),
    (False, 'pairp', 'copy ; cons ; snd ; f'),
    (False, 'n.0 * id ; lt', 'id * n.1 ; sub ; id * n.3 ; add ; f'),
    (False, 'n.0 * id ; lt', 'id * n.1 ; sub ; f ; f'),          # f gives anything
])
def test_recursions(write, ends, test, more):
    p = load(write('f.chyp', REC.format(test=test, more=more)))
    assert not p.errors, p.errors
    assert ('f' not in not_known_to_end(p.codes)) is ends


def test_two_inputs_take_turns(write):
    """Ackermann's function in the examples only stops at 0, so with numbers below 0 it never ends."""
    text = (EXAMPLES / 'ackermann.chyp').read_text()
    assert 'ack' in not_known_to_end(load(write('ack.chyp', text)).codes)
    for part in ('fst', 'snd'):
        old = f'copy ; {part} * quote'
        assert text.count(old) == 1
        text = text.replace(old, f'copy ; ({part} ; n.0 * id ; lt) * quote')
    assert not_known_to_end(load(write('ack.chyp', text)).codes) == {}


def test_the_example_files(write):
    known, lists = load(f'{PRELUDE}/array.chyp'), load(f'{PRELUDE}/list.chyp')
    unseen = not_known_to_end(lists.codes)
    assert not known.errors and not_known_to_end(known.codes) == unseen           # nothing of its own
    assert not unseen.keys() & {'list.size', 'list.turn', 'list.join', 'list.map', 'list.keep', 'list.fold'}


def test_a_false_law_in_another_file(tmp_path):
    """The program that never ends is dropped by a lemma of another file, which looks true there."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'law.chyp').write_text('''import lib.laws
rule del_run : run ; del = del * del
rewrite run_dropped : run ; del
  = del * del by del_run
''')
    (tmp_path / 'z.chyp').write_text('''import law
gen loop : 1 -> 1
def loop = loop ; id * n.1 ; add
gen quote.loop : 0 -> 1
rule run_loop : quote.loop * id ; run = loop
rule drop_quote : quote.loop ; del = id0
rewrite dropped : loop ; del
  = quote.loop * id ; run ; del by -run_loop
  = quote.loop * id ; del * del by run_dropped
  = del by drop_quote
''')
    for name in 'law.chyp', 'z.chyp':
        r = check_file(str(tmp_path / name))
        assert not r.ok and any('del_run erases run' in m for _, _, m in r.errors), r.errors


def test_a_value_that_shares_its_parts_is_read_once():
    """The value has 2 to the 60 parts, if each use of a part counts. The file searcher has values like that."""
    v = ('in', (Name('f'),))
    for _ in range(60):
        v = ('p', v, v)
    assert set(names(v)) == {'f'}


def test_what_ends_is_worked_out_again_only_when_a_definition_changes(tmp_path, monkeypatch):
    """The compiler keeps the last answer between its attempts."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    head = 'import lib.run\nimport lib.process\n\ngen n.5 : 0 -> 1\ngen f : 1 -> 1\n'
    (tmp_path / 'round.chyp').write_text(head + 'def f = id * n.5 ; add ; f\ndef main = one.argument ; copy * id ; id * (f ; del) * id ; print\n')
    (tmp_path / 'once.chyp').write_text(head + 'def f = id * n.5 ; add\ndef main = one.argument ; copy * id ; id * (f ; del) * id ; print\n')
    seen = []
    look = Compiler.look_for_endings
    monkeypatch.setattr(Compiler, 'look_for_endings', lambda self: seen.append(1) or look(self))
    monkeypatch.setattr(native, 'LAST', [])
    picker = Picker(loaded(str(tmp_path / 'lib' / 'x86' / 'pick_checked.chyp')))
    prog, other = loaded(str(tmp_path / 'round.chyp')), loaded(str(tmp_path / 'once.chyp'))

    def endings(p):
        c = Compiler([p], picker, {}, {}, set())
        return c.stays, c.endless
    first = endings(prog)
    assert 'f' in first[1]
    first[1].clear()                             # what one attempt does to its answer changes nothing for the next
    assert 'f' in endings(prog)[1] and len(seen) == 1
    prog.defs['f'] = other.defs['f']             # the same names, and another definition
    changed = endings(prog)
    assert len(seen) == 2 and 'f' not in changed[1]
    native.LAST.clear()
    assert changed == endings(prog)


# ------------------------------------------------------------ definitions that call each other: `f` goes round without an end
ROUND = """import lib.run
import lib.list
gen f : 1 -> 1
gen g : 1 -> 1
gen h : 1 -> 1
gen n.3 : 0 -> 1
gen quote.f : 0 -> 1
gen quote.g : 0 -> 1
gen quote.h : 0 -> 1
def h = {h}
def g = {g}
def f = {f}
"""

@pytest.mark.parametrize('f, g, h', [
    ('copy ; f * g ; add', 'del ; quote.f', 'id'),                          # g only names f, so its own calls are no trouble
    ('copy ; (quote.f * id ; run) * g ; add', 'del ; quote.f', 'id'),       # the same, and f runs itself by its name
    ('copy ; f * g ; add', 'copy ; pairp * quote.h * quote.g * id ; branch', 'snd ; copy ; g * (del ; quote.f) ; cons'),   # g gets smaller, f doesn't
    ('g', 'copy ; h * (del ; quote.f) ; cons ; fst', 'copy ; (fst ; f) * snd ; add'),        # all three in one round
    ('copy ; (copy ; g * id ; run) * id ; add', 'del ; quote.f', 'id'),            # g gives f, and f runs what it gets
    ('copy ; pairp * quote.f * quote.g * id ; branch', 'del ; quote.f', 'id'),     # chosen first and then run
    ('copy ; (quote.f * id ; cons ; h) * g ; add', 'del ; quote.f', 'copy ; fst * snd ; run'),         # handed to a definition that runs it
    ('copy ; (quote.f * (id * n.0 ; cons) ; list.map) * g ; cons', 'del ; quote.f', 'id'),           # and to one that calls itself
])
def test_each_round_has_to_get_smaller(write, f, g, h):
    p = load(write('f.chyp', ROUND.format(f=f, g=g, h=h)))
    assert not p.errors, p.errors
    bad = erasable(p.codes, {})[0]
    assert 'f' in bad, bad


@pytest.mark.parametrize('f, g, h', [
    ('copy ; pairp * quote.g * quote.h * id ; branch', 'copy ; (fst ; f) * (snd ; f) ; cons', 'id'),
    ('copy ; pairp * quote.g * quote.h * id ; branch', 'snd ; copy ; pairp * quote.f * quote.h * id ; branch', 'id'),
])
def test_rounds_that_get_smaller(write, f, g, h):
    p = load(write('f.chyp', ROUND.format(f=f, g=g, h=h)))
    assert not p.errors, p.errors
    assert not {'f', 'g', 'h'} & set(erasable(p.codes, {})[0])
