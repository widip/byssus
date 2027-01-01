"""Rules that nobody proved: `check` has to notice when one of them is false. The files in zero_is_one/ prove 0 = 1, or
state a rule from which that follows."""
import random
import re
import shutil
import time
from pathlib import Path

import pytest

from byssus import check, loader
from byssus.check import check_file, one_sided, quick, try_rule
from byssus.loader import load
from byssus.runtime import RunError, Runtime
from byssus.specialize import PRELUDE

HERE = Path(__file__).parent


@pytest.fixture
def judged(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')

    def judge(text):
        (tmp_path / 'x.chyp').write_text(text)
        return quick(lambda: check_file(str(tmp_path / 'x.chyp')))
    return judge


@pytest.mark.parametrize('file, why', [
    ('1-false-for-one-number', 'rule never is false: on n.123456789'),
    ('2-answers-that-take-too-long', 'rule climb_is_zero may be false'),
    ('3-another-name', 'it may never end: it calls forever'),
    ('4-checked', 'rule drop_hidden erases hidden'),
    ('5-ends-on-one-input', 'regex.ite_into only holds for programs that end'),
    ('6-through-a-name', 'rule drop_climb erases climb, which is not known to end'),
    ('7-a-box-without-an-output', 'rule drop_wrapped erases wrapped, which is not known to end'),
    ('8-beside-a-result', 'rule drop_beside erases climb, which is not known to end'),
    ('9-two-boxes-without-an-output', 'rule drop_both erases sink ; quiet, which is not known to end'),
    ('10-a-rule-with-no-del', 'rule drop_sink erases sink, which is not known to end'),
    ('11-a-box-that-cannot-be-quoted', 'rule drop_both erases climb ; quote.two, which is not known to end'),
    ('12-a-box-that-an-equation-names', 'rule drop_both erases named ; quote.named, which is not known to end'),
    ('13-a-definition-that-cannot-run', 'rule drop_over erases over, which is not known to end'),
    ('14-sink-calls-sink', 'rule drop_f erases f, which is not known to end'),
    ('15-handed-in', 'rule drop_f9 erases f9, which is not known to end'),
    ('16-handed-in-and-erased-there', 'rule drop_f9 erases f9, which is not known to end'),
    ('17-what-a-quote-is', 'rule drop_foo erases foo, which is not known to end'),
    ('18-what-a-quote-is-a-program', 'rule drop_foo erases foo, which is not known to end'),
    ('19-run-ite-behind-an-equation', '-own only holds for programs that end'),
    ('20-erased-checked', 'rule r may be false'),
    ('21-runs-what-a-quote-is', 'rule drop_foo erases quote.foo ; run, which is not known to end'),
    ('37-a-program-in-a-pair', 'r only holds for programs that end'),
    ('39-false-for-four', 'rule r is false'),
    ('35-a-quote-that-never-ends', 'rule foo_name says that quote.foo is something that is not known to end'),
])
def test_zero_is_not_one(judged, file, why):
    r = judged((HERE / 'zero_is_one' / f'{file}.chyp').read_text())
    assert not r.ok and why in ' '.join(e[2] for e in r.errors)


@pytest.mark.parametrize('file, names', [
    ('22-two-boxes-without-a-meaning', ['hide_is', 'drop_hide', 'drop_show']),
    ('23-an-equation-with-a-box-beside', ['foo_is', 'drop_foo']),
    ('24-never-met-by-a-trial', ['r']),
    ('25-assumed-inside-a-definition', ['hide_is', 'drop_over', 'drop_show']),
    ('26-a-name-that-two-rules-say', ['foo_is']),
    ('27-the-same-with-a-program', ['foo_is']),
    ('28-the-same-through-another-box', ['foo_is']),
    ('29-the-quote-of-a-basic-box', ['name']),
    ('30-the-same-with-a-number', ['name']),
    ('31-a-law-of-the-library', ['other_is_right']),
    ('32-the-other-order', ['foo_name']),
    ('33-two-quotes', ['name']),
    ('34-each-says-what-the-other-is', ['a_is', 'b_is'])])
def test_what_nobody_can_refute_is_named(judged, file, names):
    """Nothing says what a box without a meaning is, and no trial meets every number."""
    r = judged((HERE / 'zero_is_one' / f'{file}.chyp').read_text())
    assert sorted(r.assumed) == sorted(names)


@pytest.mark.parametrize('file', ['38-endless-on-four', '40-false-for-four-inputs-together'])
def test_what_only_some_inputs_would_show_is_named(judged, file):
    """4 is not among the numbers that are tried, because the program makes it from 2 and 2. And nobody tries all inputs together."""
    r = judged((HERE / 'zero_is_one' / f'{file}.chyp').read_text())
    assert 'r' in r.trusted


def other_library(folder):
    """The library, where one definition is another one. For 123456789 it says yes, and for anything else no."""
    shutil.copytree(PRELUDE, folder / 'lib')
    changed = folder / 'lib/regex/smallest.chyp'
    text = changed.read_text()
    new = re.sub(r'^def regex\.smallest = .*$', 'def regex.smallest = copy ; mul ; id * n.15241578750190521 ; eq', text, flags=re.M)
    assert new != text
    changed.write_text(new.replace('gen n.0 : 0 -> 1\n', 'gen n.0 : 0 -> 1\ngen n.15241578750190521 : 0 -> 1\n', 1))
    shutil.copy(HERE / 'zero_is_one/other_library/use.chyp', folder)
    return folder / 'use.chyp'


def test_a_law_of_the_library_about_other_definitions(judged, tmp_path):
    """Nobody tried it about those, so the report names it, as any rule of the user."""
    assert 'instance' in judged((HERE / 'zero_is_one/36-a-law-of-the-library-about-other-boxes.chyp').read_text()).trusted
    assert 'regex.smallest_twice' in check_file(str(other_library(tmp_path / 'program'))).trusted


def test_what_both_sides_run_may_be_erased(judged):
    """`climb` never ends, but each side runs it, so the rule doesn't make a program end that did not."""
    text = """import lib.run
gen climb : 1 -> 1
gen n.1 : 0 -> 1
def climb = climb ; id * n.1 ; add
rule beside : copy ; (climb ; del) * id = """
    assert judged(text + 'copy ; (climb ; copy ; del * del) * id\n').ok
    r = judged(text + 'id\n')
    assert not r.ok and 'rule beside erases climb' in r.errors[0][2]


@pytest.mark.parametrize('rule', [
    'id * n.4096 ; lt = id * n.4097 ; lt',                                 # false for 4096
    'copy ; id * (id * n.1 ; add) ; lt = del ; n.0',
    'id * id ; eq = del * del ; n.0',                                      # false where both are the same
])
def test_a_law_that_is_almost_true(judged, rule):
    r = judged(f'import lib.run\ngen n.4096 : 0 -> 1\ngen n.4097 : 0 -> 1\nrule almost : {rule}\n')
    assert not r.ok and 'almost is false' in r.errors[0][2]


def test_numbers_inside_definitions_count(judged):
    r = judged('import lib.run\ngen n.777777 : 0 -> 1\ngen n.5 : 0 -> 1\ndef odd = id * n.777777 ; eq\ngen f : 1 -> 1\ndef f = odd ; id * n.5 ; mul\nrule almost : f = del ; n.0\n')
    assert not r.ok and 'n.777777' in r.errors[0][2]


def test_slow_is_not_false(judged, monkeypatch):
    """A program that ends, but not soon: nothing is wrong, and nothing was confirmed."""
    monkeypatch.setattr(check, 'SECONDS', 0.0001)
    monkeypatch.setattr(check, 'AGAIN', 0.0001)
    r = judged('import lib.laws\nimport lib.category.numbers.induction\nrule slow : nat.where ; del = nat.where ; del\n')
    assert r.ok


def sided(file):
    prog = load(f'{PRELUDE}/{file}')
    return one_sided(prog, set(prog.state.stated))


def test_which_rules_run_a_program_on_one_side_only():
    assert sided('laws.chyp') == {'run_ite'}
    assert sided('category/numbers/induction.chyp') == {'run_ite', 'induction_nat', 'induction_list'}


@pytest.mark.parametrize('name', ['induction_nat', 'something'])
def test_induction_needs_a_program_that_ends_whatever_its_name(judged, name):
    text = (Path(PRELUDE) / 'category/numbers/induction.chyp').read_text().replace('induction_nat', name)
    forever = ('gen quote.forever : 0 -> 1\ngen quote.zero : 0 -> 1\ngen forever : 1 -> 1\ndef forever = forever ; id * n.1 ; add\ndef zero = del ; n.0\n'
               'rewrite use : quote.forever * quote.zero * quote.zero * id ; id * del * del * nat ; run\n  = quote.forever * quote.zero * quote.zero * id ; '
               + text.split(f'rule {name} : ')[1].split('\n  = ')[1].split('\n')[0] + f' by {name}\n')
    r = judged(text + forever)
    assert not r.ok and f'{name} only holds for programs that end' in ' '.join(e[2] for e in r.errors)


def test_wrong_boxes_are_noticed():
    """One box of a true law is exchanged. Most of these laws are false only near the numbers in them."""
    from byssus.kernel.rule import Rule
    prog = load(f'{PRELUDE}/x86/flags/ranges.chyp')
    rt, rng = Runtime(prog), random.Random(5)
    other = {'x86_less': 'x86_below', 'x86_below': 'x86_less', 'x86_and': 'x86_or', 'x86_or': 'x86_and', 'x86_add64': 'x86_sub64'}
    found = tried = 0
    names = [n for n in prog.state.stated if prog.state.where[n][0] == prog.path]
    for n in rng.sample(names, len(names)):
        rule = prog.state.rules[n]
        g = rule.rhs.copy()
        e = next((e for e in g.edges() if str(g.edge_data(e).value) in other), None)
        if e is None or tried == 12:
            continue
        g.edge_data(e).value = other[str(g.edge_data(e).value)]
        tried += 1
        found += try_rule(prog, rt, Rule(rule.lhs, g, 'wrong'))[0] == 'false'
    assert tried >= 8 and found >= tried - 1


def test_programs_inside_a_pair(tmp_path):
    """A box may get the program that it runs inside a pair. What counts is that program, not the pair."""
    text = '''import lib.run
gen n.0 : 0 -> 1
gen n.1 : 0 -> 1
gen quote.fine : 0 -> 1
gen quote.forever : 0 -> 1
gen forever : 1 -> 1
def fine = snd
def forever = forever
def apply = copy ; fst * snd ; run
rule one_side : id * id ; cons ; copy ; apply * del ; copy ; eq = del * del ; n.1
rewrite here :
  PROGRAM * id ; cons ; copy ; apply * del ; copy ; eq
  = PROGRAM * id ; del * del ; n.1 by one_side
'''
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    said = []
    for program in ('quote.fine', 'quote.forever'):
        path = tmp_path / f'{program[6:]}.chyp'
        path.write_text(text.replace('PROGRAM', program))
        said.append(' '.join(m for _, _, m in check_file(str(path)).errors))
    assert 'one_side only holds' not in said[0]
    assert 'one_side only holds' in said[1]


@pytest.mark.parametrize('then', ['an answer', 'an error'])
def test_a_pause_of_the_machine(tmp_path, monkeypatch, then):
    """A busy machine can stop for longer than one input may take. That says nothing about the rule."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    prog = load(str(tmp_path / 'lib/x86/arithmetic/pick_checked.chyp'))
    real, calls = check.outcome, []

    def paused(*given):
        calls.append(1)
        if len(calls) == 5:
            time.sleep(1.5 * check.SECONDS)
        if len(calls) == 7 and then == 'an error':       # the one that got more time
            raise RunError('nobody has no definition')
        return real(*given)
    monkeypatch.setattr(check, 'outcome', paused)
    assert try_rule(prog, Runtime(prog), prog.state.rules['pick_add']) == ('held', '')


def test_a_program_that_ends_on_some_inputs_only():
    """Both sides run the program, but one of them on one more input: that erases a run that may not end."""
    assert 'regex.ite_into' in sided('regex/laws.chyp')
    assert 'array_at_sized' in sided('array_laws.chyp')


def test_looking_for_a_place_ends():
    """`check` names `pure.del_where` as assumed, since machine/unique.chyp doesn't say what the box is. Where it has a def, it ends if the programs that it gets do."""
    ends = check.Endings(load(f'{PRELUDE}/machine/places.chyp'))
    assert 'pure.where' not in ends.bad and ends.blame(check.box_graph('pure.where', 5, 1)) == check.INPUT


def test_the_rules_that_the_native_program_does_not_believe():
    """It has no way to see that a law of the library holds only for programs that end, so examples/shell/stated.chyp has a list of those."""
    text = (HERE.parent / 'examples/shell/stated.chyp').read_text()
    line, = (l for l in text.splitlines() if l.startswith('let one.sided ='))
    listed = set(re.findall(r's\.([\w.]+)', line))
    found = set()
    for path in sorted(Path(PRELUDE).rglob('*.chyp')):
        if re.search(r'^rule .*(\brun\b|list\.(map|fold|keep)|ite_into|eq_stands)|^rule (array_|induction_)', path.read_text(), re.M):
            prog = load(str(path))
            found |= check.one_sided(prog, {n for n in prog.state.stated if prog.state.where[n][0] == prog.path})
    assert found == listed


@pytest.mark.parametrize('by', ['rule(mine)', 'rule(mine )', 'rule(- - mine)', 'rule(mine # of the library\n )', 'rule(mine, x)', 'simp(+nodefs, mine )', 'simp(mine$)', 'simp(\tmine\n, +nodefs)'])
def test_a_rule_is_named_however_it_is_written(tmp_path, by):
    """What stands behind the name of a rule doesn't count in Chyp. `check` took `mine ` for a rule that is not there, and didn't say that nobody proved it."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'lib' / 'wrong.chyp').write_text('import lib.laws\nrewrite mine : n.0\n  = n.1 by refl\n')
    (tmp_path / 'a.chyp').write_text(f'import lib.laws\nimport lib.wrong\nrewrite zero_is_one : n.0\n  = n.1 by {by}\n')
    r = check_file(str(tmp_path / 'a.chyp'))
    assert not r.ok and ('- -' in by or any('mine, which this file uses, is not proved' in e[2] for e in r.errors)), r.errors


@pytest.mark.parametrize('by', ['simp()', 'simp(copy_del_l)', 'simp(+nodefs , copy_del_l)'])
@pytest.mark.parametrize('said, why', [('rewrite one_def : n.0\n  = n.1 by refl', 'one_def, which this file uses, is not proved'), ('rule one_def : n.0 = n.1', 'rule one_def is false')])
def test_simp_uses_rules_that_it_does_not_name(tmp_path, said, why, by):
    """Without +nodefs, `simp` takes each rule whose name ends in _def, also if it is no definition."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'lib' / 'wrong.chyp').write_text(f'import lib.laws\n{said}\n')
    (tmp_path / 'a.chyp').write_text(f'import lib.laws\nimport lib.wrong\nrewrite zero_is_one : n.0\n  = n.1 by {by}\n')
    r = check_file(str(tmp_path / 'a.chyp'))
    assert not r.ok and any(why in e[2] for e in r.errors), r.errors


@pytest.mark.parametrize('more', ['\n  rewrite b : n.1\n  = n.1 by refl', '  def other = n.1', '  rule other : n.1 = n.1', '\n let other = n.1', '  lemma b : n.1 = n.1 proof apply refl() qed'])
@pytest.mark.parametrize('compared', [False, True])
def test_two_statements_that_are_not_apart(tmp_path, monkeypatch, more, compared):
    """The steps of imported proofs are left out at first, and what was left of two statements together was `rewrite a : n.0 = n.1`. Now such a text is read whole, and
    if it is not, the proof has to say the same as what was read without its steps."""
    if compared:
        monkeypatch.setattr(loader, 'ANOTHER', re.compile('^.'))
        monkeypatch.setattr(loader, 'trees', {})
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'lib' / 'two.chyp').write_text(f'import lib.laws\nrewrite a : n.0\n  = n.0 by refl{more}\n')
    (tmp_path / 'a.chyp').write_text('import lib.laws\nimport lib.two\nrewrite zero_is_one : n.0\n  = n.1 by a\n')
    assert not check_file(str(tmp_path / 'a.chyp')).ok


@pytest.mark.parametrize('said', ['rewrite a : n.0\n  = n.1 by a\n  = n.1 by refl', 'rewrite a : n.0\n  = n.1 by b\n  = n.1 by refl\nrewrite b : n.0\n  = n.1 by a\n  = n.1 by refl',
                                  'rewrite a : n.0\n  = n.1 by b\n  = n.1 by refl\nrule b : n.0 = n.1', 'rewrite a_def : n.0\n  = n.1 by simp()\n  = n.1 by refl'])
def test_no_theorem_proves_itself(tmp_path, said):
    """The steps of an imported proof are read after all files. They still may only use what comes before them."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'lib' / 'round.chyp').write_text(f'import lib.laws\n{said}\n')
    (tmp_path / 'a.chyp').write_text(f'import lib.laws\nimport lib.round\nrewrite zero_is_one : n.0\n  = n.1 by {"a_def" if "a_def" in said else "a"}\n')
    r = check_file(str(tmp_path / 'a.chyp'))
    assert not r.ok and any('which this file uses, is not proved' in e[2] for e in r.errors), r.errors
