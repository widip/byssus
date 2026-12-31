"""The steps of a proof in an imported file are read only when somebody asks for them."""
import os

import pytest
from byssus import loader
from byssus.check import check_file
from byssus.diagram import term

GOOD = '''import lib.laws

rewrite two : copy ; add * del ; id
  = copy ; add * del by refl   # a = in a comment
  = copy ; add * del
      by refl
rewrite there : sub ; copy
  = copy * copy ; id * sw * id ; sub * sub by copy_sub
  = sub ; copy by -copy_sub
  = copy * copy ; id * sw * id ; sub * sub by copy_sub
'''
USES = '''import lib.facts
rewrite mine : sub ; copy = copy * copy ; id * sw * id ; sub * sub by there
'''


def program(folder, facts, uses=USES):
    from byssus.files import add_prelude
    add_prelude(str(folder), 'laws')
    (folder / 'lib' / 'facts.chyp').write_text(facts)
    (folder / 'uses.chyp').write_text(uses)
    return str(folder / 'uses.chyp')


def test_nothing_is_lost():
    path = os.path.join(os.path.dirname(loader.__file__), 'prelude', 'x86', 'optimize.chyp')
    st = loader.load(path).state
    names = list(st.left_out)
    assert len(names) > 300 and not st.errors
    before = {n: (term(r.lhs), term(r.rhs)) for n, r in st.rules.items()}
    for n in names:
        steps = [p for p in st.steps_of(n) if p.name == n]
        assert len(steps) > 1
        assert (term(steps[0].lhs), term(steps[-1].rhs)) == before[n]
        assert all(term(a.rhs) == term(b.lhs) for a, b in zip(steps, steps[1:]))
    assert not st.errors and not st.left_out and before == {n: (term(r.lhs), term(r.rhs)) for n, r in st.rules.items()}


def test_a_proof_that_is_used_is_checked(tmp_path):
    facts = GOOD.replace('copy ; add * del ; id', 'copy * id ; id * add').replace('copy ; add * del', 'copy * id ; id * add')
    path = program(tmp_path, facts)
    assert not check_file(path).errors


@pytest.mark.parametrize('old, new', [('= sub ; copy by -copy_sub', '= sub ; copy by copy_lt'), ('= sub ; copy by -copy_sub', '= sub ; nothing by -copy_sub'),
                                      ('  = sub ; copy by -copy_sub', '  = add ; copy by -copy_sub'), ('= sub ; copy by -copy_sub', '= sub ; ; copy by -copy_sub')])
def test_a_wrong_step_is_found(tmp_path, old, new):
    facts = GOOD[GOOD.index('rewrite there'):]
    assert old in facts
    rep = check_file(program(tmp_path, 'import lib.laws\n' + facts.replace(old, new)))
    assert rep.errors, 'a step in the middle of an imported proof does not hold'


def test_a_theorem_in_the_same_program(tmp_path):
    """`theorem ... proof ... qed` next to imports whose steps were left out"""
    more = USES + 'theorem also : sub ; copy = copy * copy ; id * sw * id ; sub * sub\nproof\napply rule(there)\nqed\n'
    rep = check_file(program(tmp_path, GOOD[GOOD.index('rewrite there'):].join(['import lib.laws\n', '']), more))
    assert not rep.errors and all(p.ok for p in rep.proofs) and len(rep.proofs) == 2


def test_what_is_left_out_takes_no_more_room_than_the_file():
    """Each proof was kept with as many blanks in front as there is text before it: a file of 2 MB with 500 proofs took 500 MB."""
    text = ''.join(f'rewrite same{i} :\n  add\n  = add by simp()\n  = add by simp()\n\n' for i in range(50))
    left = loader.without_proofs(text)[1]
    assert len(left) == 50 and sum(len(p.text) for p in left.values()) <= len(text)
    for name, p in left.items():
        assert len(p.whole()) == p.before + len(p.text) and p.whole().index('rewrite') == text.index(f'rewrite {name} ')
        assert p.whole()[:p.before].count('\n') == text[:p.before].count('\n')
