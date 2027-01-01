"""reading.py: files are read as Chyp's own parser reads them, in both languages."""
import os
import re
from pathlib import Path
from random import Random

import pytest

from byssus import check, checking, proving, reading
from byssus.backed import as_list, backend, items
from byssus.check import check_file
from byssus.coding import has_a_meaning
from byssus.kernel.parts import RewritePart
from byssus.loader import PRIMS, ProgramState, check_proofs, load, parse_file, taken
from byssus.runtime import deeply
from byssus.specialize import PRELUDE

EXAMPLES = Path(__file__).resolve().parent.parent / 'examples'


@pytest.fixture(autouse=True)
def compared():
    with backend('both'):
        yield


def chars(text):
    return as_list(text.encode())


def text(characters):
    return bytes(items(characters)).decode()


def gathered(path):
    """The files that `read` wants, and where they are."""
    st, order, where, out = ProgramState(str(path)), [os.path.realpath(path)], {os.path.realpath(path): str(path)}, []
    for file in order:                           # it grows
        own = Path(where[file]).read_text()
        for name in (found := [st.module_path(text(n)) for n in items(reading.imported(chars(own)))]):
            if os.path.exists(name) and os.path.realpath(name) not in where:
                where[os.path.realpath(name)] = name
                order.append(os.path.realpath(name))
        out.append((chars(own), as_list(order.index(os.path.realpath(n)) + 1 if os.path.exists(n) else 0 for n in found)))
    return as_list(out), order


def read(path):
    files, order = gathered(path)
    mistake, (entries, (names, words)) = deeply(lambda: reading.read(files))
    if mistake:
        why, (line, (file, word)) = mistake
        mistake = why, line, os.path.basename(order[file - 1]), text(items(words)[word - 1]) if word else ''
    return mistake, entries, [(text(n), items(lines)) for n, (_, lines) in items(names)], [text(w) for w in items(words)]


def in_words(d, words):
    return d if isinstance(d, str) else (d[0], (as_list((n, (words[label - 1], ends)) for n, (label, ends) in items(d[1][0])), d[1][1]))


def alike(a, b):
    return a == b if isinstance(a, str) or isinstance(b, str) else bool(proving.same(a, b))


def earlier(how, own):
    """A rule that is not there yet is 0 here, and keeps its number in what `said` makes. Both don't hold."""
    def one(r):
        return (r[0] if r[0] < own else 0, r[1])
    if how[0] == 'rule':
        return 'rule', one(how[1])
    return ('simp', how[1][0], [one(r) for r in items(how[1][1][0]) if r[0] != own], [one(r) for r in items(how[1][1][1])]) if how[0] == 'simp' else how


def assert_the_same(path):
    """Chyp takes this file, and what we read is what Chyp's parser made of it."""
    st = parse_file(str(path))
    mistake, entries, names, words = read(path)
    assert not st.errors and not mistake
    want, wanted_names = checking.said(st)
    assert names == wanted_names
    for own, ((kind, (left, (right, steps))), (kind2, (left2, (right2, steps2)))) in enumerate(zip(items(entries), items(want)), 1):
        assert kind == kind2 and alike(in_words(left, words), left2) and alike(in_words(right, words), right2), names[own - 1]
        assert len(items(steps)) == len(items(steps2))
        for (side, (how, to)), (side2, (how2, to2)) in zip(items(steps), items(steps2)):
            assert side == side2 and earlier(how, own) == earlier(how2, own) and alike(in_words(to, words), to2), names[own - 1]
    return st, entries, names


FILES = [*sorted((EXAMPLES / 'basics').glob('*.chyp')), Path(PRELUDE) / 'laws.chyp', Path(PRELUDE) / 'recursion.chyp', Path(PRELUDE) / 'category' / 'products' / 'pair.chyp']


@pytest.mark.parametrize('path', [f for f in FILES if f.exists()], ids=lambda f: f.stem)
def test_shipped_files(path):
    st, entries, names = assert_the_same(path)
    ours = {names[n - 1][0]: not step for n, step in items(deeply(lambda: checking.checked(entries)))}
    assert ours == {r.name: r.ok for r in check_proofs(st)}


HEAD = '''# a file with everything that there is
gen f : 1 -> 1
gen g : 1 -> 1   # one more
gen m : 2 -> 1 "ff00FF"
gen d : 1 -> 2 "ff0000" "0a0b0c"
gen a : 0 -> 1
gen b : 0 -> 1
gen e : 1 -> 0
gen f : 1 -> 1
let fg = f ; g
rule f_g : f = g
rule f_id : f == id
rule ff : f;f = f
rule a_b : a = b
rule swap : f * g = g * f
def h = fg ; g "00ff00"
gen h.2_x : 1 -> 1
def h.2_x = (f)
rewrite r1 : f ; f
  = f by ff
  = g by rule(f_g)
  = g by simp(-f_id, f_g, +nodefs, h_def)
  == id by simp( f_g , +nobound)
theorem t1 : (f * g) ; m = (g * f) ; m
proof
  rewrite LHS
    = g * f ; m by swap
  rewrite RHS = LHS by -swap = RHS
    = LHS by later = LHS by other(f_g)
qed
rewrite later : f = f by later = f by refl
lemma t2 : m * id * id ; sw[2, 0, 1] ; id * m = id0 * sw * sw ; sw[0,3,1,2] ; m * m
proposition t3 : a ; e = b ; e proof rewrite LHS = b ; e by simp() qed
rewrite nothing : a
show r1
gen rule : 0 -> 0
def by = rule * id0
'''


def written(tmp_path, body):
    path = tmp_path / 'p.chyp'
    path.write_text(body)
    if not (tmp_path / 'lib').exists():
        (tmp_path / 'lib').symlink_to(PRELUDE)
    return path


def test_everything_there_is(tmp_path):
    _, entries, names = assert_the_same(written(tmp_path, HEAD))
    assert [n for n, _ in names][:4] == ['refl', 'f_g', 'f_id', 'ff'] and names[-1] == ('nothing', [])
    assert dict(names)['r1'] == [20, 21, 22, 23]


@pytest.mark.parametrize('more, why, line, word', [
    ('def k = f ; m', 'ends', 1, ''), ('rule k : f = m', 'ends', 1, 'k'), ('theorem k : f = m', 'ends', 1, 'k'), ('rewrite k : f = f by ff = m by ff', 'ends', 1, 'k'),
    ('gen f : 2 -> 1', 'ends', 1, 'f'), ('def f = m', 'ends', 1, 'f'), ('\ndef k = z', 'unknown', 2, 'z'), ('show z', 'unknown', 1, 'z'), ('show t1', 'unknown', 1, 't1'),
    ('rule f_g : f = f', 'twice', 1, 'f_g'), ('let f = g', 'twice', 1, 'f'), ('def h = f', 'twice', 1, 'h'), ('rewrite f_g : f = f by ff', 'twice', 1, 'f_g'),
    ('def k = f ;', 'unexpected', 0, ''), ('def k = (f ; f', 'unexpected', 0, ''), ('def k = f ; * f', 'unexpected', 1, ''), ('def k = 1', 'unexpected', 1, ''),
    ('def k f', 'unexpected', 1, 'f'), ('def k == f', 'unexpected', 1, ''), ('def 1 = f', 'unexpected', 1, ''), ('def k = f f', 'unexpected', 1, 'f'), ('f', 'unexpected', 1, 'f'),
    ('gen k : 1', 'unexpected', 0, ''), ('gen k : 1, 1 -> 1', 'unexpected', 1, 'k'), ('gen k : 1 -> 1, 1', 'unexpected', 1, 'k'), ('gen k : 1 -> 1 "ff00f"', 'unexpected', 1, ''), ('gen k : 1 -> 1 "ff00f0', 'unexpected', 1, ''),
    ('gen k : 1 -> 1 "ff00f0" "ff00f0" "ff00f0"', 'unexpected', 1, ''), ('gen k : 1 -> 1 "ff00fg"', 'unexpected', 1, ''),
    ('rewrite k : f = f by', 'unexpected', 0, ''), ('rewrite k : f = f by simp(', 'unexpected', 0, ''), ('rewrite k : f = f by simp(ff,)', 'unexpected', 1, ''),
    ('rewrite k : f = LHS by ff', 'unknown', 1, 'LHS'), ('theorem k : f = f proof rewrite f = f qed', 'unexpected', 1, 'f'), ('theorem k : f = f proof', 'unexpected', 0, ''),
    ('def k = f % f', 'unexpected', 1, ''), ('def k = sw[1, 0', 'unexpected', 0, ''), ('import 5', 'unexpected', 1, ''), ('import lib.nowhere', 'file', 1, 'lib.nowhere')])
def test_what_both_refuse(tmp_path, more, why, line, word):
    path = written(tmp_path, HEAD + more + '\n')
    assert parse_file(str(path)).errors
    assert read(path)[0] == (why, line + HEAD.count('\n') if line else 0, 'p.chyp', word)


@pytest.mark.parametrize('more, why', [
    ('gen k : u * u -> u', 'unsupported'), ('gen k : 1 * 1 -> 1', 'unexpected'), ('def k = id[u]', 'unsupported'), ('def k = rd[1 to 1]', 'unsupported'), ('def k = sw[2][1, 0]', 'unsupported'),
    ('rule k : f <= g', 'unsupported'), ('rewrite -k : f = f by ff', 'unsupported'), ('import lib.list as l', 'unsupported'), ('import lib.list (k = f)', 'unsupported'),
    ('theorem k : f = f proof apply simp() qed', 'unsupported'), ('rewrite k : f = ? by ff', 'hole'), ('def k = sw[1, 1]', 'order'), ('def k = sw[0, 2]', 'order')])
def test_what_only_we_refuse(tmp_path, more, why):
    assert read(written(tmp_path, HEAD + more))[0][0] == why


def test_imports(tmp_path):
    """Each file is read once, theorems of other files can't be used, and their proofs are passed over."""
    (tmp_path / 'one.chyp').write_text('import two\nimport p\nrewrite w : f = g by f_g\ntheorem t : f = g proof apply simp(f_g) qed\nrewrite nothing : f\n')
    (tmp_path / 'two.chyp').write_text('gen f : 1 -> 1\ngen g : 1 -> 1\nrule f_g : f = g\n')
    path = written(tmp_path, 'import one\nimport two\nrewrite x : g = f by -w\nrewrite y : f = g by simp(w)\n')
    _, entries, names = assert_the_same(path)
    assert [(n, e[0]) for (n, _), e in zip(names, items(entries))] == [('refl', 'given'), ('f_g', 'given'), ('w', 'given'), ('t', 'other'), ('x', 'rewrite'), ('y', 'rewrite')]
    assert items(checking.checked(entries)) == [(5, 0), (6, 0)]
    (tmp_path / 'two.chyp').write_text('gen f : 1 -> 1\n\ngen g : 1 -> z\n')
    assert read(path)[0] == ('unsupported', 3, 'two.chyp', 'z')


CHANGES = ['f', 'id0', 'sw', '(', ')', '*', ';', ':', '=', '==', 'by', 'rule', 'rewrite', '-', 'qed', 'proof', 'LHS', 'simp', '+nodefs', ',', '[', ']', '0', '2', '->', 'gen', 'def',
           'refl', 'h_def', '\n', '# x\n', 'show', 'm', 'a', '"', 'f_g', 'sw[1,0]', 'lemma', '_', '$']


def test_changed_files(tmp_path):
    """What Chyp refuses, we refuse, and what we take, both read alike."""
    random, taken = Random(1), 0
    for _ in range(400):
        words = re.findall(r'#[^\n]*|\w[\w.]*|\s+|\W', HEAD)
        i = random.randrange(len(words))
        words[i:i + random.choice([0, 1])] = random.choice([[], [' ', random.choice(CHANGES), ' '], [random.choice(CHANGES)]])
        path = written(tmp_path, ''.join(words))
        if not read(path)[0]:
            taken += 1
            assert_the_same(path)
    assert 50 < taken < 350


# ---------- does the file with the proofs speak about the program?
def unsaid(program):
    """What we find missing, and what `byssus check` does."""
    proof = Path(str(program).removesuffix('.chyp') + '_proof.chyp')
    (wrong, theirs), (wrong2, own) = [deeply(lambda: reading.read(gathered(p)[0])) for p in (proof, program)]
    assert not wrong and not wrong2
    found = deeply(lambda: reading.unsaid(theirs, checking.checked(theirs[0]), own))
    rep = check_file(str(proof))
    lacking = {m[1]: 'missing' for _, _, e in rep.errors if (m := re.match(r'no proved theorem (\S+) for', e))}
    lacking |= {m[1]: 'different' for _, _, e in rep.errors if (m := re.match(r'theorem (\S+) does not state', e))}
    return {text(n): why for n, why in items(found)}, lacking


def test_the_examples_say_what_they_prove():
    programs = [p for p in sorted((EXAMPLES / 'basics').glob('*.chyp')) if p.with_name(p.stem + '_proof.chyp').exists()]
    assert len(programs) > 3
    for p in programs:
        assert unsaid(p) == ({}, {})


PROOF = """gen f : 1 -> 1
gen g : 1 -> 1
gen new : 1 -> 1
gen two : 1 -> 1
rule new_spec : new = f
rule two_spec : two = f ; f
rule f_g : f = g
theorem new_def : new = g proof rewrite LHS = f by new_spec = g by f_g qed
rewrite two_def : two = f ; f by two_spec = g ; f by f_g
"""
PROGRAM = """gen g : 1 -> 1
gen f : 1 -> 1
def new = g
def two = g ; f
"""


@pytest.mark.parametrize('proof, program, want', [
    ((), (), {}),
    ((), ('def new = g', 'def new = f'), {'new_def': 'different'}),
    ((), ('g ; f', 'f ; g'), {'two_def': 'different'}),
    ((), ('def two', 'def three'), {'three_def': 'missing'}),
    (('= g by f_g qed', '= g by new_spec qed'), (), {'new_def': 'missing'}),
    (('two = f ; f by two_spec = g', 'two = g'), (), {'two_def': 'missing'}),
    (('rewrite two_def :', 'rewrite other :'), (), {'two_def': 'missing'}),
    (('theorem new_def : new = g proof rewrite LHS = f by new_spec = g by f_g qed', 'rule new_def : new = g'), (), {'new_def': 'missing'}),
    (('theorem new_def : new = g', 'theorem new_def : f = g'), (), {'new_def': 'missing'}),
    (('new = g proof rewrite LHS = f by new_spec =', 'f = g proof rewrite LHS ='), (), {'new_def': 'different'}),
    (('gen new : 1 -> 1\n', 'def new = g\n'), (), None),
    (('gen g : 1 -> 1\n', 'gen g : 1 -> 1\ndef three = g ; g\n'), ('def two', 'def three = g ; g\ndef two'), {}),
    (('gen g : 1 -> 1\n', 'gen g : 1 -> 1\ndef three = g ; f\n'), ('def two', 'def three = g ; g\ndef two'), {'three_def': 'different'})])
def test_what_a_proof_leaves_out(tmp_path, proof, program, want):
    """`check` calls a definition that says something else there `missing`."""
    written(tmp_path, '')
    (tmp_path / 'p_proof.chyp').write_text(PROOF.replace(*proof) if proof else PROOF)
    (tmp_path / 'p.chyp').write_text(PROGRAM.replace(*program) if program else PROGRAM)
    assert not proof or PROOF.replace(*proof) != PROOF
    if want is None:                             # defined and proved: one name for two things
        assert deeply(lambda: reading.read(gathered(tmp_path / 'p_proof.chyp')[0]))[0][0] == 'twice'
        return
    ours, checks = unsaid(tmp_path / 'p.chyp')
    assert ours == want and ours.keys() == checks.keys()


def test_definitions_of_imported_files_need_no_theorem(tmp_path):
    (tmp_path / 'q.chyp').write_text('gen f : 1 -> 1\ndef q = f\n')
    written(tmp_path, 'import q\ndef two = q ; f\n')
    (tmp_path / 'p_proof.chyp').write_text('import q\ngen two : 1 -> 1\nrule s : two = q ; f\nrewrite two_def : two = q ; f by s\n')
    assert unsaid(tmp_path / 'p.chyp') == ({}, {})


# ---------- the rules that a file only states
def sorted_rules(path):
    """What we say of the rules that this file states: {name: (what, words)}, those that proofs rest on and that were only tried, and all that proofs name."""
    wrong, got = deeply(lambda: reading.read(gathered(path)[0]))
    assert not wrong
    names, words = [text(n) for n, _ in items(got[1][0])], [text(w) for w in items(got[1][1])]
    rules = items(deeply(lambda: reading.stated(got)))
    found = {names[n - 1]: (what, [words[w - 1] for w in items(l[0] if what in ('other', 'apart') else l)]) for n, (what, l) in rules}
    return found, {names[n - 1] for n, (what, l) in rules if what in ('other', 'apart') and l[1][0]}, {names[n - 1] for n, _ in items(reading.relied(got))}


def gone(rule):
    """The boxes that one side runs and erases, and that the other one doesn't run."""
    ids, out = {}, set()
    opened = [check.opened(g, set(check.labels(g)) - {'del'}) for g in (rule.lhs, rule.rhs)]
    sides = [(g, check.worked_out(o, ids), o) for g, o in zip((rule.lhs, rule.rhs), opened)]
    for (g, mine, o), (_, others, _) in zip(sides, sides[::-1]):
        there = set(others.values())
        for e in check.only(o, [v for v in o.outputs()[len(g.outputs()):] if mine[v] not in there]).edges():
            if str(o.edge_data(e).value) != 'copy' and not any(mine[v] in there for v in o.target(e)):
                out.add(str(o.edge_data(e).value))
    return out


def reached(prog, rule):
    """The boxes of a rule, and those of their definitions."""
    seen, todo = set(), check.labels(rule.lhs) + check.labels(rule.rhs)
    while todo:
        if (l := todo.pop()) not in seen:
            seen.add(l)
            todo += check.labels(prog.defs[l]) if l in prog.defs else []
    return {'run' if l == 'checked' else l for l in seen}


def assert_sorted_as_check_does(path):
    prog = load(str(path))
    assert not prog.state.errors
    st = prog.state
    found, rests, relied = sorted_rules(path)
    assert set(found) == {n for n in st.stated if st.where[n][0] == str(path)}
    earlier = set()
    for name in st.stated:
        rule = st.rules[name]
        new = None if check.by_form(rule) else check.introduces(rule, prog, earlier)
        earlier |= {new} - {None}
        if name not in found:
            continue
        what, words = found[name]
        erased = check.erases(rule)
        assert (what == 'erases') == (erased is not None), name
        if erased is not None:
            assert sorted(words) == sorted(l for l in check.labels(erased) if l != 'del')
        else:
            assert (what in ('copies', 'runs')) == check.by_form(rule), name
            assert what not in ('other', 'apart') or not (set(words) ^ gone(rule)), name
            assert what != 'apart' or 'run' in reached(prog, rule), name
        assert not new or what == 'new' and words[0] == new, name       # whether the box is a basic one is for whoever asks
    steps = [p for p in st.parts if isinstance(p, RewritePart)]
    named = {n for p in steps for n in taken(st, p)} | {
        n for p in steps if p.tactic == 'simp' and '+nodefs' not in p.tactic_args for n in st.rules if n.endswith('_def') and st.rule_sequence[n] < p.sequence}
    assert relied == {n for n in named if n in st.rule_sequence}
    assert rests == {n for n in named if found.get(n, ' ')[0] in ('other', 'apart') and st.rules[n].lhs.inputs() and not check.chooses(st.rules[n])}
    return found


@pytest.mark.parametrize('path', [f for f in FILES if f.exists()], ids=lambda f: f.stem)
def test_what_the_rules_of_shipped_files_are(path):
    assert_sorted_as_check_does(path)


def test_what_a_rule_is(tmp_path):
    path = written(tmp_path, """import lib.run
gen f : 1 -> 1
gen f2 : 2 -> 1
gen f3 : 3 -> 1
gen c : 0 -> 1
gen quote.f : 0 -> 1
gen quote.f2 : 0 -> 1
gen quote.f3 : 0 -> 1
gen quote.g : 0 -> 1
gen new : 2 -> 1
gen again : 1 -> 1
gen turned : 2 -> 1
gen other : 1 -> 1
def h = f ; f
rule copy_f : f ; copy = copy ; f * f
rule copy_f2 : f2 ; copy = copy * copy ; id * sw * id ; f2 * f2
rule copy_f2_wrong : f2 ; copy = copy * copy ; f2 * f2
rule copy_c : c ; copy = c * c
rule copy_f_g : f ; copy = copy ; f * h
rule del_f2 : f2 ; del = del * del
rule del_c : c ; del = id0
rule del_two : f ; f ; del = del
rule del_inside : copy ; f * f ; del * del = del
rule del_only : copy ; del * id ; del = del
rule run_f : quote.f * id ; run = f
rule run_f2 : quote.f2 * cons ; run = f2
rule run_f2_apart : quote.f2 * id ; run = quote.f2 * id ; run
rule run_f3 : quote.f3 * (id * cons ; cons) ; run = f3
rule run_f3_wrong : quote.f3 * (cons * id ; cons) ; run = f3
rule run_g : quote.g * id ; run = f
rule new_is : new = f * f ; f2
rule new_again : new = f2
rule again_is : again = again ; f
rule turned_is : sw ; turned = f2
rule beside_is : other * id = f * f
rule h_is : h = f
rule beside : copy ; (f ; copy ; del * del) * (f * c ; f2) = f
rule on_one_side : copy ; (quote.g * id ; run) * h ; fst * id ; add = h
rule run_h : h = quote.g * id ; run ; fst
def run_it = run
rule on_one_side_2 : run_it = run ; h
rule both_run : copy ; (f ; del) * (h ; f) = copy ; f * h ; copy * f ; del * del * id
""")
    found = assert_sorted_as_check_does(path)
    assert {n: w for n, (w, _) in found.items()} == {
        'copy_f': 'copies', 'copy_f2': 'copies', 'copy_f2_wrong': 'other', 'copy_c': 'copies', 'copy_f_g': 'other', 'del_f2': 'erases', 'del_c': 'erases', 'del_two': 'erases',
        'del_inside': 'erases', 'del_only': 'erases', 'run_f': 'runs', 'run_f2': 'runs', 'run_f2_apart': 'other', 'run_f3': 'runs', 'run_f3_wrong': 'apart', 'run_g': 'apart',
        'new_is': 'new', 'new_again': 'other', 'again_is': 'other', 'turned_is': 'new', 'beside_is': 'other', 'h_is': 'other',
        'beside': 'other', 'both_run': 'other', 'on_one_side': 'apart', 'run_h': 'apart', 'on_one_side_2': 'apart'}
    assert found['h_is'][1] == found['both_run'][1] == []
    assert found['new_is'][1] == ['new', 'f', 'f', 'f2'] and found['run_f2'][1] == ['quote.f2'] and found['del_two'][1] == ['f', 'f']


def test_the_boxes_of_chyp_itself():
    assert sorted(items(reading.basic_names())) == sorted(PRIMS) and all(has_a_meaning(n) for n in PRIMS if n not in ('copy', 'del')) and not has_a_meaning('other')


def test_what_a_rule_is_tried_on():
    """All values for one input, every pair of one of the first ten and any other, both orders, and twice the same."""
    for n, own, programs in ((0, 0, 0), (1, 0, 0), (2, 0, 0), (2, (77, ((5, 6), 0)), 0), (4, (77, 0), 1)):
        made = []
        for one in ('python', 'chyp'):
            with backend(one):
                made.append(deeply(lambda: reading.tries(n, own, programs)))
        assert made[0] == made[1]
        l = [items(x) for x in items(made[0])]
        every = {x[0] for x in l} if n else set()
        assert {len(x) for x in l} == {n} and (n or len(l) == 1)
        assert not programs or ('op', 'stop') in every
        if own and n == 2:
            assert {77, 76, 78, (5, 6)} <= every
        if n == 2:
            pairs = {tuple(x) for x in l}
            assert {(v, v) for v in every} <= pairs and len({a for a in every if all((a, b) in pairs and (b, a) in pairs for b in every)}) >= 9
