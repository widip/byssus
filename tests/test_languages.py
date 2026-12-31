"""Selinger's graphical languages: what each takes, what is the same in it, and that this is true."""
import itertools
import os
import random
import shutil
import xml.etree.ElementTree as ET

import pytest

from byssus import languages
from byssus.cli import main
from byssus.kernel.graph import Graph
from byssus.kernel.matcher import find_iso
from byssus.languages import NONE, drawing, is_dot, laws, loops, same
from byssus.loader import load

ROOT = os.path.join(os.path.dirname(__file__), '..')
CATEGORY = os.path.join(ROOT, 'byssus', 'prelude', 'category')


def held(file, language):
    """The rules of one file of lib/category whose two sides are the same drawing in a language. A box that it refuses gives None."""
    path = os.path.join(CATEGORY, file)
    prog = load(path)
    out = {}
    with open(path) as f:
        names = [line.split()[1] for line in f if line.startswith(('rule ', 'rewrite ', 'theorem '))]
    for name in names:
        try:
            out[name] = drawing(prog, name, language)[1].startswith('both')
        except languages.Problem:
            out[name] = None
    return out


def test_each_folder_of_the_library_is_true_in_its_language_and_not_in_the_one_before():
    assert set(held('symmetric/laws.chyp', 'symmetric').values()) == {True}
    assert set(held('products/comonoid.chyp', 'symmetric').values()) == {False}
    assert set(held('products/comonoid.chyp', 'center').values()) == {True}
    assert set(held('products/functions.chyp', 'center').values()) == {False}
    found = held('products/functions.chyp', 'products')
    assert {n for n, ok in found.items() if not ok} == {'copy_run'} and found['copy_run'] is None      # a program may never end
    assert set(held('products/functions.chyp', 'computer').values()) == {True}
    # what cons, fst and snd do is no matter of drawing
    assert set(held('products/pair.chyp', 'computer').values()) == {False}


# --- `same`, against meanings that do not know about it

BOXES = {'f': (1, 1), 'g': (2, 1), 'h': (1, 2), 'k': (0, 1), 'copy': (1, 2), 'del': (1, 0)}


def diagram_of(boxes, wires=2, outputs=2, seed=0):
    """Any diagram with these boxes, in this order, and wires taken at random."""
    pick = random.Random(seed)
    g = Graph()
    free = [g.add_vertex() for _ in range(wires)]
    g.set_inputs(list(free))
    for b in boxes:
        m, n = BOXES[b]
        if len(free) < m:
            continue
        s = [free.pop(pick.randrange(len(free))) for _ in range(m)]
        t = [g.add_vertex() for _ in range(n)]
        g.add_edge(s, t, b)
        free += t
    pick.shuffle(free)
    while len(free) > outputs:
        g.add_edge([free.pop()], [], 'del')
    if len(free) < outputs:
        return None
    g.set_outputs(free)
    return g


def meaning(g, boxes, size=2):
    """The relation between inputs and outputs, when each box is a relation on `size` values: a symmetric monoidal category where wires can be
    copied and erased, and boxes in general can't."""
    out = set()
    vs = list(g.inputs())
    for given in itertools.product(range(size), repeat=len(vs)):
        found = [dict(zip(vs, given))]
        for e in g.edges():                       # made in an order that fits
            s, t, label = g.source(e), g.target(e), str(g.edge_data(e).value)
            new = []
            for at in found:
                values = tuple(at[v] for v in s)
                results = [values * len(t)] if is_dot(g, e) else boxes[label].get(values, ())
                new += [{**at, **dict(zip(t, r))} for r in results]
            found = new
        out |= {(given, tuple(at[v] for v in g.outputs())) for at in found}
    return frozenset(out)


def relations(pick, how_many):
    return {b: {s: pick.sample(list(itertools.product(range(2), repeat=n)), min(how_many(pick), 2 ** n)) for s in itertools.product(range(2), repeat=m)}
            for b, (m, n) in BOXES.items() if b not in ('copy', 'del')}


ALL = frozenset('fghk')
KINDS = {'center': (NONE, lambda p: p.randrange(3)),                         # nothing, one result or two
         'computer': ((ALL, frozenset()), lambda p: p.randrange(2)),         # partial functions: copied, not erased
         'products': ((ALL, ALL), lambda p: 1)}


@pytest.mark.parametrize('language', KINDS)
def test_the_same_drawing_has_one_meaning(language):
    known, how_many = KINDS[language]
    pick = random.Random(3)
    worlds = [relations(pick, how_many) for _ in range(12)]
    alike = 0
    groups = {}
    for i in range(700):
        g = diagram_of(pick.choices(list(BOXES), weights=[2, 1, 1, 1, 4, 2], k=pick.randrange(2, 6)), wires=1, outputs=2, seed=i)
        if g is not None:
            groups.setdefault(tuple(meaning(g, w) for w in worlds), []).append(g)
    means = list(groups)
    for m in means:                               # equal meanings in all worlds: nearly always the same drawing
        alike += sum(same(groups[m][0], g, language, known) for g in groups[m][1:])
    assert alike > 60
    firsts = [groups[m][0] for m in means]
    for g, h in itertools.islice(itertools.combinations(firsts, 2), 4000):
        assert not same(g, h, language, known)    # another meaning is never the same drawing


def tree(g, v):
    """What comes out of a wire, as a term. In a category with products two diagrams are equal when these are."""
    for e in g.edges():
        if v in g.target(e):
            s = tuple(tree(g, w) for w in g.source(e))
            return s[0] if is_dot(g, e) else (str(g.edge_data(e).value), g.target(e).index(v), s)
    return g.inputs().index(v)


def test_products_are_decided_exactly():
    pick, yes, no = random.Random(5), 0, 0
    made = [diagram_of(pick.choices(list(BOXES), weights=[2, 1, 1, 1, 4, 2], k=pick.randrange(1, 5)), wires=1, seed=i) for i in range(160)]
    for g, h in itertools.combinations([g for g in made if g], 2):
        equal = [tree(g, v) for v in g.outputs()] == [tree(h, v) for v in h.outputs()]
        assert same(g, h, 'products', (ALL, ALL)) == equal
        yes, no = yes + equal, no + (not equal)
    assert yes > 50 and no > 50


def test_copy_that_is_not_1_to_2_is_a_box(tmp_path):
    (tmp_path / 'a.chyp').write_text('gen copy : 1 -> 1\nrule r : copy ; copy = copy\n')
    assert not drawing(load(str(tmp_path / 'a.chyp')), 'r', 'center')[1].startswith('both')


def test_a_law_in_the_file_lets_its_box_in(tmp_path):
    text = 'gen copy : 1 -> 2\ngen del : 1 -> 0\ngen mine : 1 -> 1\nlet a = mine ; copy\n'
    (tmp_path / 'a.chyp').write_text(text)
    with pytest.raises(languages.Problem, match='mine can be copied'):
        drawing(load(str(tmp_path / 'a.chyp')), 'a', 'products')
    (tmp_path / 'b.chyp').write_text(text + 'rule c : mine ; copy = copy ; mine * mine\n')
    with pytest.raises(languages.Problem, match='mine can be erased'):
        drawing(load(str(tmp_path / 'b.chyp')), 'a', 'products')
    (tmp_path / 'c.chyp').write_text(text + 'rule c : copy ; mine * mine = mine ; copy\nrule d : mine ; del = del\n')
    prog = load(str(tmp_path / 'c.chyp'))
    assert 'mine' in laws(prog)[0] & laws(prog)[1]
    drawing(prog, 'a', 'products')
    (tmp_path / 'd.chyp').write_text(text + 'gen other : 1 -> 1\nrule c : mine ; copy = copy ; mine * other\nrule d : mine ; del = other ; del\n')
    assert 'mine' not in laws(load(str(tmp_path / 'd.chyp')))[0] | laws(load(str(tmp_path / 'd.chyp')))[1]


def test_a_false_law_does_not_help(tmp_path):
    shutil.copytree(os.path.join(CATEGORY, '..'), tmp_path / 'lib')
    (tmp_path / 'a.chyp').write_text('import lib.run\ngen forever : 1 -> 1\ndef forever = forever\nrule d : forever ; del = del\nrule e : run ; del = del * del\n')
    prog = load(str(tmp_path / 'a.chyp'))
    assert not {'forever', 'run'} & laws(prog)[1]
    assert not drawing(prog, 'e', 'computer')[1].startswith('both') and not drawing(prog, 'd', 'computer')[1].startswith('both')


# --- loops

def test_a_loop_of_the_library():
    g, back = loops(load(os.path.join(CATEGORY, 'traced', 'turned.chyp')), 'turn')
    want = Graph()
    again, start, at, more, leave, a, b = (want.add_vertex() for _ in range(7))
    want.add_edge([again, start], [at], 'merge')
    want.add_edge([at], [more, leave], 'turn')
    want.add_edge([more], [a], 'turn.more')
    want.add_edge([leave], [b], 'turn.leave')
    want.set_inputs([again, start])
    want.set_outputs([a, b])
    turned = want.copy()
    turned.edge_data(0).s.reverse()
    assert back == 1 and (find_iso(g, want) or find_iso(g, turned))


def test_loops_inside_loops_and_no_loop(tmp_path):
    shutil.copytree(os.path.join(CATEGORY, '..'), tmp_path / 'lib')
    (tmp_path / 'a.chyp').write_text('''import lib.run
gen quote.in : 0 -> 1
gen quote.next : 0 -> 1
gen quote.end : 0 -> 1
gen quote.work : 0 -> 1
gen out : 1 -> 1
gen in : 1 -> 1
gen next : 1 -> 1
gen work : 1 -> 1
gen end : 1 -> 1
gen flat : 1 -> 1
def out = copy ; (fst * quote.in * quote.end ; ite) * id ; run
def in = copy ; (snd * quote.work * quote.next ; ite) * id ; run
def work = snd ; in
def next = fst ; out
def end = snd
def flat = fst ; end
''')
    prog = load(str(tmp_path / 'a.chyp'))
    g, back = loops(prog, 'out')
    assert back == 2 and len(g.inputs()) == 3 and len(g.outputs()) == 3
    ET.fromstring(drawing(prog, 'out', 'loops')[0])
    for name in 'flat', 'end':
        with pytest.raises(languages.Problem, match='no loop'):
            loops(prog, name)


def test_arrows_are_for_loops_only():
    turned = drawing(load(os.path.join(CATEGORY, 'traced', 'turned.chyp')), 'turn', 'loops')[0]
    power = load(os.path.join(ROOT, 'examples', 'basics', 'power.chyp'))
    assert turned.count('class="m"') >= 4
    assert not any('class="m"' in drawing(power, 'power.step', language)[0] for language in ('symmetric', 'center', 'computer'))


def test_command(tmp_path, capsys):
    out = tmp_path / 'x.svg'
    power = os.path.join(ROOT, 'examples', 'basics', 'power.chyp')
    for language, dots in ('symmetric', 0), ('center', 1), ('computer', 1 + 6):     # copy, and the bead of what always ends
        assert main(['draw', power, 'power.step', '--in', language, '-o', str(out)]) == 0
        assert out.read_text().count('<circle') == dots
        ET.parse(out)
    assert main(['draw', power, 'power.step', '--in', 'products', '-o', str(out)]) == 1        # it has run
    assert 'run can be erased' in capsys.readouterr().err
    assert main(['draw', power, 'nothing', '--in', 'center', '-o', str(out)]) == 1
