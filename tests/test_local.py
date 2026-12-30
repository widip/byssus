"""Steps that stay in one part of a diagram are proved about that part (byssus/local.py)."""
import gc
import random

import pytest

from byssus.check import check_file
from byssus.diagram import term
from byssus.kernel import parser
from byssus.kernel.graph import Graph
from byssus.kernel.matcher import find_iso, match_rule
from byssus.kernel.rewrite import dpo
from byssus.loader import PRIMS, parse_file
from byssus.local import LARGE, moves, outline, shorten

RULES = """gen f : 1 -> 1
gen g : 1 -> 1
gen h : 2 -> 1
gen n.1 : 0 -> 1
rule fg : f = g
rule gg : g ; g = f ; g ; f
rule dup_f : f ; copy = copy ; f * f
rule drop_f : f ; del = del
rule none : id = f ; g
rule turn : sw ; h = h
rule copy_turn : copy ; sw = copy
"""


def prepared(tmp_path):
    head = ''.join(f'gen {b} : {i} -> {o}\n' for b, (i, o) in PRIMS.items() if b in ('copy', 'del')) + RULES
    (tmp_path / 'rules.chyp').write_text(head)
    st = parse_file(str(tmp_path / 'rules.chyp'))
    assert not st.errors
    return head, st


def rule_of(st):
    def get(name):
        rule = st.rules.get(name.lstrip('-'))
        return rule.converse() if rule is not None and name[0] == '-' else rule
    return get


def walk(st, rng, count):
    """Many small steps in a wide diagram, mostly near each other."""
    row = ' ; '.join(['f * g * f * g'] * 3 + ['h * h'] + ['copy * copy'] + ['id * h * id', 'f * g * f', 'copy * id * id'] * 3 + ['f * f * g * f'])
    g = start = st.transform(parser.GRAMMAR.parse(f'let x = {row}').children[0].children[1]).copy()
    names = [n for r in ('fg', 'gg', 'dup_f', 'drop_f', 'none', 'turn', 'copy_turn') for n in (r, '-' + r)]
    steps = []
    while len(steps) < count:
        name = rng.choice(names)
        rule = rule_of(st)(name)
        found = [m for _, m in zip(range(4), match_rule(rule, g))]
        if not found or name in ('none', '-fg') and rng.random() < .6:
            continue
        g = next(iter(dpo(rule, rng.choice(found)))).codomain.copy()
        steps.append((g, name))
    return start, steps


@pytest.mark.parametrize('seed', range(6))
def test_the_shorter_proof_is_one(tmp_path, seed):
    head, st = prepared(tmp_path)
    start, steps = walk(st, random.Random(seed), 60)
    count = iter(range(1000))
    short, lemmas = shorten(start, steps, rule_of(st), lambda: f'part_{next(count)}')
    assert start.num_edges() >= LARGE and lemmas and len(short) < len(steps)
    assert find_iso(short[-1][0], steps[-1][0])
    path = tmp_path / 'short.chyp'
    path.write_text('\n'.join([head, *(t for _, _, t in lemmas), f'rewrite whole :\n  {term(start)}' + ''.join(f'\n  = {term(h)} by {r}' for h, r in short), '']))
    r = check_file(str(path))
    bad = [p for p in r.proofs if not p.ok]
    assert not bad and len(r.proofs) == len(lemmas) + 1, bad[:1]
    # what a lemma is said to state is what its proof says
    after = parse_file(str(path))
    for name, rule, _ in lemmas:
        assert find_iso(after.rules[name].lhs, rule.lhs) and find_iso(after.rules[name].rhs, rule.rhs)


def test_a_wrong_step_is_not_hidden(tmp_path):
    """A step that its rule does not give stays in the proof, where the checker finds it."""
    head, st = prepared(tmp_path)
    start, steps = walk(st, random.Random(1), 30)
    k = next(i for i, (_, r) in enumerate(steps) if i > 5 and r != 'turn')
    steps[k] = steps[k][0], 'turn'
    assert moves(start, steps, rule_of(st))[k] is None
    count = iter(range(1000))
    short, lemmas = shorten(start, steps, rule_of(st), lambda: f'part_{next(count)}')
    path = tmp_path / 'wrong.chyp'
    path.write_text('\n'.join([head, *(t for _, _, t in lemmas), f'rewrite whole :\n  {term(start)}' + ''.join(f'\n  = {term(h)} by {r}' for h, r in short), '']))
    assert not check_file(str(path)).ok


def test_small_diagrams_stay_as_they_are(tmp_path):
    _, st = prepared(tmp_path)
    g = st.graphs['f'].copy()
    steps = [(st.graphs['g'].copy(), 'fg'), (g, '-fg')] * 10
    assert shorten(g, steps, rule_of(st), lambda: 'x') == (steps, [])


def test_same_outline_is_not_enough():
    """Two copies of one constant can be mixed up. Then the outline is the same, and the steps are compared once more."""
    def both(mixed):
        g = Graph()
        ends = []
        for _ in range(2):
            v, a, b = (g.add_vertex() for _ in range(3))
            g.add_edge([], [v], 'n.1')
            g.add_edge([v], [a, b], 'copy')
            ends.append([a, b])
        (a, b), (c, d) = ends
        outs = [g.add_vertex() for _ in range(2)]
        g.add_edge([a, d if mixed else b], [outs[0]], 'h')
        g.add_edge([c, b if mixed else d], [outs[1]], 'h')
        g.set_outputs(outs)
        return g
    one, two = both(False), both(True)
    assert outline(one) == outline(two) and not find_iso(one, two)


def test_reading_leaves_the_collector_alone(tmp_path):
    old = gc.get_threshold()
    prepared(tmp_path)
    (tmp_path / 'bad.chyp').write_text('gen f : 1 ->')
    assert parse_file(str(tmp_path / 'bad.chyp')).errors
    assert gc.get_threshold() == old


def test_merging_keeps_the_ends():
    """The kernel only writes the ends of a diagram again when they change."""
    g = Graph()
    a, b, c, d = (g.add_vertex() for _ in range(4))
    g.add_edge([a], [b], 'f')
    g.add_edge([c], [d], 'g')
    g.set_inputs([a, c])
    g.set_outputs([b, d])
    g.merge_vertices(b, c)
    assert g.inputs() == [a, b] and g.outputs() == [b, d] and c not in g.vdata
    assert g.vdata[b].in_indices == {1} and g.vdata[b].out_indices == {0}
    g.remove_vertex(d)
    assert g.outputs() == [b] and g.edge_data(1).t == []
