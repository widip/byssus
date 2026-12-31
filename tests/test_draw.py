"""Pictures of diagrams and proofs."""
import os
import xml.etree.ElementTree as ET

import pytest

from byssus.cli import main
from byssus.draw import Layout, diagram, frames, svg
from byssus.kernel.matcher import find_iso
from byssus.loader import check_proofs, load

BASICS = os.path.join(os.path.dirname(__file__), '..', 'examples', 'basics')


def proof(file, name):
    prog = load(os.path.join(BASICS, file))
    check_proofs(prog.state)
    return prog, frames(prog.state, name)


@pytest.mark.parametrize('name', ['power', 'power.step', 'power.zero', 'half'])
def test_svg_has_every_box_and_wire(name):
    g = diagram(load(os.path.join(BASICS, 'power.chyp')), name)
    tree = ET.fromstring(svg(g))
    kinds = [e.tag.split('}')[1] for e in tree]
    assert kinds.count('path') == g.num_vertices()
    assert kinds.count('rect') + kinds.count('circle') == g.num_edges()


def test_boxes_do_not_overlap():
    boxes = Layout(diagram(load(os.path.join(BASICS, 'power.chyp')), 'power.step')).picture(()).boxes
    for i, a in enumerate(boxes):
        for b in boxes[:i]:
            assert abs(a.x - b.x) >= (a.width + b.width) / 2 or abs(a.y - b.y) >= (a.height + b.height) / 2


def test_a_proof_is_one_walk_from_left_to_right():
    prog, walk = proof('power5_proof.chyp', 'power5_def')
    rule = prog.state.theorems['power5_def']
    assert find_iso(walk[0].graph, rule.lhs) and find_iso(walk[-1].graph, rule.rhs)
    assert not walk[0].rule and all(f.rule for f in walk[1:])


def test_new_boxes_are_those_of_the_rule():
    prog, walk = proof('power5_proof.chyp', 'power5_def')
    for f in walk[1:]:
        if ' and ' in f.rule:                    # several rules at once, which only erase
            assert not f.new
            continue
        rule = prog.state.rules[f.rule.removeprefix('-')]
        side = rule.lhs if f.rule.startswith('-') else rule.rhs
        labels = lambda g, edges: sorted(str(g.edge_data(e).value) for e in edges)
        assert labels(f.graph, f.new) == labels(side, side.edges())


def test_draw_command(tmp_path, capsys):
    out = tmp_path / 'x.svg'
    assert main(['draw', os.path.join(BASICS, 'power.chyp'), 'power', '-o', str(out)]) == 0
    ET.parse(out)
    out = tmp_path / 'x.html'
    assert main(['draw', os.path.join(BASICS, 'power5_proof.chyp'), 'power5_def', '-o', str(out)]) == 0
    assert out.read_text().count('<section') == len(proof('power5_proof.chyp', 'power5_def')[1]) > 50
    assert main(['draw', os.path.join(BASICS, 'power.chyp'), 'nothing']) == 1
    assert main(['draw', os.path.join(BASICS, 'power5_proof.chyp'), 'dup_n.5']) == 1      # a rule, not a theorem


def test_shared_names_stay_closed(tmp_path):
    echo = os.path.join(BASICS, '..', 'native', 'echo.chyp')
    boxes = lambda text: [e.text for e in ET.fromstring(text).iter() if e.tag.endswith('text')]
    for more, closed in ([], True), (['--open'], False):
        assert main(['draw', echo, 'echo.line', '-o', str(tmp_path / 'a.svg'), *more]) == 0
        assert ('unpair' in boxes((tmp_path / 'a.svg').read_text())) == closed
    assert main(['draw', os.path.join(BASICS, '..', '..', 'byssus', 'prelude', 'pure', 'wires.chyp'), 'unpair', '-o', str(tmp_path / 'b.svg')]) == 0
    assert 'unpair' not in boxes((tmp_path / 'b.svg').read_text())


def test_what_a_name_alone_would_get_wrong(tmp_path):
    (tmp_path / 'a.chyp').write_text('gen del : 1 -> 1\ngen copy : 2 -> 2\ngen n.5 : 0 -> 1\ngen s.5 : 0 -> 1\ngen s.abc : 0 -> 1\ngen f : a^3*b -> c\n'
                                     'let odd = del * del ; copy\nlet consts = n.5 * s.5 * s.abc\nlet typed = f\n')
    prog = load(str(tmp_path / 'a.chyp'))
    texts = lambda name: [e.text for e in ET.fromstring(svg(diagram(prog, name))).iter() if e.tag.endswith('text')]
    assert sorted(texts('odd')) == ['copy', 'del', 'del']            # boxes, because their wires are not those of copy and del
    assert texts('consts') == ['5', 's.5', 'abc']
    assert sorted(texts('typed')) == ['a^3', 'b', 'c', 'f']          # as Chyp writes them
