"""tools/what_kind.py: every wire of the theories about functions has a kind, so no proof reads a sequence at itself; the standard facts and modules too"""
import os
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
import chyp.parser as CP
import what_kind as tool

# steps with one open law forwards and one backwards, read by hand: every wire of both diagrams has one kind only
READ = {'skip_next', 'skip_first', 'skip_plus', 'cell_sum'}


def test_every_wire_keeps_its_kind():
    total, lines = tool.main([])
    assert total['laws'] >= 620 and total['steps'] >= 4100
    assert not [x for x in lines if x[0] == 'MIXED']
    assert {text.split(': ')[1].split(',')[0] for kind, text in lines if kind == 'TURNS'} <= READ


@pytest.mark.parametrize('term, good', [
    ('copy ; at', False),                                                                                                    # a sequence at itself
    ('id * none ; at', True), ('flat * none ; at', True), ('id * none * none ; at * id ; at', True),
    ('next * none ; at', False),                                                                                             # a number read as a sequence
    ('adding * none ; at', False),                                                                                           # an operation read as a sequence
    ('copy ; flat * id ; at', True), ('adding * id ; flat * id ; copy * id ; with', True), ('place * id ; on', True)])
def test_kinds_of_a_diagram(term, good):
    theory = tool.Theory('algebra/sums')
    g = CP.parse(f'import algebra.sums.given\nrule this : {term} = {term}\n', os.path.join(ROOT, 'all.chyp')).rules['this'].lhs
    try: theory.of(g); assert good
    except tool.Mixed: assert not good
