"""Rules that `compile` and `optimize` read, which a file in `derived/` proves: each says the same there, and what is assumed there is about fixed numbers and copies only."""
import os
import re

import pytest

from byssus.check import check_file
from byssus.kernel.matcher import find_iso
from byssus.loader import load
from byssus.specialize import PRELUDE

OVERLAP = ('places_away.1', 'places_away.2', 'places3_away.1', 'places3_away.2', 'places3_away.3', 'places_separate', 'separate_turn', 'places3_separate.1.2',
           'places3_separate.1.3', 'places3_separate.2.3', 'apart_places', 'apart_same', 'apart_turn')
CASES = {('array_laws', 'machine/derived/arrays'): (
    'array_zero_number', 'array_inside_place', 'array_back_inside', 'array_size_count', 'array_sizes_count', 'array_at_place', 'array_at_number', 'array_at_inside'),
         ('category/numbers/counted_laws', 'category/numbers/derived/counted'): ('counted_next', 'counted_count', 'counted_of'),
         ('category/numbers/counting_laws', 'category/numbers/derived/loops'): ('loop_join', 'loop_flat', 'loop_below', 'loop_split', 'loop_fuse'),
         ('machine/results', 'machine/derived/within'): ('and_bounds', 'and_kept'),
         ('x86/memory/overlap', 'x86/memory/derived/overlap'): OVERLAP,
         ('x86/memory/laws', 'x86/memory/derived/overlap'): ('pointer_apart',),
         ('x86/flags/pick_checked', 'x86/flags/derived/pick_checked'): ('pick_same', 'pick_no_e', 'pick_no_l', 'pick_no_ne', 'pick_no_ge', 'turn_ne', 'turn_ge'),
         ('x86/flags/choices', 'x86/flags/derived/choices'): ('less_turn', 'below_turn'),
         ('x86/transfer/optimize', 'x86/transfer/derived/optimize'): ('swap_bytes',),
         ('x86/transfer/pick', 'x86/transfer/derived/pick'): ('pick_bswap32',),
         ('x86/logical/equal', 'x86/logical/derived/equal'): ('or_as_sum',)}


def path(name):
    return os.path.join(PRELUDE, name + '.chyp')


@pytest.mark.parametrize('rules, proofs', CASES)
def test_the_rules_say_the_same(rules, proofs):
    given, proved = load(path(rules)).state.rules, load(path(proofs)).state.rules
    with open(path(rules)) as f, open(path(proofs)) as g:
        here, there = (set(re.findall(rf'(?m)^{word} (\S+)', file.read())) for word, file in (('rule', f), ('rewrite', g)))
    for name in CASES[rules, proofs]:
        assert name in here and name in there, name
        a, b = given[name], proved[name]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), name


@pytest.mark.parametrize('name', ['machine/derived/numbers/places', *dict.fromkeys(proofs for _, proofs in CASES)])
def test_the_proofs(name):
    r = check_file(path(name))
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    with open(path(name)) as f:
        assumed = re.findall(r'(?m)^rule (\S+)', f.read())
    known = ('fact.', 'dup_n.', 'drop_n.', 'run_quote.', 'copy_quote.', 'del_quote.')
    if name.endswith('derived/loops'):  # how the programs of the loops are copied, erased and run, and that the search for a first difference ends
        known += ('dup_quote.count.', 'drop_quote.count.', 'run_count.', 'copy_count.', 'del_count.')
        assumed = [n for n in assumed if not n.endswith('_where_ends')]
    if name.endswith('derived/counted'):  # the same, and that `counted` with such a step ends, which `byssus check` sees by itself
        known += ('dup_quote.count', 'drop_quote.count', 'run_count', 'copy_count', 'del_count.')
        assumed = [n for n in assumed if not n.endswith('_where_ends') and n != 'counted_ends']
    if name.endswith('derived/arrays'):  # the same for the programs that read a list
        lists = ('array.', 'list.size.', 'list.done', 'list.end')
        known += tuple(f'{does}_quote.{x}' for does in ('dup', 'drop') for x in lists) + tuple(f'{does}_{x}' for does in ('run', 'copy', 'del') for x in lists)
        assumed = [n for n in assumed if not n.endswith('_where_ends')]
    assert all(n.startswith(known) for n in assumed), assumed
