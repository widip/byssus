"""lib/x86/flags/derived/: each rule of lib/x86/flags/ranges.chyp, proved from the laws of whole numbers and of two's complement, for `x86.word`."""
import os
import re

import pytest

from byssus.check import check_file
from byssus.kernel.matcher import find_iso
from byssus.loader import load
from byssus.specialize import PRELUDE

HAVE = {'shown': (69, 1), 'facts': (205, 29), 'uses': (302, 0), 'upper': (32, 0), 'ranges': (87, 0), 'paths': (40, 2), 'parity': (15, 1)}         # at least so many proofs, and so many laws on trust


def path(name):
    return os.path.join(PRELUDE, 'x86', 'flags', name + '.chyp')


@pytest.mark.parametrize('name', HAVE)
def test_the_proofs(name):
    r = check_file(path('derived/' + name), again=False)             # what it rests on is checked too, but not again for each of these files
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert len({p.name for p in r.proofs}) >= HAVE[name][0] and r.tested == HAVE[name][1]


def test_every_rule_is_proved_and_says_the_same():
    given, proved = load(path('ranges')).state, load(path('derived/ranges')).state
    here = re.findall(r'(?m)^(?:rule|rewrite) (\S+)', open(path('ranges')).read())
    assert len(here) == 83 and here == [n for n in re.findall(r'(?m)^rewrite (\S+)', open(path('derived/ranges')).read()) if '.and_' not in n]
    assert not re.search(r'(?m)^rule ', open(path('derived/ranges')).read())          # nothing is assumed there
    for name in [*here, 'x86_between_def', 'x86_covers_def', 'x86_hint1_def', 'x86_hint2_def', 'x86_hint4_def']:
        a, b = given.rules[name], proved.rules[name]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), name


def test_every_rule_about_paths_is_proved_and_says_the_same():
    given, proved = load(path('paths')).state, load(path('derived/paths')).state
    here = re.findall(r'(?m)^rule (\S+)', open(path('paths')).read())
    assert len(here) == 17 and set(here) <= set(re.findall(r'(?m)^rewrite (\S+)', open(path('derived/paths')).read()))
    for name in [*here, *(n for n in given.rules if n.startswith(('x86_when_', 'x86_given_')))]:
        a, b = given.rules[name], proved.rules[name]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), name


def test_every_rule_about_odd_and_even_is_proved_and_says_the_same():
    given, proved = load(path('parity')).state, load(path('derived/parity')).state
    here = re.findall(r'(?m)^rule (\S+)', open(path('parity')).read())
    assert len(here) == 7 and set(here) <= set(re.findall(r'(?m)^rewrite (\S+)', open(path('derived/parity')).read()))
    for name in [*here, *(f'x86_{a}_{k}{b}_def' for k in ('odd', 'even') for a, b in (('when', ''), ('given', ''), ('given', '_last')))]:
        a, b = given.rules[name], proved.rules[name]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), name


def test_the_size_is_written_once():
    """64 is a definition, `x86.word`. The files for words of n bits don't name it, and the files for a register take it from there."""
    for name in ('category/numbers/bounds', 'machine/bounds', 'machine/results', 'machine/limits', 'machine/word', 'category/numbers/odd', 'machine/derived/parity'):
        assert 'n.64' not in open(os.path.join(PRELUDE, name + '.chyp')).read()
    assert re.findall(r'(?m)^def .*', open(os.path.join(PRELUDE, 'x86', 'word.chyp')).read()) == ['def x86.word = n.64']
