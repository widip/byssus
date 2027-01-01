"""prelude/derived/ proves laws that the files of the same names state. Nothing that runs reads it. Every law has to say the same in both places."""
import gc
import glob
import os
import re

import pytest

from byssus import loader
from byssus.check import check_file, quick
from byssus.kernel.matcher import find_iso
from byssus.loader import load
from byssus.specialize import PRELUDE

DERIVED = os.path.join(PRELUDE, 'derived')
NAMES = sorted(os.path.relpath(f, DERIVED)[:-5] for f in glob.glob(os.path.join(DERIVED, '**', '*.chyp'), recursive=True))
PROVED = 148                     # laws that those files take on trust, and that are proved here

HELPERS = 'run_chosen.', 'copy_chosen.'          # about small programs that are only there for proofs, and are written in another way here


def text(folder, name):
    with open(os.path.join(folder, name + '.chyp')) as f:
        return f.read()


def kinds(s):
    return {n: kind for kind, n in re.findall(r'(?m)^(rule|rewrite) ([^\s:]+)', s)}


@pytest.fixture(scope='module')
def both(tmp_path_factory):
    """What the files say, without their proofs"""
    d = tmp_path_factory.mktemp('both')
    os.symlink(PRELUDE, d / 'lib')
    out = []
    for where in '', 'derived.':
        (d / 'all.chyp').write_text(''.join(f"import lib.{where}{n.replace('/', '.')}\n" for n in NAMES if where or os.path.exists(os.path.join(PRELUDE, n + '.chyp'))))
        out.append(load(str(d / 'all.chyp')).state)
        assert not [e for e in out[-1].errors if 'cannot run' not in e[2]]
    return out


def test_every_law_says_the_same(both):
    given, proved = both
    here, there = {}, {}
    for name in NAMES:
        here |= kinds(text(DERIVED, name))
        if os.path.exists(os.path.join(PRELUDE, name + '.chyp')):
            there |= kinds(text(PRELUDE, name))
    more = 0
    for n in here.keys() & there.keys():
        if not n.startswith(HELPERS):
            a, b = given.rules[n], proved.rules[n]
            assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), n
            assert here[n] == 'rewrite' or there[n] == 'rule', n                 # nothing is assumed here that is proved there
            more += here[n] == 'rewrite' and there[n] == 'rule'
    assert more == PROVED, more


def test_they_rest_on_each_other_only():
    """A file here never imports one that has a copy here: then a law could be proved from itself."""
    for name in NAMES:
        for x in re.findall(r'(?m)^import lib\.(\S+)', text(DERIVED, name)):
            assert x.removeprefix('derived.').replace('.', '/') not in NAMES or x.startswith('derived.'), (name, x)


def test_nothing_that_runs_reads_them():
    for f in glob.glob(os.path.join(PRELUDE, '**', '*.chyp'), recursive=True):
        if 'derived' not in os.path.relpath(f, PRELUDE).split(os.sep):
            with open(f) as source:
                assert 'import lib.derived' not in source.read(), f


@pytest.mark.parametrize('name', NAMES)
def test_the_proofs(name):
    """Every step. The laws that are assumed are tried on values where the other files state them (test_word, test_category)."""
    r = quick(lambda: check_file(os.path.join(DERIVED, name + '.chyp')))
    assert r.ok, (r.errors[:3], [(p.name, p.line, p.detail[:200]) for p in r.proofs if not p.ok][:3])
    loader.beginnings.clear()                    # what this process remembers of the files that others import: several GB
    loader.befores.clear()
    gc.collect()
