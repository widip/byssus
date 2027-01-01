"""The shorter proof of how instructions were picked says the same as the long one, and the kernel checks each line of it.
And the compiler does not start over when it finds a recursion that uses the stack."""
import random
import re
import shutil

import pytest

from byssus.check import check_file, quick
from byssus.cli import main
from byssus.diagram import Diagram
from byssus.kernel.matcher import find_iso
from byssus.files import loaded
from byssus.loader import load
from byssus.specialize import PRELUDE
from byssus.x86 import build, regions
from byssus.x86.program import Proof, proof_file
from byssus.x86.select import Picker

BOXES = {'add': 2, 'sub': 2, 'mul': 2, 'band': 2, 'bor': 2, 'x86_low64': 1}


@pytest.fixture(scope='module')
def home(tmp_path_factory):
    path = tmp_path_factory.mktemp('regions')
    shutil.copytree(PRELUDE, path / 'lib')
    return path


def drawing(seed, size):
    """Sums and products of numbers that were worked out before, some of them used many times."""
    r = random.Random(seed)
    d, near = Diagram(3), r.choice([4, 12, 1000])
    wires, used = list(d.inputs), set()
    for _ in range(size):
        box = r.choice(list(BOXES))
        args = [d.box(f'n.{r.choice([0, 1, 5, 8])}', [])[0] if r.random() < .2 else r.choice(wires[-near:]) for _ in range(BOXES[box])]
        used.update(args)
        wires += d.box(box, args)
    return d.graph([w for w in wires if w not in used])


def picked(home, monkeypatch, g, short):
    monkeypatch.setattr(regions, 'BOXES', 0 if short else 10**9)
    monkeypatch.setattr(regions, 'STEPS', 4)
    picker = Picker(loaded(str(home / 'lib' / 'x86' / 'pick_checked.chyp')))
    out, parts = picker.pick(g)
    proofs = []
    for i, part in enumerate(parts):
        head, ((first, _), *rest) = part.shown()
        boxes = {n: ab for d in (part.start, *(m.rule.rhs for m in part.moves)) for n, ab in picker.others(d).items()}
        proofs.append(Proof(f'p{i}', f'  {first}\n' + ''.join(f'  = {t} by {n}\n' for t, n in rest), boxes, len(part.moves), picker.lemmas(part), head))
    return out, proofs


def report(home, text):
    path = home / 'proofs.chyp'
    path.write_text(text)
    return quick(lambda: check_file(str(path)))


@pytest.mark.parametrize('with_simp', [True, False])
def test_the_kernel_accepts_it_and_it_says_the_same(home, monkeypatch, with_simp):
    if not with_simp:
        monkeypatch.setattr(regions, 'simplified', lambda *a: False)
    cut = 0
    for seed in range(12):
        g = drawing(seed, 45)
        long, short = (picked(home, monkeypatch, g, s) for s in (False, True))
        assert find_iso(long[0], short[0]) is not None
        text = proof_file(short[1])
        r = report(home, text)
        assert r.ok and len(r.proofs) == text.count('\nrewrite ')
        assert not any(p.head for p in long[1])
        for a, b in zip(long[1], short[1], strict=True):
            assert a.size == b.size
            if b.head:
                assert len(b.head + b.text) < len(a.text)
            ends = [load(str(write(home, a, b, k))).state.graphs for k in (0, -1)]
            assert all(find_iso(e['ours'], e['theirs']) is not None for e in ends)
            cut += bool(b.head)
            assert ('simp(' in b.text) == (bool(b.head) and with_simp)
    assert cut > 3                               # enough of them were cut


def write(home, a, b, k):
    """A file with the first or the last line of both theorems."""
    lines = [re.sub(r'^  (= )?| by .*$', '', p.text.splitlines()[k]) for p in (a, b)]
    path = home / 'ends.chyp'
    gens = proof_file([Proof(a.name, '', {**a.gens, **b.gens}, 0)]).split('\nrewrite ')[0]
    path.write_text(f'{gens}\nlet ours = {lines[0]}\nlet theirs = {lines[1]}\n')
    return path


@pytest.mark.parametrize('with_simp', [True, False])
def test_the_kernel_refuses_a_mistake_in_any_of_its_lines(home, monkeypatch, with_simp):
    if not with_simp:
        monkeypatch.setattr(regions, 'simplified', lambda *a: False)
    proof = next(p for seed in range(12) for p in picked(home, monkeypatch, drawing(seed, 45), True)[1] if p.head)
    good = proof_file([proof])
    assert report(home, good).ok
    lines = good.split('\n')
    at = [i for i, line in enumerate(lines) if line.startswith(('  ', 'let ')) and re.search(r'x86\.(and|or)q', line)]
    kinds, other = set(), {'and': 'x86.orq', 'or': 'x86.andq'}
    for i in at:
        bad = lines[:i] + [re.sub(r'x86\.(and|or)q', lambda m: other[m[1]], lines[i], count=1)] + lines[i + 1:]
        kinds.add('let' if lines[i].startswith('let') else 'main' if any(x.startswith(f'rewrite {proof.name} ') for x in lines[:i]) else 'part')
        r = report(home, '\n'.join(bad))
        assert not r.errors and not all(p.ok for p in r.proofs), lines[i]
    assert kinds == {'part', 'main'} | ({'let'} if not with_simp else set())


def test_simp_is_only_used_where_it_ends_in_the_right_place():
    """A region that is there inside another one as well: `simp` would take that place too, or go on without end."""
    def chain(*boxes):
        d = Diagram(1)
        w = d.inputs
        for b in boxes:
            w = d.box(b, w)
        return d.graph(w)

    def region(before, after):
        return regions.Region([], steps=[chain(*before), chain(*after)])
    one, two = region('ab', 'xy'), region('b', 'z')
    assert regions.simplified(chain(*'abcb'), [one, two], chain(*'xycz'))
    assert not regions.simplified(chain(*'abcb'), [two, one], chain(*'xycz'))
    assert not regions.simplified(chain(*'ab'), [region('a', 'aa')], chain(*'aab'))


HEAD = """import lib.process
gen n.4 : 0 -> 1
"""
ON_THE_STACK = """gen quote.NAME.more : 0 -> 1
gen quote.NAME.end : 0 -> 1
gen NAME : 3 -> 1
def NAME.end = del * n.0 * del * del
def NAME.more = copy * id * id ; id * id * n.1 * id * id ; id * sub * id * id ; id * NAME ; BOX
def NAME = copy * cons ; id * cons ; (id * quote.NAME.more * quote.NAME.end ; ite) * id ; run
"""
A_LOOP = """gen f : 1 -> 1
gen quote.f.on : 0 -> 1
gen quote.f.off : 0 -> 1
def f.on = copy ; (id * n.4 ; bor) * (id * n.1 ; sub ; f) ; mul
def f.off = del ; n.1
def f = copy ; ((n.0 * id ; lt) * quote.f.on * quote.f.off ; ite) * id ; run
"""


def test_it_starts_over_only_for_a_loop(home, monkeypatch, capsys):
    """Recursions that use the stack are all found in one go, also those that were found before a loop."""
    times = []
    compiled = build.compiled
    monkeypatch.setattr(build, 'compiled', lambda c: times.append(1) or compiled(c))
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    two = ''.join(ON_THE_STACK.replace('NAME', n).replace('BOX', b) for n, b in [('some', 'bor'), ('more', 'add')])
    calls = 'copy ; (id * n.4 * n.1 ; some) * (id * n.1 * n.4 ; more) ; add'
    path = home / 'two.chyp'
    path.write_text(f'{HEAD}{two}def main = one.argument ; ({calls}) * id ; print\n')
    main(['compile', str(path)])
    out = capsys.readouterr().out
    assert len(times) == 1
    assert all(f'{n} is not finished when it calls itself and cannot be made a loop' in out for n in ('some', 'more'))
    times.clear()
    path = home / 'three.chyp'
    path.write_text(f'{HEAD}{two}{A_LOOP}def main = one.argument ; ({calls} ; f) * id ; print\n')
    main(['compile', str(path)])
    out = capsys.readouterr().out
    assert len(times) == 2 and 'f is not finished when it calls itself, so it was made a loop' in out
