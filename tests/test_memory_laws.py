"""The laws of x86/memory/laws.chyp on many memories, at addresses that often touch."""
import random
import re
import shutil
from pathlib import Path

import pytest

from byssus.cli import main
from byssus.check import Translator, outcome
from byssus.loader import load
from byssus.runtime import MORE, Runtime
from byssus.specialize import PRELUDE

FAR = 2 ** 62


def place(rng):
    base = rng.choice([0, 0, 0, FAR, -FAR])
    return base + rng.randrange(-12, 12), rng.choice([1, 2, 4, 8, 8, 4, 3, 0, -1, 9])


def number(rng):
    return rng.choice([0, 1, -1, rng.randrange(-300, 300), rng.randrange(-2 ** 63, 2 ** 63), rng.randrange(2 ** 70)])


def memory(rng):
    m = 0
    for _ in range(rng.randrange(5)):
        m = MORE['poke']((place(rng), number(rng)), m)
    return m


INPUTS = {
    'peek_past': lambda r: [*place(r), *place(r), number(r), memory(r)],
    'poke_swap': lambda r: [*place(r), number(r), *place(r), number(r), memory(r)],
    'poke_over': lambda r: [*place(r), number(r), number(r), memory(r)],
    'peek_back': lambda r: [*place(r), number(r), memory(r)],
    'pointer_apart': lambda r: [r.choice([number(r), r.randrange(40), FAR - r.randrange(20)]),
                                r.choice([r.randrange(-9, 40), FAR + r.randrange(-3, 3)]), place(r)[1], *place(r)],
}


@pytest.mark.parametrize('name', INPUTS)
def test_law(name):
    prog = load(f'{PRELUDE}/x86/memory/laws.chyp')
    rt, tr, rng = Runtime(prog), Translator(prog), random.Random(1)
    tr.kinds()
    tr.comp_branch['?'] = -1
    rule = prog.state.rules[name]
    left, right = tr.translate('?', rule.lhs), tr.translate('?', rule.rhs)
    for _ in range(4000):
        args = INPUTS[name](rng)
        x = args[-1]
        for a in reversed(args[:-1]):
            x = a, x
        assert outcome(rt, left, x) == outcome(rt, right, x), args


def test_apart():
    prog = load(f'{PRELUDE}/x86/memory/laws.chyp')
    rt, rng = Runtime(prog), random.Random(2)
    for _ in range(2000):
        a, n, b, k = rng.randrange(-20, 20), rng.randrange(1, 9), rng.randrange(-20, 20), rng.randrange(1, 9)
        assert rt.call('mem.apart', [a, n, b, k]) == (not set(range(a, a + n)) & set(range(b, b + k)))


def test_no_rule_about_loads_and_stores_is_taken_on_trust(tmp_path):
    """What the proof file says about the addresses in it follows from x86/memory/laws.chyp."""
    shutil.copy(Path(__file__).parent.parent / 'examples' / 'assembly' / 'power.s', tmp_path)
    assert main(['optimize', str(tmp_path / 'power.s'), 'power', '5', '--as', 'power5']) == 0
    proof = (tmp_path / 'power5_proof.chyp').read_text()
    assert re.search(r'^rewrite x86_load64_n\.\w+_past_x86_store64_n\.', proof, re.M)
    about = re.findall(r'^rule (?!dup_|drop_|power5_)(\S+) :.*x86_(?:load|store)', proof, re.M)
    assert not [r for r in about if not r.startswith('fresh_')]


def any_list(rng):
    """Entries that `poke` didn't make: numbers that don't fit their bytes, and bytes that are said twice."""
    m = 0
    for _ in range(rng.randrange(4)):
        m = ((rng.randrange(-9, 12), rng.choice([1, 2, 4, 8, 3, 0, -1, 9])), number(rng)), m
    return m


@pytest.mark.parametrize('file', ['places', 'laws'])
def test_the_laws_hold_for_any_list(file):
    prog = load(f'{PRELUDE}/x86/memory/{file}.chyp')
    rt, tr, rng = Runtime(prog), Translator(prog), random.Random(3)
    tr.kinds()
    tr.comp_branch['?'] = -1
    text = Path(f'{PRELUDE}/x86/memory/{file}.chyp').read_text()
    for name in re.findall(r'^rule (\S+)', text, re.M):
        rule = prog.state.rules[name]
        wires = len(rule.lhs.inputs())
        if not wires:
            continue
        left, right = tr.translate('?', rule.lhs), tr.translate('?', rule.rhs)
        for _ in range(3000):
            args = [rng.choice([rng.randrange(-9, 12), 1, 2, 4, 8, any_list(rng)]) for _ in range(wires - 1)] + [any_list(rng)]
            x = args[-1]
            for a in reversed(args[:-1]):
                x = a, x
            assert outcome(rt, left, x) == outcome(rt, right, x), (name, args)


def test_the_first_entry_for_a_byte_counts():
    peek = MORE['peek']
    assert peek((0, 2), (((0, 2), 99999), 0)) == -31073
    assert peek((0, 2), (((0, 1), 1), (((0, 2), 2), 0))) == 1
    assert peek((0, 8), (((10 ** 30, 8), 1), (((0, 8), 5), 0))) == 5
