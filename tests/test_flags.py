"""One wire with all the flags and one box for all jumps (lib/machine/flags.chyp), for words of any size, and the layer of x86-64 on top of it."""
import itertools
import os
import re

import pytest

from byssus.check import check_file
from byssus.kernel.matcher import find_iso
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

HAVE = {'machine/derived/flags': (84, 0), 'x86/flags/derived/laws': (224, 8), 'x86/flags/jumps': (15, 0)}          # so many proofs, and so many facts that are only tried


def path(name):
    return os.path.join(PRELUDE, name + '.chyp')


@pytest.mark.parametrize('name', HAVE)
def test_the_proofs(name):
    r = check_file(path(name))
    assert r.ok and not r.assumed, (r.errors, r.assumed)
    assert (len({p.name for p in r.proofs}), r.tested) == HAVE[name]


def test_every_rule_of_x86_is_proved_and_says_the_same():
    given, proved = load(path('x86/flags/laws')).state, load(path('x86/flags/derived/laws')).state
    here = re.findall(r'(?m)^rule (\S+)', open(path('x86/flags/laws')).read())
    text = open(path('x86/flags/derived/laws')).read()
    assert len(here) == 211 and set(here) <= set(re.findall(r'(?m)^rewrite (\S+)', text))
    assert all(n.startswith(('fact.', 'drop_n.')) for n in re.findall(r'(?m)^rule (\S+)', text))       # what is assumed there is about known numbers
    for name in here:
        a, b = given.rules[name], proved.rules[name]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), name


def test_the_shared_layer_is_about_no_processor():
    for name in ('machine/flags', 'machine/derived/flags'):
        code = '\n'.join(line.split('#')[0] for line in open(path(name)).read().split('\n'))
        assert not re.search(r'x86|\bn\.(8|16|32|64)\b', code), name
        assert not re.search(r'(?m)^import .*x86', code)


# --- the facts that the rest follows from, for every word of a few bits: they are proved too, and this looks at what they say
FACTS = ['sub.is_less', 'sub.is_below', 'add.is_carry', 'adc.is_carry', 'sbb.is_below', 'add.carry_bit', 'wider.is_below', 'upto_is_not_more']


def tries(name):
    if name == 'upto_is_not_more':
        return itertools.product(range(-9, 10), repeat=2)
    def words(n): return range(-1 - 2 ** (n - 1), 2 ** n + 2)                  # and some that are too large, which are cut
    if name == 'wider.is_below':
        return ((n, k, a, b) for n in (1, 2, 3) for k in (0, 1, 2) for a in words(n) for b in words(n))
    if name in ('adc.is_carry', 'sbb.is_below'):
        return ((n, a, b, c) for n in (1, 2, 3) for a in words(n) for b in words(n) for c in (0, 1))
    return ((n, a, b) for n in (1, 2, 3, 4) for a in words(n) for b in words(n))


@pytest.mark.parametrize('name', FACTS)
def test_the_facts_for_every_word_of_a_few_bits(name, tmp_path):
    text = open(path('machine/derived/flags')).read()
    assert not re.search(r'(?m)^rule ', text)                                 # nothing is assumed
    steps = re.search(rf'(?m)^rewrite {re.escape(name)} :\n((?:  .*\n)+)', text)[1].splitlines()
    left, right = steps[0], steps[-1].strip()[2:].split(' by ')[0]
    (tmp_path / 'f.chyp').write_text(text + f'\ndef try.left = {left}\ndef try.right = {right}\n')
    os.symlink(PRELUDE, tmp_path / 'lib')
    rt = Runtime(load(str(tmp_path / 'f.chyp')))
    n = 0
    for args in tries(name):
        assert rt.call('try.left', list(args)) == rt.call('try.right', list(args)), args
        n += 1
    assert n > 200


# --- the answers and the flags against whole numbers in Python
def flags(n, a, b, op, c=0):
    def u(x): return x % 2 ** n
    def s(x): return (x + 2 ** (n - 1)) % 2 ** n - 2 ** (n - 1)
    f = {'add': lambda x, y: x + y + c, 'sub': lambda x, y: x - y - c}[op]
    exact, plain = f(s(a), s(b)), f(u(a), u(b))
    return s(exact), dict(over=s(exact) != exact, carry=u(plain) != plain, zero=s(exact) == 0, minus=s(exact) < 0)


@pytest.mark.parametrize('box', ['add', 'sub', 'adc', 'sbb'])
def test_the_flags_for_every_word_of_a_few_bits(box, tmp_path):
    asks = ['over', 'carry', 'zero', 'minus', 'less', 'not.above', 'not.greater']
    k = 4 if box in ('adc', 'sbb') else 3
    code = ''.join(f'def try.{a} = {box}.flags ; del * ask.{a}\n' for a in asks) + f'def try.answer = {box}.flags ; id * del\n'
    (tmp_path / 'f.chyp').write_text('import lib.machine.flags\n' + code)
    os.symlink(PRELUDE, tmp_path / 'lib')
    rt = Runtime(load(str(tmp_path / 'f.chyp')))
    for n in (1, 2, 3):
        for a, b, c in itertools.product(range(2 ** n), range(2 ** n), (0, 1) if k == 4 else (0,)):
            args = [n, a, b, c][:k]
            answer, f = flags(n, a, b, 'add' if box in ('add', 'adc') else 'sub', c)
            f |= {'less': f['minus'] != f['over'], 'not.above': f['carry'] or f['zero']}
            f['not.greater'] = f['less'] or f['zero']
            assert rt.call('try.answer', args) == answer, args
            for q in asks:
                assert rt.call('try.' + q, args) == f[q], (q, args)
