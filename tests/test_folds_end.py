"""`check` knows that the recursions of lib/pure/ end if their step does. Here is what it has to refuse, and that what it accepts ends."""
import itertools
import os
import random
import re
import shutil
import signal

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import RunError, Runtime
from byssus.specialize import PRELUDE

HEAD = '''import lib.machine.places
gen quote.good  : 0 -> 1
gen quote.pairs : 0 -> 1
gen quote.eats  : 0 -> 1
gen quote.self  : 0 -> 1
gen quote.whole : 0 -> 1
gen quote.odd   : 0 -> 1
gen quote.loop  : 0 -> 1
def good  = copy ; snd * fst ; cons
def pairs = copy ; cons
# --- steps that run what they get: the item of a list, or a program that they are given with itself
def eats  = copy ; fst * snd ; run
def self  = copy ; run
# --- shapes that do not make the value smaller
def whole = copy ; fst * (snd ; pure.next) ; run
def odd   = copy ; fst * (snd ; fst) ; run
def loop  = del ; quote.self * quote.self ; run
# made to the first shape, folded with the second
def one.shape = copy * id ; id * pure.type.of * id ; id * run ; id * n.0 * quote.good * id ; pure.fold
def both.shapes = id * sw ; pure.type.of * id * id ; sw[0, 2, 1] ; run * id ; sw ; id * n.0 * quote.good * id ; pure.fold
let list   = quote.pure.shape.list
let number = quote.pure.shape.number
let as.list = quote.pure.shape.list * id ; pure.type.of * id ; run
let as.number = quote.pure.shape.number * id ; pure.type.of * id ; run
'''


def report(d, text, change=lambda name, s: s):
    if not (d / 'lib').exists():
        shutil.copytree(PRELUDE, d / 'lib')
        for f in ('pure/fold', 'machine/unique', 'pure/again'):
            p = d / 'lib' / (f + '.chyp'); old = p.read_text(); new = change(f, old)
            if new != old: p.write_text(new)
    (d / 'a.chyp').write_text(HEAD + text)
    return check_file(str(d / 'a.chyp'))


def refused(r): return any('not known to end' in e[2] for e in r.errors)


GOOD = {
    'made': 'as.list ; del = del',
    'fold': 'list * n.0 * quote.good * as.list ; pure.fold ; del = del',
    'recr': 'number * id * quote.pairs * as.number ; pure.recr ; del = del * del',
    'foldl': 'quote.good * id * as.list ; pure.foldl ; del = del * del',
    'induct': 'id * quote.good * as.number ; pure.induct ; del = del * del',
    'recur': 'quote.good * quote.good * as.number * id ; pure.recur ; del = del * del',
    'pair': 'list * id * quote.good * as.list ; pure.recr.fold ; del = del * del',
    'through a definition': 'list * id ; one.shape ; del = del',
    'foldr': 'n.0 * quote.good * as.list ; pure.foldr ; del = del',
}
BAD = {
    'any value': 'list * n.0 * quote.good * id ; pure.fold ; del = del',                       # its first half may be any program
    'another shape': 'list * n.0 * quote.good * as.number ; pure.fold ; del = del',
    'shape from outside': 'id * n.0 * quote.good * as.list ; pure.fold ; del = del * del',
    'made to a shape from outside': 'pure.type.of * id ; run ; del = del * del',
    'shape that stays': 'quote.whole * n.0 * quote.good * as.list ; pure.fold ; del = del',
    'made to a shape that stays': 'quote.whole * id ; pure.type.of * id ; run ; del = del',
    'shape of our own': 'quote.odd * n.0 * quote.good * as.list ; pure.fold ; del = del',
    'two shapes, through a definition': 'number * list * id ; both.shapes ; del = del',
    'a shape from outside, through a definition': 'number * id * id ; both.shapes ; del = del * del',
    'step from outside': 'list * n.0 * id * as.list ; pure.fold ; del = del * del',
    'step that runs an item': 'list * n.0 * quote.eats * as.list ; pure.fold ; del = del',
    'step that never ends': 'list * n.0 * quote.loop * as.list ; pure.fold ; del = del',
    'recr with a step that runs an item': 'list * n.0 * quote.eats * as.list ; pure.recr ; del = del',
    'recur with a first that runs x': 'quote.self * quote.good * as.number * id ; pure.recur ; del = del * del',
    'recur with a step that runs its input': 'quote.good * quote.self * as.number * id ; pure.recur ; del = del * del',
    'foldl with a step from outside': 'id * n.0 * as.list ; pure.foldl ; del = del * del',
    'foldl with a step that runs an item': 'quote.eats * n.0 * as.list ; pure.foldl ; del = del',
    'induct with a step that runs its input': 'id * quote.self * as.number ; pure.induct ; del = del * del',
    'step chosen by the input': 'list * n.0 * (id * quote.eats * quote.good ; ite) * as.list ; pure.fold ; del = del * del',
    'the result is run': '(list * n.0 * quote.good * as.list ; pure.fold) * id ; run ; del = del * del',
    'part of a list': 'list * n.0 * quote.good * (as.list ; snd) ; pure.fold ; del = del',
}


@pytest.fixture(scope='module')
def folder(tmp_path_factory): return tmp_path_factory.mktemp('ends')


def test_a_fold_ends_if_its_step_does(folder):
    r = report(folder, ''.join(f'rule good{i} : {t}\n' for i, t in enumerate(GOOD.values())))
    assert not r.errors, r.errors


@pytest.mark.parametrize('name', BAD)
def test_what_may_not_end_is_refused(folder, name):
    r = report(folder, f'rule bad : {BAD[name]}\n')
    assert refused(r), r.errors


def test_some_of_them_really_do_not_end(folder):
    """An omega in a list, for the step that runs its item; the shape that stays."""
    report(folder, 'gen quote.dup : 0 -> 1\ndef dup = copy ; run\ndef one = quote.pure.no * (quote.dup * quote.dup ; cons) ; cons\n'
           'def nothing.stops = quote.whole * n.0 * quote.good * (pure.zero ; pure.next) ; pure.fold\ndef item = quote.dup * quote.dup ; run\n')
    call = Runtime(load(str(folder / 'a.chyp'))).call
    for n in ('nothing.stops', 'item'):
        with pytest.raises((RecursionError, RunError, TimeoutError)): within(lambda: call(n, []))


def within(fn, seconds=3):
    def late(*_): raise TimeoutError
    old = signal.signal(signal.SIGALRM, late); signal.alarm(seconds)
    try: return fn()
    finally: signal.alarm(0); signal.signal(signal.SIGALRM, old)


CHANGED = {      # the shipped names with another meaning: a name must not be enough
    'the step of again gets the same value': ('pure/again', lambda s: s.replace('id * id * id * id * copy ;', 'id * id * id * id * (pure.next ; copy) ;', 1)),
    'the fold goes on with the same value': ('pure/fold', lambda s: re.sub(r'(def pure\.fold\.no = .*?)pure\.before', r'\1id', s)),
    'the shape of lists keeps the list': ('pure/fold', lambda s: re.sub(r'def pure\.shape\.list = .*', 'def pure.shape.list = copy ; fst * (snd ; pure.next) ; run', s)),
    'every value counts as not empty': ('machine/unique', lambda s: re.sub(r'def pure\.equal = .*', 'def pure.equal = del * del ; quote.pure.yes', s)),
}


@pytest.mark.parametrize('name', CHANGED)
def test_the_name_is_not_enough(name, tmp_path):
    f, change = CHANGED[name]; hit = []
    def edit(g, s):
        if g != f: return s
        new = change(s); hit.append(new != s); return new
    r = report(tmp_path, f'rule bad : {GOOD["fold"]}\n', edit)
    assert hit == [True] and refused(r), r.errors


def test_nothing_passes_that_says_0_is_1(folder):
    """If erasing a program that never ends were allowed, this would prove 0 = 1: loop needs no input."""
    r = report(folder, 'rule stops : quote.loop * n.0 ; run ; del = id0\n')
    assert refused(r)
    r = report(folder, 'rule stops : list * n.0 * quote.eats * (pure.zero ; pure.next) ; pure.fold ; del = id0\n')
    assert refused(r)


STEPS = ['quote.good', 'quote.pairs', 'quote.eats', 'quote.self', 'quote.loop', 'text.same', '(quote.good * quote.pairs ; comp)', '(quote.eats * n.1 ; pev)',
         '(n.3x ; text.const)', '(list * n.0 * quote.good ; pure.fold.of)', '(quote.pairs * quote.self ; comp)', '(text.same * quote.good ; text.fork)']
SHAPES = ['list', 'number', 'quote.pure.shape.tree', 'quote.whole', 'quote.odd', 'text.same']
VALUES = ['id', '(S * id ; pure.type.of * id ; run)', '(list * id ; pure.type.of * id ; run)', '(S * id ; pure.type.of * id ; run ; snd)', '(S * id ; pure.type.of * id ; run ; pure.next)']
BOXES = ['pure.fold', 'pure.recr', 'pure.recr.fold']


def test_whatever_is_accepted_ends(folder):
    """All combinations of these steps, shapes and values. Those that `check` accepts are run on lists full of programs that never end."""
    every = [f'{s} * n.0 * {g} * {v.replace("S", s)} ; {b}'.replace('n.3x', 'n.1') for s, g, v, b in itertools.product(SHAPES, STEPS, VALUES, BOXES)]
    r = report(folder, ''.join(f'rule r{i} : {t} ; del = del\ndef d{i} = {t}\n' for i, t in enumerate(every)) + 'def omega = quote.self\ndef nil = pure.zero\ndef more = pure.next\n')
    no = {int(m[1]) for e in r.errors if (m := re.match(r'rule r(\d+) erases', e[2]))}
    other = [e for e in r.errors if 'erases' not in e[2]]
    assert not other, other[:3]
    yes = [i for i in range(len(every)) if i not in no]
    assert len(yes) > 40 and len(no) > 600, (len(yes), len(no))
    call = Runtime(load(str(folder / 'a.chyp'))).call
    omega, nil = call('omega', []), call('nil', []); x = nil
    for a in (omega, (omega, omega), 3): x = call('more', [(a, x)])
    tree = call('more', [(call('more', [(nil, (omega, nil))]), (omega, nil))]); number = call('more', [call('more', [nil])])
    for i in yes:
        for v in (x, tree, number, omega, (omega, omega), 5): within(lambda: call(f'd{i}', [v]))
