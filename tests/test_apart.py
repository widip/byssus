"""through_apart.chyp and world_apart.chyp: the proofs hold, and both sides of each law give the same on random values."""
import random
import shutil

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE

USE = """import lib.run
import lib.process
import lib.through
gen quote.counter : 0 -> 1
gen quote.doubler : 0 -> 1
def counter = unpair ; add ; copy ; id * (id * n.2 ; mul) ; cons                    # (x . a) -> (x + a . 2 * (x + a))
def doubler = unpair ; sw ; (id * n.2 ; mul) * id ; copy * id ; id * add ; cons      # (x . a) -> (2 * a . 2 * a + x)
let first.step  = part.first * quote.counter * id * id ; state.through * id * id ; state.step.of
let second.step = part.second * quote.doubler * id * id ; state.through * id * id ; state.step.of
def one.way = first.step * id ; id * sw ; second.step * id ; id * sw                 # state, an input for each -> next state, an answer from each
def other.way = id * sw ; second.step * id ; id * sw ; first.step * id
def text.last = id * id * write.byte ; write.text                                   # file, text, value, address, world -> world
def text.first = sw[2, 3, 0, 1, 4] ; id * id * write.text ; write.byte
def look = copy ; (n.4096 * id ; read.byte ; id * del) * snd
def text.last.seen = text.last ; look
def text.first.seen = text.first ; look
gen n.4096 : 0 -> 1
gen n.2 : 0 -> 1
"""


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    folder = tmp_path_factory.mktemp('apart')
    shutil.copytree(PRELUDE, folder / 'lib')
    (folder / 'use.chyp').write_text(USE)
    return Runtime(load(str(folder / 'use.chyp')))


@pytest.mark.parametrize('name, proofs', [('through_apart', 3), ('world_apart', 6)])
def test_proofs(name, proofs, tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    r = check_file(str(tmp_path / 'lib' / f'{name}.chyp'))
    assert r.ok, r.errors
    assert len(r.proofs) == proofs


def test_steps_on_two_parts_change_order(rt):
    rng = random.Random(1)
    for _ in range(50):
        x, y, a, b = (rng.randrange(-99, 100) for _ in range(4))
        after = (((x + a, 2 * b), 2 * (x + a)), 2 * b + y)
        for way in 'one.way', 'other.way':
            state, (first, second) = rt.call(way, [(x, y), a, b])
            assert ((state, first), second) == after, way


def test_a_print_and_a_write_to_memory_change_order(rt):
    rng = random.Random(2)
    for _ in range(50):
        text, value = rng.randrange(99), rng.randrange(256)
        old, new = rng.choice((0, (0, (1, 5)))), (1, text)
        for way in 'text.last.seen', 'text.first.seen':
            seen, printed = rt.call(way, [1, text, value, 4096, (0, old)])
            assert (seen % 256, printed) == (value, (old, new)), way


FALSE_ON_LINUX = """import lib.laws
import lib.file
gen n.5 : 0 -> 1
gen n.m1 : 0 -> 1
def clib.c.labs = del * n.5 * id
def twice = clib.c.labs ; clib.c.labs
rewrite {}
"""


@pytest.mark.parametrize('proof, assumed', [
    ('labs_is_5 : clib.c.labs\n  = del * n.5 * id by clib.c.labs_def', ['clib.c.labs_def']),
    ('mkdir_fails : linux.mkdir\n  = del * del * n.m1 * id by linux.mkdir_def', ['linux.mkdir_def']),
    ('labs_is_5 : clib.c.labs\n  = del * n.5 * id by simp(fst_cons)', ['clib.c.labs_def']),
    ('same : clib.c.labs ; id * id\n  = clib.c.labs by refl', []),
    ('without : cons ; fst\n  = id * del by fst_cons', [])])
def test_check_names_what_it_believes_of_code_of_others(proof, assumed, tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'a.chyp').write_text(FALSE_ON_LINUX.format(proof))
    r = check_file(str(tmp_path / 'a.chyp'))
    assert r.ok, (r.errors, r.proofs)
    assert r.assumed == assumed
