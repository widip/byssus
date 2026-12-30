"""Wheeler's double-compiling (lib/double_compiling.chyp) on the small compiler in examples/interpreter."""
import pathlib
import shutil
import subprocess

import pytest

from byssus.check import check_file
from byssus.cli import main
from byssus.loader import load
from byssus.runtime import Runtime, deeply
from byssus.specialize import PRELUDE
from byssus.values import Name

EXAMPLES = pathlib.Path(__file__).parent.parent / 'examples' / 'interpreter'
# `kept` gives itself for the compiler's source, so rebuilding it from that source changes nothing. Everything else it compiles as it should.
# `slow` is another compiler whose programs look different and do the same.
FILE = """import double
import lib.category.traced.fixpoint
gen quote.keep.itself : 0 -> 1
gen quote.keep.other : 0 -> 1
gen quote.keep : 0 -> 1
def keep.itself = fst
def keep.other = snd ; compile
def keep = copy ; ((snd ; fst ; fst ; id * (quote.compile ; snd) ; eq) * quote.keep.itself * quote.keep.other ; ite) * id ; run
def kept = quote.keep ; fixpoint
gen quote.same : 0 -> 1
gen quote.slow : 0 -> 1
def same = id
def slow = compile ; quote.same * id ; comp
def with.slow = id * quote.slow * compiler.source ; compile.same
"""


@pytest.fixture(scope='module')
def rt(tmp_path_factory):
    d = tmp_path_factory.mktemp('double')
    (d / 'lib').symlink_to(PRELUDE)
    for f in ('compiler.chyp', 'double.chyp'):
        shutil.copy(EXAMPLES / f, d)
    (d / 'a.chyp').write_text(FILE)
    prog = load(str(d / 'a.chyp'))
    assert not prog.errors
    return Runtime(prog)


def call(rt, name, *args):
    return deeply(lambda: rt.call(name, list(args)))


def test_the_theorem(tmp_path):
    (tmp_path / 'lib').symlink_to(PRELUDE)
    r = check_file(str(shutil.copy(f'{PRELUDE}/double_compiling.chyp', tmp_path)))
    assert r.ok and len({p.name for p in r.proofs}) == 1 and len(r.assumed) == 1, (r.errors, r.assumed)


def test_the_source_lists_every_definition_that_it_uses(rt):
    used, listed, x = set(), set(), call(rt, 'compiler.source')

    def names(v):
        while type(v) is tuple:
            names(v[0])
            v = v[1]
        if isinstance(v, Name):
            used.add(v.name)
    while x:
        (name, diagram), x = x
        listed.add(name.name)
        names(diagram)
    assert used <= listed


def test_a_compiler_from_the_source_passes(rt):
    clean, source = call(rt, 'clean'), call(rt, 'compiler.source')
    assert call(rt, 'rebuilt') == clean == deeply(lambda: rt.run_code(clean, source))
    assert call(rt, 'is.made.from.source', clean) == 1


def test_a_compiler_that_keeps_itself_does_not(rt):
    kept, source = call(rt, 'kept'), call(rt, 'compiler.source')
    assert deeply(lambda: rt.run_code(kept, source)) == kept               # looking only at itself, all seems well
    other = source[1]                                                      # any program that is not the compiler
    assert deeply(lambda: rt.run_code(kept, other)) == call(rt, 'compile', other)
    assert call(rt, 'is.made.from.source', kept) == 0


def test_the_other_compiler_may_make_other_programs(rt):
    clean, source = call(rt, 'clean'), call(rt, 'compiler.source')
    assert call(rt, 'slow', source) != clean
    assert call(rt, 'with.slow', clean) == 1 and call(rt, 'with.slow', call(rt, 'kept')) == 0


def test_the_native_program_rebuilds_the_same(rt, tmp_path):
    """The second way to run the source: machine code, in place of the Python runtime."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    for f in ('compiler.chyp', 'double.chyp'):
        shutil.copy(EXAMPLES / f, tmp_path)
    (tmp_path / 'native.chyp').write_text('import double\nimport lib.process\ndef main = del * del * id ; rebuilt * id ; print.value\n')
    assert main(['compile', str(tmp_path / 'native.chyp')]) == 0
    out = subprocess.run([tmp_path / 'build' / 'native'], capture_output=True, text=True, check=True).stdout.strip()

    def text(x):
        if type(x) is not tuple:
            return x.name if isinstance(x, Name) else str(x)
        items = []
        while type(x) is tuple:
            items.append(text(x[0]))
            x = x[1]
        return '(' + ' '.join(items) + ('' if x == 0 else ' . ' + text(x)) + ')'
    assert out == text(call(rt, 'clean'))
