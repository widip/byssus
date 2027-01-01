"""A native program carries the messages for the errors that it can give, and no others."""
import pathlib
import re
import shutil
import subprocess
import sys

import pytest

from byssus.cli import main
from byssus.x86 import native
from byssus.x86.build import compile_program
from byssus.specialize import PRELUDE

EXAMPLES = pathlib.Path(__file__).parent.parent / 'examples' / 'native'
MESSAGES = {1: 'this program takes another number of arguments', 2: 'an argument is not a whole number',
            3: 'a number does not fit in 64 bits', 4: 'the recursion is too deep', 5: 'there is no memory left for more pairs',
            6: 'a program from memory uses an operation that is not supported yet', 7: 'two values that have to be the same are not',
            8: 'the output cannot be written'}
DEEP = """
gen deep : 1 -> 1
gen quote.deep.more : 0 -> 1
gen quote.deep.end : 0 -> 1
def deep.end = del ; n.0
def deep.more = copy ; (id * n.1 ; sub ; deep) * id ; sw ; sub
def deep = copy ; (id * quote.deep.more * quote.deep.end ; ite) * id ; run
"""
# main -> the troubles it can have, and arguments that give some of them. One that can't stop has none
# to an address, and the compiler does not know that this always fits.
PROGRAMS = {
    'nothing': ('def main = del * del * n.0 * id ; cons', set(), {}),
    'count': ('def main = one.argument ; del * id ; n.0 * id ; cons', {1, 2, 3}, {(): 1, (1, 2): 1, ('x',): 2, (10 ** 30,): 3}),
    'only_five': ('def main = (id * n.1 ; eq ; five.if.0) * del * id ; cons', {5}, {(1,): 5}),
    'gap': ('def main = one.argument ; five.if.0 * id ; cons', {1, 2, 3, 5}, {(0,): 5, (): 1, ('x',): 2}),
    'equal': ('def main = two.arguments ; must.equal * id ; cons', {1, 2, 3, 7}, {(1, 2): 7, (1,): 1, (1, 'x'): 2}),
    'deep': ('def main = one.argument ; deep * id ; print', {1, 2, 3, 4, 8}, {(10 ** 9,): 4, ('x',): 2}),
    'any': ('def main = one.argument ; stop.if.not.0 * id ; cons', {1, 2, 3, 4, 5, 6, 7, 8}, {(n,): n for n in range(1, 9)}),
    'equal_quoted': ('def main = two.arguments ; (cons ; quote.pair.same * id ; run) * id ; print', {1, 2, 3, 7, 8}, {(1, 2): 7}),
}
HELP = """import lib.process
gen quote.five : 0 -> 1
gen quote.same.number : 0 -> 1
gen quote.stop.with.it : 0 -> 1
gen quote.pair.same : 0 -> 1
def five = del ; n.5 ; stop
def same.number = id
def stop.with.it = stop
def five.if.0 = copy ; (id * quote.same.number * quote.five ; ite) * id ; run
def stop.if.not.0 = copy ; (id * quote.stop.with.it * quote.same.number ; ite) * id ; run
def pair.same = unpair ; must.equal
"""


def compiled(path):
    compile_program(str(path))
    code = (path.parent / 'build' / f'{path.stem}.s').read_text()
    return {k for k, m in MESSAGES.items() if m in code}, code


@pytest.fixture
def folder(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    return tmp_path


@pytest.mark.parametrize('name', PROGRAMS)
def test_programs(folder, name):
    main, troubles, runs = PROGRAMS[name]
    path = folder / f'{name}.chyp'
    path.write_text(HELP + (DEEP if name == 'deep' else '') + main + '\n')
    carried, code = compiled(path)
    assert carried == troubles
    # one message less than comparisons: the last one needs no question
    assert len(re.findall(r'^\.?L?complain\S*:\n\tcmpq', code, re.M)) == max(len(troubles) - 1, 0)
    for args, k in runs.items():
        r = subprocess.run([folder / 'build' / name, *map(str, args)], capture_output=True, text=True, timeout=30)
        assert (r.returncode, r.stderr) == (1, MESSAGES[k] + '\n'), args


@pytest.mark.parametrize('name, troubles', [('fact', {1, 2, 3, 8}), ('fib', {1, 2, 3, 4, 8}), ('lists', {1, 2, 3, 5, 8}), ('reverse', {1, 2, 3, 4, 5, 8}),
                                            ('square', {1, 2, 3, 7, 8}), ('steps', {1, 2, 3, 4, 5, 6, 7, 8})])
def test_examples(folder, name, troubles):
    (folder / f'{name}.chyp').write_text((EXAMPLES / f'{name}.chyp').read_text())
    carried, code = compiled(folder / f'{name}.chyp')
    assert carried == troubles
    # and read from the assembly, whatever the compiler thought: every reason that is loaded has its message
    loaded = {int(n) for n in re.findall(r'movq\t\$(\d+), %rdx\n\tret', code)} - {0}
    assert loaded <= carried


def test_a_forgotten_trouble_is_noticed(folder, monkeypatch):
    """The tests above are not empty: a compiler that forgets one of the troubles fails them."""
    found = native.Compiler.found_troubles
    monkeypatch.setattr(native.Compiler, 'found_troubles', lambda self: found(self) - {3})
    (folder / 'fact.chyp').write_text((EXAMPLES / 'fact.chyp').read_text())
    carried, code = compiled(folder / 'fact.chyp')
    assert 3 not in carried and re.search(r'movq\t\$3, %rdx\n\tret', code)


def test_two_compiles_in_one_folder(tmp_path, monkeypatch):
    """Another `compile` makes the links in build/ between our look and our own link: that is no mistake."""
    from byssus.x86 import build
    (tmp_path / 'a.chyp').write_text('')
    (tmp_path / 'build').mkdir()
    really = build.os.symlink

    def twice(target, link):
        really(target, link)            # the other one was first
        really(target, link)
    monkeypatch.setattr(build.os, 'symlink', twice)
    build.link_sources(str(tmp_path), str(tmp_path / 'build'), [str(tmp_path / 'a.chyp')])
    assert sorted(p.name for p in (tmp_path / 'build').iterdir()) == ['a.chyp', 'lib']


def test_a_file_that_is_nested_too_deeply(tmp_path):
    from byssus.loader import parse_file
    (tmp_path / 'a.chyp').write_text('def a = ' + '(' * 3000 + 'id' + ')' * 3000 + '\n')
    before = sys.getrecursionlimit()
    sys.setrecursionlimit(1000)          # Python's own, as for a user. Other tests raise it
    try: [(_, _, why)] = parse_file(str(tmp_path / 'a.chyp')).errors
    finally: sys.setrecursionlimit(before)
    assert why.startswith('Nested too deeply') and 'cyclic' not in why


def test_a_name_that_the_library_has(tmp_path, capsys):
    """`sub_zero` is a rule of lib/x86, so no theorem can have that name."""
    (tmp_path / 'a.s').write_text('f:\n\tmovq %rdi, %rax\n\tsubq $0, %rax\n\tret\ng:\n\tmovq %rdi, %rax\n\tret\n')
    command = ['equal', str(tmp_path / 'a.s'), 'f', str(tmp_path / 'a.s'), 'g', '--dir', str(tmp_path), '--as']
    assert main([*command, 'sub_zero']) == 1
    said = ''.join(capsys.readouterr())
    assert 'needs the name sub_zero, which something that it imports has already; choose another name' in said and 'report this' not in said
    assert main([*command, 'other']) == 0
    assert main(['optimize', str(tmp_path / 'a.s'), 'f', '--as', 'add']) == 1
    assert 'needs the name add, which' in ''.join(capsys.readouterr())
