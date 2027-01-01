"""The rules that say which instruction `byssus optimize` writes for what."""
import os
import re
import shutil

import pytest

from byssus.cli import main
from byssus.loader import Translator, load
from byssus.rewriter import names
from byssus.runtime import Runtime, _poke
from byssus.specialize import PRELUDE
from edges import EDGES

HERE = os.path.dirname(os.path.abspath(__file__))

MEMORY = 0
for at in range(-8, 24, 8):
    MEMORY = _poke(((at, 8), 0x1122334455667788 * (at + 9)), MEMORY)       # where the small edges point to


@pytest.fixture
def work(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    shutil.copy(os.path.join(HERE, 'compiled', 'O1.s'), tmp_path / 'in.s')
    return tmp_path


def instead(text, name, new):
    """the text with other words in place of the law `name`, with its proof if it has one"""
    out, n = re.subn(rf'^(?:rule|rewrite) {name} :.*\n(?:  = .*\n)*', new, text, flags=re.M)
    assert n == 1
    return out


def test_rules_at_the_edges_of_64_bits():
    """`byssus check` tries small numbers. These are where the processor wraps."""
    prog = load(os.path.join(PRELUDE, 'x86/pick.chyp'))
    assert prog.errors == []
    rt, tr = Runtime(prog), Translator(prog)
    tr.kinds()
    tr.comp_branch.setdefault('?', -1)
    count = 0
    for name, rule in prog.state.rules.items():
        file = os.path.basename(prog.state.where.get(name, ('', 0))[0])
        if file != 'pick.chyp' and not (file == 'pick_checked.chyp' and name.startswith('pick_') and all(b.startswith('x86_') for b in names(rule.lhs))):
            continue
        left, right = tr.translate('?', rule.lhs), tr.translate('?', rule.rhs)
        n = len(rule.lhs.inputs())
        for a in EDGES:
            for b in EDGES if n > 1 else [0]:
                args = [a, MEMORY, b][:n] if 'load' in name else [a, b, 5, 6][:n]
                x = args[-1]
                for v in reversed(args[:-1]):
                    x = (v, x)
                assert rt.run_code(left, x) == rt.run_code(right, x), (name, args)
        count += 1
    assert count > 45


def test_a_wrong_rule_is_caught_when_the_assembly_is_read_back(work, capsys):
    rules = work / 'lib' / 'x86/arithmetic/pick_checked.chyp'
    rules.write_text(instead(rules.read_text(), 'pick_mul64', 'rule pick_mul64 : x86_mul64 = sw ; x86.addq ; answer\n'))
    assert main(['optimize', str(work / 'in.s'), 'power', '2', '--as', 'fast']) == 1
    assert 'does not mean the same' in capsys.readouterr().out
    assert not (work / 'fast.s').exists()


def test_a_wrong_rule_for_optimizing_is_caught(work, capsys):
    rules = work / 'lib' / 'x86/arithmetic/optimize.chyp'
    rules.write_text(instead(rules.read_text(), 'mul_one_l', 'rule mul_one_l : n.1 * id ; x86_mul64 = del ; n.0\n'))
    assert main(['optimize', str(work / 'in.s'), 'power', '2', '--as', 'fast']) == 1
    out = capsys.readouterr().out
    assert 'x86/arithmetic/optimize.chyp:5: rule mul_one_l is false' in out and 'please report' not in out
    assert not (work / 'fast.s').exists()


def test_without_a_rule_nothing_is_written(work, capsys):
    rules = work / 'lib' / 'x86/arithmetic/pick_checked.chyp'
    rules.write_text(instead(rules.read_text(), 'pick_mul64', ''))
    assert main(['optimize', str(work / 'in.s'), 'power', '2', '--as', 'fast']) != 0
    out = capsys.readouterr()
    assert 'x86_mul64' in out.out + out.err
    assert not (work / 'fast.s').exists()
