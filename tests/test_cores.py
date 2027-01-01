"""What is shared over the processors gives the same as on one."""
import os
import shutil
import signal
import sys

import pytest

from byssus.cli import main
from byssus.specialize import PRELUDE
from byssus.x86 import build, cores, meaning

EXAMPLES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'examples', 'native')
on_linux = pytest.mark.skipif(sys.platform != 'linux', reason='only shared on Linux')


@on_linux
def test_in_their_order_and_what_they_raise(monkeypatch):
    monkeypatch.setattr(os, 'cpu_count', lambda: 3)
    here = os.getpid()
    found = cores.side_by_side([lambda i=i: (i, os.getpid()) for i in range(20)])
    assert [i for i, _ in found] == list(range(20)) and here not in {p for _, p in found}
    with pytest.raises(ZeroDivisionError):
        cores.side_by_side([lambda: 1, lambda: 1 // 0])


@on_linux
def test_goes_on_alone_when_a_process_is_stopped(monkeypatch):
    """As the system does when there is no memory left."""
    monkeypatch.setattr(os, 'cpu_count', lambda: 2)
    here = os.getpid()

    def stopped():
        if os.getpid() != here:
            os.kill(os.getpid(), signal.SIGKILL)
        return 'done'
    assert cores.side_by_side([stopped, lambda: 2, lambda: 3]) == ['done', 2, 3]


@pytest.fixture
def steps(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    shutil.copy(os.path.join(EXAMPLES, 'steps.chyp'), tmp_path)
    return tmp_path / 'steps.chyp'


def test_a_shared_program_is_the_same(steps, monkeypatch, capsys):
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    seen = []
    for many in (10**9, 0):
        monkeypatch.setattr(build, 'MANY_FUNCTIONS', many)
        main(['compile', str(steps)])
        made = steps.parent / 'build'
        seen.append((capsys.readouterr().out, (made / 'steps.s').read_text(), (made / 'steps_picked.chyp').read_text()))
    assert seen[0] == seen[1] and 'compared with the source' in seen[0][0]


def test_a_shared_program_that_differs_is_refused(steps, monkeypatch, capsys):
    """The first difference is the one that is told, whichever share it is in."""
    monkeypatch.setattr(build, 'check_picked', lambda *a: 0)
    compare = meaning.Same.compare

    def wrong(self):
        compare(self)
        if self.f.label in labels[-3:]:
            raise meaning.Differs(f'made wrong: {self.f.label}')
    labels = []
    looked = build.looked_over
    monkeypatch.setattr(build, 'looked_over', lambda c, target: labels.extend(f.label for f in c.functions.values()) or looked(c, target))
    monkeypatch.setattr(meaning.Same, 'compare', wrong)
    monkeypatch.setattr(meaning, 'tried', lambda piece: None)
    monkeypatch.setattr(meaning.Same, 'cuts', lambda self: False)
    for many in (10**9, 0):
        labels.clear()
        monkeypatch.setattr(build, 'MANY_FUNCTIONS', many)
        assert main(['compile', str(steps)]) != 0
        told = ''.join(capsys.readouterr())
        assert f'made wrong: {labels[-3]}' in told and not (steps.parent / 'build' / 'steps').exists()
