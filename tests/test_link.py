import inspect
import os
import subprocess
import sys

import pytest

from byssus import Disagree, LinkError, backend, chyp

BASICS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'basics')
POWER = f'{BASICS}/power.chyp'


@chyp('../examples/basics/power.chyp')
def power(n, x):
    return x * power(n - 1, x) if n > 0 else 1


@chyp('../examples/basics/power.chyp', 'power', n=5)
def fifth(n, x):
    """x to the 5."""
    return x**n


def test_call():
    assert power(5, 3) == power(x=3, n=5) == fifth(3) == fifth(x=3) == 243
    assert list(inspect.signature(fifth).parameters) == ['x'] and fifth.__doc__ == 'x to the 5.'
    with pytest.raises(TypeError):
        power(5)
    with pytest.raises(TypeError):
        power(5, 1.5)


def test_path_is_relative_to_the_python_file(tmp_path):
    r = subprocess.run([sys.executable, f'{BASICS}/linked.py'], cwd=tmp_path, capture_output=True, text=True)
    assert r.stdout == '243 243 243\n', r.stderr


def test_lists_and_depth(tmp_path):
    (tmp_path / 'lib').symlink_to(os.path.abspath(f'{BASICS}/lib'))
    (tmp_path / 'sum.chyp').write_text('''import lib.run
gen total : 1 -> 1
gen quote.more : 0 -> 1
gen quote.none : 0 -> 1
def none = del ; n.0
def more = copy ; fst * (snd ; total) ; add
def total = copy ; (pairp * quote.more * quote.none ; ite) * id ; run
''')

    @chyp(str(tmp_path / 'sum.chyp'))
    def total(items):
        return sum(items)
    assert total([1, 2, 3]) == 6 and total([]) == 0
    assert total(list(range(20000))) == sum(range(20000))


def test_mistakes():
    def same(n, x):
        return x**n
    def one(x):
        return x
    def empty(n, x): ...
    def told(n, x):
        """Says what it does, and does nothing."""
    cases = [
        (chyp('missing.chyp'), same, 'no file'),
        (chyp(POWER), same, 'does not define same'),
        (chyp(POWER, 'power'), one, 'takes 2'),
        (chyp(POWER, 'power'), empty, 'write the body in Python'),
        (chyp(POWER, 'power'), told, 'write the body in Python'),
        (chyp(POWER, 'power', x=5), same, 'first parameters'),
        (chyp(POWER, 'power', n=5, x=5), same, 'at least one'),
    ]
    for link, fn, message in cases:
        with pytest.raises(LinkError, match=message):
            link(fn)


def test_both_run_and_are_compared():
    asked = []

    @chyp(POWER, 'power')
    def wrong(n, x):
        """Right up to the 3rd power."""
        asked.append(n)
        return x * wrong(n - 1, x) if 0 < n < 4 else 1
    with backend('both'):
        assert wrong(3, 2) == 8 and asked == [3, 2, 1, 0]          # it calls itself in Python, not in chyp
        with pytest.raises(Disagree, match='gives 16, and Python 1'):
            wrong(4, 2)
    with backend('python'):
        assert wrong(4, 2) == 1
    with backend('chyp'):
        asked.clear()
        assert wrong(4, 2) == 16 and not asked
    with pytest.raises(LinkError), backend('fortran'):
        pass


def test_answers_are_converted():
    @chyp(POWER, 'power', (len, str))
    def lengths(n, x):
        return str(len(x) ** len(n))
    with backend('both'):
        assert lengths('ab', 'abc') == '9'

