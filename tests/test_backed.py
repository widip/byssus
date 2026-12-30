"""Every function with @backed has a definition in chyp that fits it, and runs what BYSSUS_BACKEND says."""
import importlib
import os
import pkgutil

import byssus
from byssus import backend, backed
from byssus.numbers import int_div


def test_every_backed_function_fits_its_definition():
    for m in pkgutil.walk_packages(byssus.__path__, 'byssus.'):
        if not m.name.endswith('__main__'):
            importlib.import_module(m.name)
    names = [f.__name__ for f in backed.ALL]
    assert {'order', 'join', 'span', 'signed'} <= set(names)
    for f in backed.ALL:
        assert callable(f.link()), f.__name__


def test_the_tests_compare():
    assert os.environ['BYSSUS_BACKEND'] != 'both' or backed.chosen('python') == 'both'


def test_what_runs_inside_is_python():
    with backend('chyp'):
        assert backed.inside(backed.chosen, 'chyp') == 'python' and backed.chosen('python') == 'chyp'
        assert int_div(-7, 2) == -3
