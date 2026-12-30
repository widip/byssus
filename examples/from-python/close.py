"""A definition of a .chyp file as a Chyp program that stands alone: the supercompiler of byssus runs it with nothing known, so
the names of other definitions go away. Names of the functions that it makes become texts, such as ('power', 1)."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'python'))
from letters import letters
from byssus.specialize import with_supercompiler
from byssus.values import Name


def alone(v):
    if type(v) is not tuple:
        return letters(v.name.replace('.', '_')) if type(v) is Name else v
    if v[0] == 'if' and type(v[1]) is tuple and type(v[1][1]) is tuple and type(v[1][1][1]) is tuple:
        test, (yes, (no, _)) = v[1]                  # _ is where the sides came from, which only proofs need
        return ('if', (alone(test), (alone(yes), (alone(no), 0))))
    return (alone(v[0]), alone(v[1]))


def close(rt, name):
    code = ('seq', (('op', 'snd'), rt.quotes[name]))
    return alone(rt.run_code(('call', Name('supercompiler.smix')), (code, 0)))
