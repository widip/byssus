"""Translate a program, with the Chyp programs kappa and chi.

    python translate.py FILE.py                    Python -> Chyp definitions, to read. What it does not know, it refuses: line and reason
    python translate.py FILE.chyp NAME            Chyp -> Python, one definition and all that it uses
Both check that the way back gives the same program."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
from close import close, with_supercompiler
from byssus.loader import load
from byssus.python import front
from byssus.python.letters import letters, text
from byssus.runtime import Runtime, _eq, deeply


def main():
    rt = Runtime(load(os.path.join(here, 'isomorphism.chyp')))
    file = sys.argv[1]
    if file.endswith('.py'):
        source = front.read(file)
        try: chyp = front.translate(source, file)
        except front.Refused as e: sys.exit(f'{e}\nNothing was translated.')
        # a file without print and with functions only is small Python itself, or nearly: there and back
        y = letters(front.small(source, file)[1] if 'import lib.process' in chyp else source)
        x = rt.call('chi', [y])
        assert _eq(rt.call('kappa', [x]), y)
        print(chyp, end='')
    else:
        x = close(with_supercompiler(load(file)), sys.argv[2]); y = rt.call('kappa', [x])
        assert _eq(rt.call('py.closed', [x]), x), 'it uses words that the translator does not have'
        assert _eq(rt.call('chi', [y]), x)
        print(text(y))


if __name__ == '__main__':
    if len(sys.argv) != (2 if sys.argv[1:] and sys.argv[1].endswith('.py') else 3): sys.exit(__doc__)
    deeply(main)
