"""Three definitions that call each other in turns: what one gives is only known when the others are. While that was found out, the compiler
kept functions that called ones which it had only supposed, so it stopped with StopIteration, or with "compiled for another version"."""
import shutil
import subprocess

from byssus.specialize import PRELUDE
from byssus.x86.build import compile_program

TURNS = '''import lib.process
gen n.3 : 0 -> 1
gen quote.turn.begin.now : 0 -> 1
gen quote.turn.begin.on : 0 -> 1
gen turn.loop : 2 -> 1
gen turn.begin : 2 -> 1
gen turn.digits : 3 -> 1
let turn.say = print ; snd                                    # number, world -> world
let turn.two = copy ; fst * snd
# z, world -> (z . world)
def turn.loop = copy * id ; id * copy * id ; sw[2, 0, 1] * id ; id * turn.digits ; cons
# y, world -> (number . world)
def turn.begin.on = copy * n.3 ; id * sw ; fst * id * snd ; copy * id * id ; sw[1, 2, 0] * id ; add * turn.say ; turn.loop ; turn.two ; cons
def turn.begin.now = turn.two ; cons
def turn.begin = n.0 * quote.turn.begin.now * copy * quote.turn.begin.on * id ; id * sw * sw * id ; lt * id * id * cons ; ite * id ; run
# a, y, world -> world
def turn.digits = sw * id ; id * n.1 * turn.say ; sub * id ; turn.begin ; turn.two ; turn.say
def main = one.argument ; turn.loop ; unpair ; print
'''


def turned(z, printed):
    def loop(z):
        digits(z, z)
        return z

    def begin(y):
        if y > 0:
            return y
        printed.append(y)
        return loop(y + 3)

    def digits(a, y):
        printed.append(a)
        printed.append(begin(y - 1))
    printed.append(loop(z))
    return printed


def test_functions_that_call_each_other_in_turns(tmp_path):
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    (tmp_path / 'turns.chyp').write_text(TURNS)
    compile_program(str(tmp_path / 'turns.chyp'))
    for z in (-7, -2, -1, 0, 1, 2, 5, 77):
        r = subprocess.run([tmp_path / 'build' / 'turns', str(z)], capture_output=True, text=True, timeout=30)
        assert (r.returncode, r.stderr, [int(n) for n in r.stdout.split()]) == (0, '', turned(z, []))
