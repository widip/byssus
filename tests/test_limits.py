"""examples/limits: the boxes that make a counterexample for any claim, run on real claims, and what their proofs take on trust."""
import glob
import os
import random
import re
import signal
import sys

import pytest

from byssus.check import check_file
from byssus.loader import load
from byssus.runtime import Runtime
from byssus.specialize import PRELUDE
from byssus.values import Name

LIMITS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'examples', 'limits')
CLAIMED = """
gen n.2 : 0 -> 1
def always.no = del ; quote.pure.no
def knows.always = fst ; quote.always * id ; pure.equal             # yes for the program `always`, and no for all others
def even.input = snd ; (id * n.2 ; mod) * quote.pure.no * quote.pure.yes ; ite     # looks only at the input
def forever = quote.liar.program * id ; run                         # never answers
def liar.program = liar * id ; run
def on.zero = id * quote.with.zero ; sw ; comp                      # a program on (p . x) -> one on p
def with.zero = id * n.0 ; cons
def equal.pair = unpair ; pure.equal                           # two programs do the same if they are written the same
# to test the rule `cases`
def first = fst
def stops.on.yes = unpair ; says.yes * id ; id * quote.first * quote.forever * id ; pure.ite * id ; run
def stops.on.no = unpair ; flip * id ; id * quote.first * quote.forever * id ; pure.ite * id ; run
# A system of proofs that is right. A proof of "p answers yes on every n" is: 0, if p is `always`; or any value v, if p is `always` with v filled in
def system = copy ; (fst ; quote.always * id ; pure.equal) * (unpair ; sw ; (quote.always * id ; pev) * id ; pure.equal) ; pure.or
def fill = pev
def kleene.fix = fixpoint
def same.value = pure.equal
def choose = pure.ite
"""


def program(folder):
    """The definitions of all the files together, without those about a claim that is only a name there."""
    text, claims = '', {'P', 'other.P', 'G', 'u.diagonal'}
    for f in ('truth', 'against', 'halting', 'rice', 'same'):
        with open(f'{LIMITS}/{f}.chyp') as file:
            source = file.read()
        text += ''.join(m[0] + '\n' for m in re.finditer(r'^def (\S+) .*$', source, re.M) if m[1] not in claims and not m[1].endswith('.f'))
        if f == 'truth':
            left, right = re.search(r'^rule cases : (.*)\n  = (.*)$', source, re.M).groups()
    text += CLAIMED + f'def cases.left = {left}\ndef cases.right = {right}\n'
    quotes = sorted(set(re.findall(r'quote\.[\w.]+', text)) - {'quote.pure.yes', 'quote.pure.no'})
    (folder / 'lib').symlink_to(PRELUDE)
    (folder / 'a.chyp').write_text('import lib.machine.unique\n' + ''.join(f'gen {q} : 0 -> 1\n' for q in quotes) + text)
    prog = load(str(folder / 'a.chyp'))
    assert not prog.errors, prog.errors
    return Runtime(prog)


@pytest.fixture(scope='module', autouse=True)
def rt(tmp_path_factory):
    global RT
    RT = program(tmp_path_factory.mktemp('limits'))


@pytest.fixture(autouse=True)
def not_too_deep():
    before = sys.getrecursionlimit()
    sys.setrecursionlimit(2500)          # Python 3.10 crashes in deeper recursions without an error, and other tests raise the limit
    yield
    sys.setrecursionlimit(before)


class Slow(Exception):
    pass


def ends(fn, seconds):
    """(True, answer), or (False, None) when there is none in this time"""
    def stop(*_): raise Slow()
    old = signal.signal(signal.SIGALRM, stop)
    try:
        try:
            signal.setitimer(signal.ITIMER_REAL, seconds)
            return True, fn()
        except RecursionError: return False, None
        finally: signal.setitimer(signal.ITIMER_REAL, 0)
    except Slow: return False, None                 # also when the time is over while the RecursionError is on its way
    finally: signal.signal(signal.SIGALRM, old)

Q = lambda n: ('call', Name(n))
YES, NO = Q('pure.yes'), Q('pure.no')
call = lambda f, *a: RT.call(f, list(a))
run = lambda p, x: RT.run_code(p, x)
other = lambda v: NO if v == YES else YES
CLAIMS = ['always', 'always.no', 'knows.always', 'even.input', 'equal.pair', 'system']     # programs that always answer
INPUTS = [0, 1, 2, 7, (3, 4), YES, Q('always')]


def values(n, seed=0):
    r = random.Random(seed); names = [Q(c) for c in CLAIMS] + [YES, NO, 0, 1, 5, ('op', 'fst'), ('id', 0), call('liar')]
    def v(d): return r.choice(names) if d == 0 or r.random() < .6 else (v(d - 1), v(d - 1))
    return [v(3) for _ in range(n)]


# ------------------------------------------------------------ the constructions, on real candidates
@pytest.mark.parametrize('c', CLAIMS)
def test_a_claim_is_wrong_about_its_program(c):
    p = call('unlike', Q(c))
    for x in INPUTS: assert run(p, x) == other(run(Q(c), (p, x)))


@pytest.mark.parametrize('h', CLAIMS)
def test_halting(h):
    p = call('halts.unlike', Q(h))
    for x in INPUTS:
        says = run(Q(h), (p, x)) == YES
        done, answer = ends(lambda: run(p, x), 0.2 if says else 30)
        assert done != says                     # it ends exactly when h says that it does not
        if done: assert answer == YES


def test_both_answers_occur():
    says = {run(Q(h), (call('halts.unlike', Q(h)), x)) for h in CLAIMS for x in INPUTS}
    assert says == {YES, NO}


def test_a_claim_that_never_answers():
    assert not ends(lambda: run(Q('forever'), 0), 0.2)[0]
    assert not ends(lambda: run(call('halts.unlike', Q('forever')), 0), 0.2)[0]


@pytest.mark.parametrize('q', ['always', 'always.no', 'knows.always'])
def test_rice(q):
    a, b = Q('always'), Q('always.no')
    ask = lambda p: run(Q(q), (p, 0))
    p = call('swapped', call('on.zero', Q(q)), a, b)
    picked = b if ask(p) == YES else a
    for x in INPUTS: assert run(p, x) == run(picked, x)                          # the same behaviour
    if q == 'knows.always': assert ask(a) == YES and ask(b) == NO and ask(p) != ask(picked)   # and another answer


@pytest.mark.parametrize('e', CLAIMS)
def test_same(e):
    p = call('same.unlike', Q(e))
    for x in INPUTS: assert (run(p, x) == run(Q('always'), x)) == (run(Q(e), (p, Q('always'))) != YES)


def test_goedel_for_a_system_that_is_right():
    s = Q('system'); g = call('unlike', s)
    tried = values(3000)
    # it does prove things, and only true ones
    assert run(s, (Q('always'), 0)) == YES and run(s, (call('fill', Q('always'), 5), 5)) == YES
    for n in tried[:300]:
        for p in [*tried[:40], call('fill', Q('always'), n)]:
            if run(s, (p, n)) == YES: assert all(run(p, m) == YES for m in INPUTS)
    # G is true, and none of these is a proof of it
    assert all(run(g, n) == YES and run(s, (g, n)) == NO for n in tried)


def test_goedel_for_a_system_that_is_wrong():
    g = call('unlike', Q('even.input'))         # 2 is a "proof" of everything
    assert run(Q('even.input'), (g, 2)) == YES and run(g, 2) == NO


# ------------------------------------------------------------ the proofs, and what they take on trust
@pytest.mark.parametrize('name, trust', [
    ('truth', ''), ('against', ''), ('halting', ''), ('same', ''), ('total_evaluator', 'copy_u_run del_u_run del_u'),
    ('rice', 'copy_q_run del_q_run a_has_it b_has_not del_q del_a del_b'),
    ('goedel', 'copy_c_run del_c_run c_is_right r_is_right del_c del_r del_w'),
    ('goedel2', 'and_not prove_and prove_prove g_says del_prove del_g')])
def test_proofs(name, trust):
    """Only what the theorem says about a claim is taken on trust, and that the claim is a program that ends."""
    report = check_file(f'{LIMITS}/{name}.chyp')
    assert report.ok and report.proofs and sorted(report.assumed) == sorted(trust.split())


def test_all_files_are_tested():
    names = {os.path.basename(f)[:-5] for f in glob.glob(f'{LIMITS}/*.chyp')}
    assert names == set('truth against halting same total_evaluator rice goedel goedel2'.split())


# ------------------------------------------------------------ the rules that the proofs assume
def test_equal_and_truth():
    vs = values(150)
    for a in vs:
        assert call('same.value', a, a) == YES
        for b in vs[:50]:
            e = call('same.value', a, b)
            assert e in (YES, NO) and (e == YES) == (a == b)
            assert call('same.value', e, YES) == e and call('choose', e, YES, NO) == e


def test_partial_evaluation_and_fix():
    for p in CLAIMS:
        for y in INPUTS:
            for x in INPUTS: assert run(call('fill', Q(p), y), x) == run(Q(p), (y, x))
    for g in CLAIMS:
        f = call('kleene.fix', Q(g))
        for x in INPUTS: assert run(f, x) == run(Q(g), (f, x))


def test_two_cases():
    """`cases`, with the boxes of the file, on programs that always end, that end for one truth value, and that never end"""
    for f in [Q(c) for c in CLAIMS] + [Q('first'), 0, 5]:
        for b in (YES, NO, 0, 7, (1, 2)):
            for x in (0, 1, (3, 4)):
                assert call('cases.left', f, b, x) == call('cases.right', f, b, x)
    for f in ('stops.on.yes', 'stops.on.no', 'forever'):              # both sides run both cases, so neither side ends
        for b in (YES, NO):
            for side in ('cases.left', 'cases.right'):
                assert not ends(lambda: call(side, Q(f), b, 1), 0.1)[0]
    for f, b in (('stops.on.yes', YES), ('stops.on.no', NO)):
        assert run(Q(f), (b, (7, 1))) == 7


def test_goedel2_conditions_can_hold():
    """Statements are sets of worlds, and `prove a` is where a holds in all worlds below (Kripke). All conditions hold there, and
    the system is consistent in some world, so goedel2.chyp is about something."""
    for n in range(1, 7):
        rng = random.Random(n)
        for _ in range(6):
            below = [{v for v in range(w) if rng.random() < .5} for w in range(n)]
            for w in range(n):                                   # make it transitive
                for v in sorted(below[w]): below[w] |= below[v]
            all_ = range(1 << n); full = (1 << n) - 1
            prove = [sum(1 << w for w in range(n) if all(a >> v & 1 for v in below[w])) for a in all_]
            assert all(prove[a & b] == prove[a] & prove[b] for a in all_ for b in all_)
            assert all(prove[prove[a]] & prove[a] == prove[a] for a in all_)
            gs = [g for g in all_ if g == full & ~prove[g]]
            assert gs == [full & ~prove[0]]                      # one sentence, and it is "consistent"
            assert prove[gs[0]] == prove[0]                      # the theorem
    assert prove[0] != full
