"""lib/x86/shift/derived/: the rules of lib/x86/shift/optimize.chyp that were assumed, two shifts that are joined, proved for words of any size and then for
the sizes of x86-64."""
import os
import re

from byssus.check import check_file
from byssus.kernel.matcher import find_iso
from byssus.loader import load
from byssus.specialize import PRELUDE

RULES = ['join_or64', 'join_add64', 'join_xor64', 'join_or32', 'join_add32', 'join_xor32']


def path(name):
    return os.path.join(PRELUDE, name + '.chyp')


def test_every_assumed_rule_is_proved_and_says_the_same():
    proofs = check_file(path('x86/shift/derived/optimize'))
    assert proofs.ok and not proofs.assumed, (proofs.errors, proofs.assumed)
    assert set(RULES) <= {p.name for p in proofs.proofs}
    with open(path('x86/shift/optimize')) as f:
        assert re.findall(r'(?m)^rule (\S+)', f.read()) == RULES
    given, proved = load(path('x86/shift/optimize')).state, load(path('x86/shift/derived/optimize')).state
    for name in RULES:
        a, b = given.rules[name], proved.rules[name]
        assert find_iso(a.lhs, b.lhs) and find_iso(a.rhs, b.rhs), name


def test_what_is_assumed_there_is_about_fixed_numbers():
    with open(path('x86/shift/derived/optimize')) as f:
        text = f.read()
    assert all(re.match(r'(fact\.\w+|dup_n\.\d+|drop_n\.\d+)$', n) for n in re.findall(r'(?m)^rule (\S+)', text))
    for line in re.findall(r'(?m)^rule fact\.(\w+) ', text):
        box, a, b = line.split('_')
        answer = int(re.search(rf'(?m)^rule fact\.{line} .* = n\.(\d+)$', text)[1])
        a, b = int(a), int(b)
        assert answer == {'lt': lambda: a < b, 'eq': lambda: a == b, 'mul': lambda: a * b, 'shl': lambda: a << b, 'sub': lambda: a - b, 'mod': lambda: a % b}[box]()


def test_no_size_is_written_in_the_general_file():
    with open(path('machine/derived/joins')) as f:
        assert not re.search(r'\bn\.(8|16|31|32|63|64)\b|x86_', re.sub(r'#.*', '', f.read()))
