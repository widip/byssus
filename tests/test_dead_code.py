"""What a compiled program does not carry: checks that can't fail, messages for them, and numbers that nobody reads."""
import itertools
import re
import shutil
import subprocess

import pytest

from byssus.cli import PRELUDE
from byssus.x86 import build, write
from byssus.x86.build import compile_program
from byssus.x86.moves import PARTS, SPANS, span
from byssus.x86.program import reads
from byssus.x86.readback import Differs, read_back
from edges import HIGH, LOW, ask

HEAD = """import lib.process
gen n.m1 : 0 -> 1
gen n.32 : 0 -> 1
gen n.2147483648 : 0 -> 1
gen n.4294967295 : 0 -> 1
gen n.8589934591 : 0 -> 1
gen n.9223372036854775807 : 0 -> 1
def clib.c.abs = del * n.m1 * id
def by.hand = id * n.4294967295 ; band ; id * n.2147483648 ; bxor ; id * n.2147483648 ; sub
def by.wrap = n.32 * id ; wrap
"""
FROM_C = 'def main = one.argument ; id * unpair ; clib.c.abs * id ; {} * cons ; print'


@pytest.fixture
def made(tmp_path, monkeypatch):
    """Compile a main -> its instructions, and a way to run it."""
    shutil.copytree(PRELUDE, tmp_path / 'lib')
    seen = []
    real = build.translated
    monkeypatch.setattr(build, 'translated', lambda *a, **k: seen.append(real(*a, **k)) or seen[-1])

    def compiled(main):
        path = tmp_path / 'it.chyp'
        path.write_text(HEAD + main + '\n')
        compile_program(str(path))
        code = (path.parent / 'build' / 'it.s').read_text()
        lines = [l.strip() for l in code.splitlines() if re.match(r'\t[a-z]', l)]

        def run(*args):
            return subprocess.run([run.program, *map(str, args)], capture_output=True, text=True, timeout=30)
        run.program = path.parent / 'build' / 'it'
        return lines, run, (seen[-1], code)
    return compiled


def test_a_program_that_cannot_fail(made):
    lines, run, _ = made('def main = no.arguments ; exit.zero')
    assert lines == ['call\tenter', 'movq\t%rax, %rdi', 'movq\t$60, %rax', 'syscall', 'movq\t$0, %rax', 'ret']
    assert run(1, 2).returncode == 0


def test_hello(made):
    lines, run, (_, text) = made('gen s.hello : 0 -> 1\ndef main = no.arguments ; s.hello * id ; print.text')
    assert 'does not fit' not in text and 'cannot be written' in text
    assert 'movq\t%rsp, %rdi' not in lines and 'went_well' not in text
    assert not any(l.startswith('jo') for l in lines)
    assert run().stdout == 'hello\n'
    with open('/dev/full', 'w') as full:
        r = subprocess.run([run.program], stdout=full, stderr=subprocess.PIPE, text=True)
    assert (r.returncode, r.stderr) == (1, 'the output cannot be written\n')


@pytest.mark.parametrize('name', ['by.hand', 'by.wrap'])
def test_an_int_of_c(made, name):
    lines, run, (_, text) = made(FROM_C.format(name))
    main = text[text.index('\tabs\n'):text.index('.Lprint:')]
    assert '\tjo\t' not in main
    assert main.count('$2147483648') == (name == 'by.hand') and main.count('movslq') == (name == 'by.wrap')
    for n in (0, 5, -5, 2**31 - 1, -2**31, 2**32 + 7):
        low = (n + 2**31) % 2**32 - 2**31
        wanted = (abs(low) + 2**31) % 2**32 - 2**31
        assert run(n).stdout == f'{wanted}\n', n


@pytest.mark.parametrize('bits', [8, 16, 32])
def test_the_lower_part(made, bits):
    _, run, _ = made((f'gen n.{bits} : 0 -> 1\n' if bits != 32 else '') + f'def main = one.argument ; (n.{bits} * id ; wrap) * id ; print')
    for n in (0, 1, -1, HIGH, LOW, *ask('word.limits', bits), *ask('word.beyond', bits)):
        assert run(n).stdout == f'{(n + 2**(bits - 1)) % 2**bits - 2**(bits - 1)}\n', n


def test_a_check_that_can_fail_stays(made):
    """One more bit, or a number that is not cut, and the sum may not fit."""
    lines, run, _ = made('def main = one.argument ; (id * n.8589934591 ; band ; id * n.9223372036854775807 ; add) * id ; print')
    assert any(l.startswith('jo') for l in lines)
    assert run(0).stdout == f'{2**63 - 1}\n' and run(1).stderr == 'a number does not fit in 64 bits\n'


USES_BOTH = """gen quote.half : 0 -> 1
def half = unpair ; (id * n.9223372036854775807 ; add) * id ; cons
def main = one.argument ; quote.half * id * id ; checked ; unpair3 ; {} ; print"""


def test_what_a_stopped_function_gives_is_0(made):
    """The answer is used on both sides here, so it has to be made 0 after a stop."""
    _, run, _ = made(USES_BOTH.format('add * id'))
    assert run(1).stdout == '3\n' and run(-1).stdout == f'{2**63 - 2}\n'


def test_span():
    """What `span` says, against all numbers of a few small ranges."""
    ends = [(a, b) for a in (-5, -1, 0, 3) for b in (-1, 0, 2, 6) if a <= b]
    do = {'x86.andq': lambda s, d: s & d, 'x86.orq': lambda s, d: s | d, 'x86.xorq': lambda s, d: s ^ d, 'x86.addq': lambda s, d: s + d,
          'x86.subq': lambda s, d: d - s}
    assert set(do) | set(PARTS) == set(SPANS)
    for box, f in do.items():
        for x, y in itertools.product(ends, ends):
            if r := span(box, x, y):
                assert all(r[0] <= f(s, d) <= r[1] for s in range(x[0], x[1] + 1) for d in range(y[0], y[1] + 1)), (box, x, y)
    top = 2**63 - 1
    assert span('x86.addq', (0, 1), (0, top)) is None and span('x86.subq', (0, 1), (-2**63, 0)) is None
    assert span('x86.andq', None, (0, 7)) == (0, 7) and span('x86.andq', None, (-8, 7)) is None and span('x86.orq', None, (0, 7)) is None


def test_the_assembly_is_still_compared(made, monkeypatch):
    """A compiler that leaves out too much is noticed when its assembly is read back."""
    _, _, (c, text) = made('def main = one.argument ; (id * n.4294967295 ; add) * id ; print')
    with pytest.raises(Differs):                 # argc is needed here
        read_back(c, text.replace('\tmovq\t%rsp, %rdi\n', '', 1))
    monkeypatch.setattr(write.Writer, 'fits', lambda self, b, box, args: True)
    with pytest.raises(Exception, match='does not check that|fit'):
        made('def main = one.argument ; (id * n.4294967295 ; add) * id ; print ')


def test_a_zero_that_is_needed_is_noticed(made, monkeypatch):
    monkeypatch.setattr(write.Writer, 'asked_at_once', lambda self, b, op, given: True)
    with pytest.raises(Exception):
        made(USES_BOTH.format('add * id'))


def test_reads():
    """Whether argc and argv have to be passed on. In doubt they are."""
    text = {'f': 'f:\n\tcmpq\t$0, %rax\n\tje\t.La\n\tmovq\t$1, %rdi\n.La:\n\tcall\tg\n\tret\n', 'g': 'g:\n\taddq\t%rdi, %rax\n\tret\n', 'h': 'h:\n\tmovq\t%rax, %rdi\n\tcall\tg\n'}
    assert reads(text, 'f', 'rdi') and not reads(text, 'h', 'rdi') and reads({'f': 'f:\n\tcall\tprintf\n'}, 'f', 'rdi')
    assert reads({'f': 'f:\n\tmovq\t8(%rdi), %rdi\n\tret\n'}, 'f', 'rdi') and reads({'f': 'f:\n\tmovl\t%edi, %eax\n\tret\n'}, 'f', 'rdi')


def test_many_sums_of_a_number_with_itself(made):
    """Looking for the range of a number does not take twice as long for each step."""
    _, run, _ = made('def main = one.argument ; (id * n.1 ; band ; ' + ' ; '.join(['copy ; add'] * 40) + ') * id ; print')
    assert run(3).stdout == f'{2**40}\n'
