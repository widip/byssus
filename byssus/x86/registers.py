"""The registers and flags of the x86-64 processor by name, as in lib/x86/registers/ and lib/x86/flags/."""
from __future__ import annotations


WIDE = ['rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rbp', 'rsp', *(f'r{i}' for i in range(8, 16))]
REG: dict[str, tuple[str, int]] = {}         # every register name -> (whole register, bits)
for _r in WIDE:
    _n = _r[1:]
    if _n[0].isdigit():
        _names = [_r, _r + 'd', _r + 'w', _r + 'b']
    else:
        _names = [_r, 'e' + _n, _n, _n[0] + 'l' if _n[1] == 'x' else _n + 'l']
    REG.update({n: (_r, b) for n, b in zip(_names, (64, 32, 16, 8))})
MEM = 'mem'
FLAGS = 'flags'                       # one wire, (overflow . (carry . (zero . sign))): see x86/flags/conditions.chyp
PARTS = ['flags.o', 'flags.b', 'flags.e', 'flags.s']       # each of them, to know which ones have no value. They are no wires
SAID = dict(zip(PARTS, ('the overflow flag', 'the carry flag', 'the zero flag', 'the sign flag')))
ORDER = [*WIDE, FLAGS, MEM]
LANES = [f'xmm{i}.{k}' for i in range(16) for k in range(4)]     # 8 bytes each; the last two are the upper half of ymm
SUFFIX = {'b': 8, 'w': 16, 'l': 32, 'q': 64}
# conditions by their other names; what they mean is in x86/flags/conditions.chyp
CONDITIONS = {c: c for c in ('o', 'no', 'e', 'ne', 's', 'ns', 'l', 'ge', 'g', 'le', 'b', 'ae', 'a', 'be')}
CONDITIONS.update({'z': 'e', 'nz': 'ne', 'c': 'b', 'nc': 'ae', 'nb': 'ae', 'nae': 'b', 'na': 'be', 'nbe': 'a',
                   'nge': 'l', 'nl': 'ge', 'ng': 'le', 'nle': 'g'})
