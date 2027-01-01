"""Which register a number is in when a function starts, and when Linux is called.

That is said in Chyp: `sysv_args6` in lib/x86/control/sysv.chyp for a function, as C compilers do on Linux and macOS, and `linux_args6` in
lib/x86/system/convention.chyp for Linux. Both take the memory and six numbers, and give all registers, so the wire of a number ends in its register.
"""
from __future__ import annotations

import functools
import os
import re

from ..kernel.state import State
from ..specialize import PRELUDE
from .registers import ORDER
from .wires import read


@functools.lru_cache(None)
def order(file: str, name: str, first: int = 1) -> tuple[str, ...]:
    """The registers of the inputs of this definition, from input `first` on. The memory is the input before the numbers."""
    path = os.path.join(PRELUDE, 'x86', file + '.chyp')
    with open(path) as f:
        found = re.search(rf'^def {name} = (.*)$', f.read(), re.M)
    assert found, f'{path} does not define {name}'
    g = read(State(), found[1], {'x86_low64': (1, 1)})
    out = []
    for v in g.inputs()[first:]:
        while (e := next(iter(g.out_edges(v)), None)) is not None:
            assert g.edge_data(e).value == 'x86_low64', f'{name} does something with a number'
            v = g.target(e)[0]
        out.append(ORDER[g.outputs().index(v)])
    return tuple(out)


ARGUMENTS = order('control/sysv', 'sysv_args6')
SYSTEM = order('system/convention', 'linux_args6')           # the first is rax, for which call it is
