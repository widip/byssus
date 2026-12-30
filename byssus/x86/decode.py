"""Turn each instruction of an assembly file into boxes of lib/x86/.

What an instruction computes, reads and leaves without a value is all in those files; here
its operands are only connected to it. Whole numbers only, vectors of them included.
"""
from __future__ import annotations

import os
import re
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Any, Iterable

from ..loader import load
from ..specialize import PRELUDE
from ..numbers import signed
from .registers import CARRY, CONDITIONS, FLAGS, MEM, REG, SUFFIX
from .syntax import TEXT, AsmError, Text

Operand = Any      # a register name, or an int


@dataclass
class Ins:
    """One step: 'op' (outs = box(args), 'forget' (outs have no
    value now), 'branch', 'jump', 'call', 'ret' or 'syscall'. An instruction takes several."""
    line: int
    kind: str
    box: str = ''
    outs: list[str] = field(default_factory=list)
    args: list[Operand] = field(default_factory=list)
    unset: list[str] = field(default_factory=list)      # outs that the box leaves without a value
    target: int = -1            # the number of an instruction


@dataclass
class Box:
    """What Python needs to know about a box of lib/x86, read off its diagram."""
    ins: int
    outs: int
    unread: set[int]           # inputs that are only discarded
    unset: set[int]            # outputs without a value


@lru_cache(None)
def table() -> dict[str, Box]:
    boxes = {}
    defs = load(os.path.join(PRELUDE, 'x86', 'vector', 'instructions.chyp')).defs           # which imports x86.chyp
    for name, g in defs.items():
        if name.startswith('x86.'):
            def label(edges: Iterable[int]) -> str:
                return str(g.edge_data(next(iter(edges))).value) if edges else ''
            boxes[name[len('x86.'):]] = Box(
                len(g.inputs()), len(g.outputs()),
                {i for i, v in enumerate(g.inputs()) if label(g.out_edges(v)) == 'del'},
                {i for i, v in enumerate(g.outputs()) if label(g.in_edges(v)) == 'x86_undefined'})
    return boxes


class Instruction:
    """Turns one instruction into steps."""

    def __init__(self, src: Source, k: int, line: int) -> None:
        self.src, self.k, self.line = src, k, line
        self.steps: list[Ins] = []
        self.temps = 0

    def error(self, msg: str) -> AsmError:
        return AsmError(f'line {self.line}: {msg}')

    def number(self, s: str) -> int:
        return self.src.number(s, self.line, TEXT + 4 * self.k)

    # --- steps
    def do(self, name: str, *args: Operand, outs: tuple[str, ...] = ()) -> str:
        """Use a box of lib/x86."""
        b = table()[name]
        if not outs:
            self.temps += 1
            outs = (f'temp{self.temps}',)
        # an input that is not read may have no value, so a 0 goes in
        given = [0 if i in b.unread else a for i, a in enumerate(args)]
        assert len(args) == b.ins and len(outs) == b.outs, name
        self.steps.append(Ins(self.line, 'op', 'x86.' + name, list(outs), given, [outs[i] for i in b.unset]))
        return outs[0]

    def memory(self, box: str, *args: Operand, out: str = '') -> str:
        """Load from memory, or store in it."""
        if not out:
            self.temps += 1
            out = f'temp{self.temps}'
        self.steps.append(Ins(self.line, 'op', 'x86_' + box, [out], [*args, MEM]))
        return out

    # --- operands
    def bits(self, s: str) -> int:
        return REG[s[1:]][1] if s[0] == '%' and s[1:] in REG else 0

    def register(self, s: str) -> str:
        if s[:1] != '%' or s[1:] not in REG:
            raise self.error(f'{s} is not a whole-number register')
        return REG[s[1:]][0]

    def address(self, s: str) -> Operand:
        m = re.fullmatch(r'([^()]*)(?:\(([^()]*)\))?', s)
        if not m or s[:1] in '*$%':
            raise self.error(f'cannot read the operand {s}')
        offset = signed(self.number(m.group(1)), 64) if m.group(1).strip() else 0
        base, index, scale, *_ = [p.strip() for p in (m.group(2) or '').split(',')] + ['', '', '']
        if base == '%rip':
            base = ''                   # the symbol's own address, which is known
        if index and base:
            return self.do('far', self.register(base), self.register(index), int(scale or 1), offset)
        if index:
            return self.do('scaled', self.register(index), int(scale or 1), offset)
        if base:
            return self.do('near', self.register(base), offset) if offset else self.register(base)
        return offset

    def get(self, s: str, bits: int) -> Operand:
        if s[0] == '$':
            return signed(self.number(s[1:]), bits)
        if s[0] == '%':
            return self.register(s)
        return self.memory(f'load{bits}', self.address(s))

    def condition(self, c: str) -> str:
        """A wire that is 1 when the condition holds, or else 0."""
        if self.k in self.src.reads:
            return self.do('if_c' if CONDITIONS[c] == 'b' else 'if_nc', self.src.reads[self.k])
        return self.do('if_' + CONDITIONS[c], *FLAGS)

    def flags(self, box: str) -> tuple[str, list[str]]:
        """The box that also gives the carry flag, if it is read, and the names of the flags it gives."""
        carry = self.k in self.src.gives
        return box + '.c' * carry, FLAGS + [CARRY] * carry

    def place(self, s: str) -> int:
        s = s[:-4] if s.endswith('@PLT') else s
        if s[0] == '*':
            raise self.error('jumping to a computed address is not supported')
        at = self.number(s) - TEXT
        if at < 0 or at % 4 or at // 4 >= len(self.src.code):
            raise self.error(f'{s} is not a place in the code')
        return at // 4

    # --- instructions
    def read(self, name: str, a: list[str]) -> list[Ins]:
        try:
            if not self.control(name, a) and not self.vector(name, a) and not self.data(name, a):
                raise self.error(f'the instruction {name} is not supported')
        except IndexError:
            raise self.error(f'{name} needs more operands') from None
        return self.steps

    def control(self, name: str, a: list[str]) -> bool:
        line = self.line
        if name == 'jmp':
            self.steps.append(Ins(line, 'jump', target=self.place(a[0])))
        elif name[0] == 'j' and name[1:] in CONDITIONS:
            self.steps.append(Ins(line, 'branch', args=[self.condition(name[1:])], target=self.place(a[0])))
        elif name in ('call', 'callq'):
            to = self.place(a[0])
            self.do('push', 'rsp', TEXT + 4 * (self.k + 1), MEM, outs=('rsp', MEM))
            self.steps.append(Ins(line, 'call', target=to))
            self.steps.append(Ins(line, 'forget', outs=FLAGS))
        elif name == 'syscall':
            self.steps.append(Ins(line, 'syscall', args=['rax', 'rdi', 'rsi', 'rdx', MEM]))
        elif name in ('ret', 'retq'):
            self.do('ret', 'rsp', outs=('rsp',))
            self.steps.append(Ins(line, 'ret'))
        else:
            return False
        return True

    # --- vectors: a register is a list of wires, 8 bytes each (see x86/vector/instructions.chyp)
    def halves(self, s: str) -> list[str]:
        m = re.fullmatch(r'%([xy])mm(\d+)', s)
        if not m or int(m.group(2)) > 15:
            raise self.error(f'{s} is not a vector register that is supported')
        return [f'xmm{m.group(2)}.{k}' for k in range(2 if m.group(1) == 'x' else 4)]

    def several(self, name: str, *args: Operand, n: int) -> list[str]:
        self.temps += n
        outs = [f'temp{self.temps - k}' for k in reversed(range(n))]
        self.do(name, *args, outs=tuple(outs))
        return outs

    def vector_of(self, s: str, lanes: int) -> list[Operand]:
        """The lanes of a register, or of that much memory."""
        if s[0] == '%':
            return list(self.halves(s))
        at = self.address(s)
        if isinstance(at, int) and set(range(at, at + 8 * lanes)) <= self.src.fixed:
            # a constant: nothing can write there
            return [signed(sum(self.src.bytes[at + 8 * k + i] << 8 * i for i in range(8)), 64) for k in range(lanes)]
        got: list[Operand] = []
        for k in range(0, lanes, 2):
            here = self.do('near', at, 8 * k) if k else at
            got += self.several('load.x', here, MEM, n=2)
        return got

    def write(self, to: str, lanes: list[Operand], vex: bool) -> None:
        """All lanes at once, since the old ones may be among the new."""
        own = self.halves(to)
        values = [v if str(v).startswith('temp') else self.do('lane', v) for v in lanes]
        for r, v in zip(own, values):
            self.do('lane', v, outs=(r,))
        if self.src.wide and vex and len(own) == 2:
            self.do('zero.x', outs=(own[0][:-1] + '2', own[0][:-1] + '3'))

    def vector(self, name: str, a: list[str]) -> bool:
        if name == 'vzeroupper':
            for i in range(16 if self.src.wide else 0):
                self.do('zero.x', outs=(f'xmm{i}.2', f'xmm{i}.3'))
            return True
        if not any(re.match(r'%[xyz]mm', s) for s in a):
            return False
        vex = name[0] == 'v'
        base = name[1:] if vex else name
        lanes = 4 if any(s.startswith('%ymm') for s in a) else 2
        if base in ('movdqu', 'movdqa', 'movups', 'movaps', 'movupd', 'movapd', 'lddqu') and len(a) == 2:
            if a[1][0] == '%':
                self.write(a[1], self.vector_of(a[0], lanes), vex)
                return True
            at = self.address(a[1])
            v = self.halves(a[0])
            for k in range(0, lanes, 2):
                self.do('store.x', v[k], v[k + 1], self.do('near', at, 8 * k) if k else at, MEM, outs=(MEM,))
            return True
        if base == 'movq' and len(a) == 2:
            if a[1][:2] != '%x':
                self.change('movq', 64, a[1], [self.halves(a[0])[0]])
            else:
                self.write(a[1], [self.halves(a[0])[0] if a[0][:2] == '%x' else self.get(a[0], 64), 0], vex)
            return True
        if base == 'pbroadcastq':
            one = self.halves(a[0])[0] if a[0][:2] == '%x' else self.get(a[0], 64)
            self.write(a[1], [one] * lanes, vex)
            return True
        if base == 'extracti128' and a[2][0] == '%':
            k = 2 * (self.number(a[0][1:]) & 1)
            self.write(a[2], list(self.halves(a[1])[k:k + 2]), vex)
            return True
        if base == 'pshufd':
            pick = self.number(a[0][1:])
            v = self.vector_of(a[1], lanes)
            new: list[Operand] = []
            for k in range(0, lanes, 2):
                for low, high in ((pick & 3, pick >> 2 & 3), (pick >> 4 & 3, pick >> 6 & 3)):
                    new.append(self.pair(v[k:k + 2], low, high))
            self.write(a[2], new, vex)
            return True
        three = vex and len(a) == 3
        if base == 'psrldq' and self.number(a[0][1:]) == 8:
            v = self.vector_of(a[-2] if three else a[-1], lanes)
            self.write(a[-1], [x for k in range(0, lanes, 2) for x in (v[k + 1], 0)], vex)
            return True
        if base == 'pblendd':
            pick = self.number(a[0][1:])
            other, v = [self.vector_of(x, lanes) for x in a[1:3]]
            self.write(a[3], [self.do('join', *(self.several('lanes', (other if pick >> i & 1 else v)[i // 2], n=2)[1 - i % 2]
                                                for i in (2 * k + 1, 2 * k))) for k in range(lanes)], vex)
            return True
        if base in ('psrlq', 'psllq') and a[0][0] == '$':
            by = self.number(a[0][1:])
            if not 0 < by < 64:
                raise self.error(f'{name} is only supported for 1 to 63 places')
            self.write(a[-1], [self.do(base, by, x) for x in self.vector_of(a[-2] if three else a[-1], lanes)], vex)
            return True
        base = {'xorps': 'pxor', 'xorpd': 'pxor', 'andps': 'pand', 'orps': 'por'}.get(base, base)
        b = table().get(base)
        if b is None or not base.startswith('p') or (b.ins, b.outs) != (4, 2) or len(a) != 2 + vex:
            return False
        if base == 'pxor' and a[0] == a[1]:
            one = two = [0] * lanes                      # a way to write 0, whatever was there
        else:
            one, two = [self.vector_of(s, lanes) for s in a[:2]]
        new = []
        for k in range(0, lanes, 2):
            new += self.several(base, *one[k:k + 2], *two[k:k + 2], n=2)
        self.write(a[-1], new, vex)
        return True

    def pair(self, v: list[Operand], low: int, high: int) -> Operand:
        """One half made of two of the four lanes of v."""
        if low % 2 == 0 and high == low + 1:
            return v[low // 2]
        return self.do('join', *(self.several('lanes', v[i // 2], n=2)[1 - i % 2] for i in (high, low)))

    def data(self, name: str, a: list[str]) -> bool:
        if name in ('nop', 'endbr64') or name.startswith('nop') or name.startswith('prefetch'):
            return True
        name = {'cdqe': 'cltq', 'cwde': 'cwtl', 'cdq': 'cltd', 'cqo': 'cqto', 'movabs': 'mov', 'movabsq': 'movq'}.get(name, name)
        if name in ('cltq', 'cwtl', 'cltd', 'cqto'):
            self.do(name, 'rax', outs=('rax' if name in ('cltq', 'cwtl') else 'rdx',))
            return True
        name = {'repbsfl': 'bsfl', 'repbsfq': 'bsfq'}.get(name, name)
        if name in ('bswap', 'bswapl', 'bswapq'):
            r = self.register(a[0])
            self.do('bswapl' if self.bits(a[0]) == 32 else 'bswapq', r, outs=(r,))
            return True
        if name.startswith('xchg'):
            size = name[4:] or self.letter(name, a)
            if size not in SUFFIX or len(a) != 2:
                return False
            two = self.several('xchg', *(self.get(s, SUFFIX[size]) for s in a), n=2)
            # memory first, because its address may use the register
            for v, to in sorted(zip(two, a), key=lambda p: p[1][0] == '%'):
                self.change('mov' + size, SUFFIX[size], to, [v])
            return True
        if name in ('mulx', 'mulxl', 'mulxq'):
            wide = self.bits(a[2]) == 64
            low, high = self.several('mulxq' if wide else 'mulxl', self.get(a[0], 64 if wide else 32), 'rdx', n=2)
            for v, r in ((low, a[1]), (high, a[2])):                 # when they are the same, the high half stays
                self.do('movq', v, 0, outs=(self.register(r),))
            return True
        if name in ('leave', 'leaveq'):
            self.do('pop', 'rbp', MEM, outs=('rsp', 'rbp'))
            return True
        if name.startswith('set') and name[3:] in CONDITIONS:
            self.change('set', 8, a[0], [self.condition(name[3:])])
            return True
        if name.startswith('cmov'):
            for c, size in ((name[4:], ''), (name[4:-1], name[-1])):
                if c in CONDITIONS:
                    size = size or self.letter(name, a)
                    self.change('cmov' + size, SUFFIX[size], a[1], [self.condition(c), self.get(a[0], SUFFIX[size])])
                    return True
        if m := re.fullmatch(r'mov([sz])([bwl])([wlq])', name):
            self.change(name, SUFFIX[m.group(3)], a[1], [self.get(a[0], SUFFIX[m.group(2)])])
            return True
        name = re.sub(r'^sal', 'shl', name)
        base, size = (name[:-1], name[-1]) if name[-1] in SUFFIX and name[:-1] in BASES else (name, '')
        if base not in BASES:
            return False
        if any(s.startswith('%xmm') for s in a):
            raise self.error('vector registers are not supported')
        self.sized(base, size or self.letter(name, a), a)
        return True

    def letter(self, name: str, a: list[str]) -> str:
        """The size, when only a register's name tells it."""
        bits = max([self.bits(s) for s in a[-1:]], default=0)
        if not bits:
            raise self.error(f'{name} needs a size, as in {name}q')
        return next(l for l, b in SUFFIX.items() if b == bits)

    def change(self, box: str, bits: int, to: str, args: list[Operand]) -> None:
        """Use a box that also takes the destination, and gives its new value (and the flags)."""
        box, flags = self.flags(box)
        b = table()[box]
        flags = flags[:b.outs - 1]
        if to[0] == '%':
            r = self.register(to)
            self.do(box, *args, r, outs=(r, *flags))
            return
        at = self.address(to)
        old: Operand = 0 if b.ins - 1 in b.unread else self.memory(f'load{bits}', at)
        self.temps += 1
        new = self.do(box, *args, old, outs=(f'temp{self.temps}', *flags))
        self.memory(f'store{bits}', new, at, out=MEM)

    def sized(self, name: str, size: str, a: list[str]) -> None:
        box, bits = name + size, SUFFIX[size]
        if name == 'push':
            self.do('push', 'rsp', self.get(a[0], 64), MEM, outs=('rsp', MEM))
        elif name == 'pop':
            self.do('pop', 'rsp', MEM, outs=('rsp', v := f'temp{self.temps + 1}'))
            self.temps += 1
            self.change('movq', 64, a[0], [v])
        elif name == 'lea':
            self.change(box, bits, a[1], [self.address(a[0])])
        elif name in ('cmp', 'test'):
            box, flags = self.flags(box)
            self.do(box, self.get(a[0], bits), self.get(a[1], bits), outs=tuple(flags))
        elif name in ('xor', 'sub') and a[0] == a[1] and a[0][0] == '%':
            box, flags = self.flags(box)
            self.do(box, 0, 0, outs=(self.register(a[0]), *flags))     # a way to write 0, whatever was there
        elif name in ('shl', 'shr', 'sar'):
            by = self.get(a[0], 8) if len(a) > 1 else 1
            sure = isinstance(by, int) and by % (64 if bits == 64 else 32)
            self.change(box + ('' if sure else '.any'), bits, a[-1], [by])
        elif name in ('rol', 'ror'):
            self.change(box, bits, a[-1], [self.get(a[0], 8) if len(a) > 1 else 1])
        elif name in ('shld', 'shrd'):
            if bits < 32:
                raise self.error(f'{name} of 16 bits is not supported')
            by = self.get(a[0], 8) if len(a) > 2 else 'rcx'
            sure = isinstance(by, int) and by % bits
            self.change(box + ('' if sure else '.any'), bits, a[-1], [by, self.get(a[-2], bits)])
        elif name in ('adc', 'sbb'):
            carry = self.src.reads.get(self.k)
            if carry is None:
                raise self.error('the carry flag comes from an instruction or a place in the code for which that is not supported')
            if bits < 32:
                raise self.error(f'{name} of 8 and 16 bits is not supported')
            if name == 'sbb' and a[0] == a[1]:
                box, flags = self.flags(box)
                self.do(box, 0, carry, 0, outs=(self.register(a[0]), *flags))     # 0 or -1, whatever was there
            else:
                self.change(box, bits, a[1], [self.get(a[0], bits), carry])
        elif name == 'bt':
            if bits < 32 or a[1][0] != '%' and a[0][0] != '$':
                raise self.error('bt of 16 bits, or with a computed bit of memory, is not supported')
            self.do(box, self.get(a[0], 8), self.get(a[1], bits), outs=(CARRY,))
        elif name in ('bts', 'btr', 'btc'):
            if a[-1][0] != '%' and a[0][0] != '$':
                raise self.error(f'{name} with a computed bit of memory is not supported')
            self.change(box, bits, a[-1], [self.get(a[0], 8)])
        elif name in ('shlx', 'shrx', 'sarx', 'rorx'):
            self.change(box, bits, a[2], [self.get(a[0], 8), self.get(a[1], bits)])
        elif name == 'imul' and len(a) == 3:
            self.change(box + '.3', bits, a[2], [self.get(a[0], bits), self.get(a[1], bits)])
        elif name in ('div', 'idiv', 'mul') or name == 'imul' and len(a) == 1:
            self.double(name, size, a[0])
        else:
            self.change(box, bits, a[-1], [self.get(s, bits) for s in a[:-1]])

    def double(self, name: str, size: str, by: str) -> None:
        """Multiplication and division with rdx and rax as one number."""
        box = name + size + ('.1' if 'mul' in name else '')
        if box not in table():
            raise self.error('8 and 16-bit multiplication and division are not supported')
        if name == 'div':
            if not self.cleared():
                raise self.error('div is only supported after clearing edx')
        self.do(box, self.get(by, SUFFIX[size]), 'rax', 'rdx', outs=('rax', 'rdx', *FLAGS))

    def cleared(self) -> bool:
        """Whether rdx is set to 0 before this instruction, with only moves to other registers in between."""
        labels = set(self.src.labels.values())
        for k in range(self.k - 1, -1, -1):
            if TEXT + 4 * (k + 1) in labels:
                return False
            _, name, a = self.src.code[k]
            if name in ('xorl', 'xorq') and a in (['%edx', '%edx'], ['%rdx', '%rdx']) or name in ('movl', 'movq') and a in (['$0', '%edx'], ['$0', '%rdx']):
                return True
            if name not in ('movl', 'movq') or a[-1][0] != '%' or self.register(a[-1]) == 'rdx':
                return False
        return False


SETS_CARRY = {'add', 'sub', 'neg', 'cmp', 'adc', 'sbb', 'bt', 'bts', 'btr', 'btc'}      # with .c, except bt
NO_CARRY = {'and', 'or', 'xor', 'test'}                                           # these clear it
NO_FLAGS = {'mov', 'lea', 'push', 'pop', 'not', 'inc', 'dec', 'bswap', 'xchg', 'nop', 'mulx', 'shlx', 'shrx', 'sarx', 'rorx'}      # these leave it
BASES = {'adc', 'sbb', 'bt', 'mov', 'lea', 'push', 'pop', 'cmp', 'test', 'add', 'sub', 'and', 'or', 'xor', 'inc', 'dec', 'neg', 'not',
         'shl', 'shr', 'sar', 'rol', 'ror', 'shld', 'shrd', 'bts', 'btr', 'btc', 'bsf', 'bsr', 'popcnt',
         'andn', 'blsr', 'blsi', 'blsmsk', 'tzcnt', 'lzcnt', 'shlx', 'shrx', 'sarx', 'rorx', 'imul', 'mul', 'idiv', 'div'}


def plain(name: str) -> str:
    """An instruction's name without its size."""
    return name[:-1] if name[-1] in SUFFIX and name[:-1] in BASES | NO_FLAGS else name


class Source(Text):
    """An assembly file, with the steps of each instruction."""

    def __init__(self, text: str) -> None:
        super().__init__(text)
        self.reads: dict[int, Operand] = {}          # an instruction that reads the carry flag -> CARRY, or 0 if that is known
        self.gives: set[int] = set()                 # those that it comes from
        self.carries()
        self.ins = [self.attempt(k, *c) for k, c in enumerate(self.code)]

    def carries(self) -> None:
        """Find where the carry flag that an instruction reads comes from: from one just above it, without a label in between."""
        labels = {(at - TEXT) // 4 for at in self.labels.values()}
        for k, (_, name, _) in enumerate(self.code):
            adds = plain(name) in ('adc', 'sbb')
            if not adds and not any(name in (p + c, p + c + s) for p in ('j', 'set', 'cmov') for s in ('', 'l', 'q')
                                    for c, same in CONDITIONS.items() if same in ('b', 'ae') and (s == '' or p == 'cmov')):
                continue
            j = k
            while j and j not in labels:
                j -= 1
                last = plain(self.code[j][1])
                if last in SETS_CARRY:
                    if adds or last not in ('cmp', 'sub', 'neg'):       # after these, `below` compares two numbers
                        self.reads[k] = CARRY
                        self.gives.add(j)
                    break
                if last in NO_CARRY:
                    if adds:
                        self.reads[k] = 0
                    break
                if last not in NO_FLAGS and not last.startswith(('mov', 'set', 'cmov', 'nop')) and not (last[0] == 'j' and last[1:] in CONDITIONS):
                    break

    def attempt(self, k: int, line: int, name: str, args: list[str]) -> list[Ins]:
        """Mistakes only matter in code that the wanted function reaches."""
        try:
            return Instruction(self, k, line).read(name, args)
        except AsmError as e:
            return [Ins(line, 'bad', str(e))]
