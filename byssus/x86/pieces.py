"""What a native program is cut into: pieces, the values in them, and the boxes that stand for an address or a call."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any, Optional

from ..kernel.graph import Graph

if TYPE_CHECKING:
    from .select import Rewritten

SHORT = {'movb': 8, 'movl': 32}                  # instructions that store part of a register
PLACES = {'room': 'room', 'read.room': 'read.room', 'file.room': 'file.room', 'parts.room': 'parts.room', 'qemu.line': 'qemu.line', 'heap.free': 'heap.free', 'heap.nil': 'heap.nil',
          'heap.end': 'heap.end', 'heap.cells': 'heap.cells', 'heap.array.free': 'heap.array.free',
          'jit.memory.free': 'jit.memory.free', 'jit.memory.end': 'jit.memory.end'}      # box -> label
ADDRESSES = ('text.', 'symbol.', 'quoted.', 'named.', 'code.', 'pair.')      # boxes for something that is written in the program
# instructions that talk to devices -> their registers (see x86/io/). The world goes in and out too, but not in a register
DEVICES = {'x86.outb': ('rax', 'rdx'), 'x86.outw': ('rax', 'rdx'), 'x86.inb': ('rax', 'rdx'), 'x86.cli': ()}
# system calls that take the memory and give a number and the memory (see x86/system/calls.chyp) -> their numbers
LINUX_CALLS = {'linux.write.file': 1, 'linux.close': 3, 'linux.pread': 17, 'linux.fork': 57, 'linux.execve': 59,
               'linux.wait4': 61, 'linux.exit.group': 231, 'linux.memfd.create': 319,
               'linux.read.file': 0, 'linux.open': 2, 'linux.openat': 257, 'linux.stat': 4, 'linux.lstat': 6, 'linux.lseek': 8, 'linux.mmap': 9,
               'linux.munmap': 11, 'linux.madvise': 28, 'linux.dup': 33, 'linux.getcwd': 79, 'linux.chdir': 80, 'linux.rename': 82,
               'linux.mkdir': 83, 'linux.rmdir': 84, 'linux.unlink': 87, 'linux.getdents': 217, 'linux.flock': 73, 'linux.getaffinity': 204, 'linux.pipe': 293, 'linux.clock': 228, 'linux.prctl': 157,
               'linux.socket': 41, 'linux.connect': 42, 'linux.bind': 49, 'linux.listen': 50, 'linux.setsockopt': 54, 'linux.accept': 288,
               'linux.sigaction': 13, 'linux.poll': 7, 'linux.ioctl': 16}

CLIB = 'clib.'                                   # clib.z.crc32 is the function crc32 of the library libz.so


def outside(box: str) -> bool:
    """Whether this is code of someone else, Linux or a C library. It takes numbers and the memory, and gives a number and the memory."""
    return box in LINUX_CALLS or box.startswith(CLIB) and box.count('.') == 2


@dataclass
class Held:
    """A value that may be a pair in memory. `kind` is a number, or an output of the diagram as `word` is."""
    word: Any
    kind: Any
    inside: list[Any]                            # words: where it was found, so those have to be there as long as it is used
    owned: bool                                  # whether this piece has to say when it does not need it any more
    part: Optional[int] = None                   # 0 or 1 for the first or second part of the only one in `inside`


@dataclass
class Piece:
    """One block of the program: its diagram, and how it ends.

    The outputs of the diagram are what the end needs: the test, if there is one, and then
    the numbers handed on."""
    name: str
    inputs: list[str]                            # kinds
    drawn: Graph = field(default_factory=Graph)
    end: str = ''                                # 'ret', 'jump', 'branch', 'leave', 'exit', 'halt' or 'stop'
    to: list[tuple[Any, int]] = field(default_factory=list)      # (piece, how many of the outputs it gets)
    trouble: Optional[int] = None                # for 'stop': the reason, if it is known
    goto: str = ''                               # for 'leave': the label, if it is known
    outputs: int = 0                             # how many it really has. The others say where pairs are
    pairs: list['Held'] = field(default_factory=list)        # the values in it that may be pairs in memory
    picked: Graph = field(default_factory=Graph)
    steps: list['Rewritten'] = field(default_factory=list)      # how they were picked, see select.py


@dataclass
class Hints:
    """What write.py says about a function, for readback.py: for each piece that has a label, the label, the register of each
    input (or None if it is not needed), and the inputs that are less, or greater, than some number."""
    labels: dict[Any, tuple[str, list[Optional[str]]]]
    less: dict[Any, set[int]]
    more: dict[Any, set[int]]


CALLS: dict[str, list[str]] = {}                 # box of a call -> the kinds of what it gives
