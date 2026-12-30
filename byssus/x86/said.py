"""What a caller says about the pointers that it gives to a function."""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Apart:
    """The caller says that `size` bytes at each of these pointers have none in common."""
    pointers: tuple[int, ...]         # counted as the function's arguments, from 1
    size: int

    @property
    def box(self) -> str:
        return 'x86_places' + ('' if len(self.pointers) == 2 else str(len(self.pointers)))
