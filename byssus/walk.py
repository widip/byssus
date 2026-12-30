"""One walk through a program, for any idea of what a value is.

A program is id, const, op, seq, fork, if or call. `drive` is the only place that knows what these mean. What a value is, and
what is known about it, is a Domain: a plain value (runtime.Runtime), the text of a Python expression (runtime.Emitter), or a place
in the input (ends.Walk).
"""
from __future__ import annotations

from typing import Any


class Domain:
    """`ctx` is what is handed down: whether this is the last step, or what tests have shown. None if there is nothing to hand down."""
    counts = False                               # whether `step` wants to know about every program on the way

    def inner(self, ctx: Any) -> Any:
        """For a part that is not the last step."""
        return ctx

    def step(self) -> None:
        pass

    def done(self, v: Any, ctx: Any) -> Any:
        """The answer."""
        return v

    def const(self, k: Any) -> Any:
        raise NotImplementedError

    def pair(self, a: Any, b: Any) -> Any:
        raise NotImplementedError

    def truth(self, t: Any) -> bool | None:
        """None if it is not known."""
        raise NotImplementedError

    def choose(self, t: Any, sides: Any, v: Any, ctx: Any) -> Any:
        """Both programs, for a test that is not known."""
        raise NotImplementedError

    def box(self, name: Any, v: Any, ctx: Any) -> Any:
        raise NotImplementedError

    def enter(self, tag: str, name: Any, v: Any, ctx: Any) -> Any:
        """A definition. The tag is `mcall` if it can call itself."""
        raise NotImplementedError

    def other(self, c: Any, v: Any, ctx: Any) -> Any:
        """Not one of the programs above."""
        return self.done(self.const(0), ctx)


def drive(d: Domain, c: Any, v: Any, ctx: Any = None) -> Any:
    low = None if ctx is None else d.inner(ctx)
    while type(c) is tuple:
        if d.counts:
            d.step()
        tag, a = c
        if tag == 'op':
            return d.box(a, v, ctx)
        if tag == 'call' or tag == 'mcall':
            return d.enter(tag, a, v, ctx)
        if tag == 'id':
            return v if ctx is None else d.done(v, ctx)
        if tag == 'const':
            return d.const(a) if ctx is None else d.done(d.const(a), ctx)
        if type(a) is not tuple:
            break
        if tag == 'seq':
            v, c = drive(d, a[0], v, low), a[1]
        elif tag == 'fork':
            x = d.pair(drive(d, a[0], v, low), drive(d, a[1], v, low))
            return x if ctx is None else d.done(x, ctx)
        elif tag == 'if' and type(a[1]) is tuple:
            t = drive(d, a[0], v, low)
            known = d.truth(t)
            if known is None:
                return d.choose(t, a[1], v, ctx)
            c = a[1][0] if known else a[1][1]
        else:
            break
    return d.other(c, v, ctx)
