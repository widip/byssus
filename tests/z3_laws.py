"""Prove byssus's rules about numbers and memory for every input of 64 bits, with z3.

    pip install z3-solver
    python tests/z3_laws.py 64 registers/width flags/tests                   # names of prelude files

This is a model of the boxes of its own, not the Python runtime: every number is exact, with as many bits as it needs.
With a width above 64 it looks for rules that are only true for numbers of 64 bits, and tries what z3 finds
in the runtime. AW is the number of bits of an address (130; it has to be larger than the width).

Not covered: programs (`run`), pairs other than the flags, arrays, and shifts by an amount without a limit.
"""

import os
import sys
import time

import z3
from byssus.check import outcome
from byssus.loader import Translator, constant, load, prim_name, topological
from byssus.runtime import Runtime

sys.setrecursionlimit(8000)
PRELUDE = os.path.join(os.path.dirname(sys.modules["byssus"].__file__), "prelude")


class File:
    def __init__(s, path):
        s.path = path
        s.prog = load(path)
        s.rt = Runtime(s.prog)
        s.tr = Translator(s.prog)
        s.tr.kinds()
        s.tr.comp_branch["?"] = -1
        s.cache = {}
        s.defs = s.prog.defs
        # also the rules that the file proves: a proof rests on other rules, and this does not
        here = [n for n in s.prog.state.rules if not n.endswith('_def') and s.prog.state.where.get(n, ('',))[0] == s.prog.path]
        s.rules = {n: s.prog.state.rules[n] for n in here}

    def sides(s, n):
        if n not in s.cache:
            r = s.rules[n] if n in s.rules else s.prog.state.rules[n]
            s.cache[n] = [s.tr.translate("?", g) for g in (r.lhs, r.rhs)]
        return s.cache[n]

    def both(s, n, args):
        x = args[-1] if args else 0
        for a in reversed(args[:-1]):
            x = (a, x)
        return [outcome(s.rt, c, x) for c in s.sides(n)]


class Unsup(Exception):
    pass


def bits(lo, hi):
    return (
        max(
            int(lo).bit_length() if lo >= 0 else (-lo - 1).bit_length(),
            int(hi).bit_length() if hi >= 0 else (-hi - 1).bit_length(),
        )
        + 1
    )


def sx(e, w):
    k = e.size()
    return e if k == w else z3.SignExt(w - k, e) if k < w else z3.Extract(w - 1, 0, e)


class N:
    """A whole number: exact interval, exact value as a signed bit vector, and its last n bits."""

    def __init__(s, lo, hi, kind, *a):
        s.lo, s.hi, s.kind, s.a = lo, hi, kind, a
        s.w = bits(lo, hi)
        s.c = {}
        s._v = None

    def const(s):
        return s.lo if s.lo == s.hi else None

    def val(s):
        if s._v is None:
            s._v = s.low(s.w) if s.w <= 420 else None
        if s._v is None:
            raise Unsup("wide")
        return s._v

    def low(s, n):
        if n > s.w:
            return sx(s.val(), n)
        if n not in s.c:
            s.c[n] = z3.simplify(s._low(n))
        return s.c[n]

    def _low(s, n):
        k, a = s.kind, s.a
        if s.lo == s.hi:
            return z3.BitVecVal(s.lo, n)
        if k == "in":
            return sx(a[0], n)
        if k == "add":
            return a[0].low(n) + a[1].low(n)
        if k == "sub":
            return a[0].low(n) - a[1].low(n)
        if k == "mul":
            x, y = sorted((a[0].low(n), a[1].low(n)), key=lambda e: e.sexpr())
            return x * y
        if k in ("band", "bor", "bxor"):
            x, y = a[0].low(n), a[1].low(n)
            return x & y if k == "band" else x | y if k == "bor" else x ^ y
        if k == "wrap":
            m, x = a
            return x.low(n) if n <= m else sx(x.low(m), n)
        if k == "umod":
            m, x = a
            return x.low(n) if n <= m else z3.ZeroExt(n - m, x.low(m))
        if k == "ite":
            return z3.If(a[0], a[1].low(n), a[2].low(n))
        if k == "bool":
            return z3.If(a[0], z3.BitVecVal(1, n), z3.BitVecVal(0, n))
        if k == "shl":
            x, q = a
            return x.low(n) << q.low(n) if q.w < n else z3.Extract(n - 1, 0, x.low(n + q.w) << q.low(n + q.w))
        if k == "shr":
            x, q = a
            W = max(x.w, q.w + 1)
            return z3.Extract(n - 1, 0, x.low(W) >> q.low(W)) if n <= W else sx(x.low(W) >> q.low(W), n)
        if k in ("div", "mod"):  # rounded down, divisor > 0 here or handled
            x, y = a
            W = max(x.w, y.w) + 1
            X, Y = x.low(W), y.low(W)
            q = X / Y
            r = X - q * Y
            adj = z3.And(r != 0, (r < 0) != (Y < 0))
            e = z3.If(adj, q - 1, q) if k == "div" else z3.If(adj, r + Y, r)
            e = z3.If(Y == 0, z3.BitVecVal(0, W), e)
            return z3.Extract(n - 1, 0, e) if n <= W else sx(e, n)
        if k == "raw":
            return sx(a[0], n)
        raise Unsup(k)


def C(v):
    return N(v, v, "c")


def nz(x):
    c = x.const()
    if c is not None:
        return z3.BoolVal(c != 0)
    if x.kind == "bool":
        return x.a[0]
    return x.val() != 0


class M:
    def __init__(s, arr):
        s.arr = arr


AW = int(os.environ.get("AW", "130"))


def adr(x):
    if x.w > AW:
        raise Unsup("address")
    return x.low(AW)


def box(p, a):
    c = [x.const() if isinstance(x, N) else None for x in a]
    if p in ("fst", "snd", "cons", "pairp", "run", "pev", "comp", "assoc", "body", "stop", "checked"):
        if p == "cons":
            return ("pair", a[0], a[1])
        if p in ("fst", "snd") and isinstance(a[0], tuple):
            return a[0][1 if p == "fst" else 2]
        raise Unsup(p)
    if p == "peek":
        w, m = a
        if not isinstance(m, M) or w[0] != "pair" or w[2].const() not in (1, 2, 4, 8):
            raise Unsup("peek")
        k = w[2].const()
        A = adr(w[1])
        e = z3.Concat(*[z3.Select(m.arr, A + i) for i in reversed(range(k))]) if k > 1 else z3.Select(m.arr, A)
        return N(-(1 << 8 * k - 1), (1 << 8 * k - 1) - 1, "raw", e)
    if p == "poke":
        w, m = a
        if not isinstance(m, M) or w[1][2].const() not in (1, 2, 4, 8):
            raise Unsup("poke")
        k = w[1][2].const()
        A = adr(w[1][1])
        v = w[2].low(8 * k)
        arr = m.arr
        for i in range(k):
            arr = z3.Store(arr, A + i, z3.Extract(8 * i + 7, 8 * i, v))
        return M(arr)
    if p == "ite":
        t = nz(a[0])
        if isinstance(a[1], M) and isinstance(a[2], M):
            return M(z3.If(t, a[1].arr, a[2].arr))
        if not (isinstance(a[1], N) and isinstance(a[2], N)):
            raise Unsup("ite")
        return N(min(a[1].lo, a[2].lo), max(a[1].hi, a[2].hi), "ite", t, a[1], a[2])
    if any(not isinstance(x, N) for x in a):
        raise Unsup("kind " + p)
    x, y = (a + [None])[:2]
    if p == "add":
        return N(x.lo + y.lo, x.hi + y.hi, "add", x, y)
    if p == "sub":
        return N(x.lo - y.hi, x.hi - y.lo, "sub", x, y)
    if p == "mul":
        q = [i * j for i in (x.lo, x.hi) for j in (y.lo, y.hi)]
        return N(min(q), max(q), "mul", x, y)
    if p in ("eq", "lt"):
        W = max(x.w, y.w)
        X, Y = x.low(W), y.low(W)
        return N(0, 1, "bool", z3.simplify(X == Y if p == "eq" else X < Y))
    if p in ("band", "bor", "bxor"):
        if p == "band" and (x.lo >= 0 or y.lo >= 0):
            return N(0, min([v.hi for v in (x, y) if v.lo >= 0]), "band", x, y)
        W = max(x.w, y.w)
        lo = 0 if x.lo >= 0 and y.lo >= 0 else -(1 << W - 1)
        return N(lo, (1 << W - 1) - 1, p, x, y)
    if p == "wrap":
        if c[0] is None or c[0] <= 0:
            raise Unsup("wrap")
        h = 1 << c[0] - 1
        return N(-h, h - 1, "wrap", c[0], y)
    if p == "mod" and c[1] and c[1] > 0 and c[1] & (c[1] - 1) == 0:
        k = c[1].bit_length() - 1
        return N(0, c[1] - 1, "umod", k, x) if k else C(0)
    if p == "div" and c[1] and c[1] > 0 and c[1] & (c[1] - 1) == 0:
        return box("shr", [x, C(c[1].bit_length() - 1)])
    if p in ("div", "mod"):
        m = max(abs(x.lo), abs(x.hi), abs(y.lo), abs(y.hi), 1)
        return N(-m - 1, m + 1, p, x, y)
    if p == "shl":
        if y.lo < 0 or y.hi > 300:
            raise Unsup("shl")
        return N(min(x.lo, x.lo << y.hi), max(x.hi, x.hi << y.hi), "shl", x, y)
    if p == "shr":
        if y.lo < 0:
            raise Unsup("shr")
        return N(min(x.lo, x.lo >> y.lo), max(x.hi, x.hi >> y.lo, 0), "shr", x, y)
    raise Unsup(p)


def _lt(x, y):
    return nz(box("lt", [x, y]))


def B(e):
    return N(0, 1, "bool", e)


def _clear(a, b):  # (a-b)^2 > 63 is |a-b| > 7
    d = box("sub", [a, b])
    return B(z3.Or(_lt(C(7), d), _lt(d, C(-7))))


def _addr(p):
    return z3.And(p.low(max(p.w, 64)) == sx(p.low(64), max(p.w, 64)), _lt(C(-1), p), _lt(p, C(2**62)))


def _sep(p, q, n):  # n^2 < (p-q)^2 + 1 is |n| <= |p-q|, and n >= 0
    d = box("sub", [p, q])
    m = box("sub", [q, p])
    return B(z3.And(_addr(p), _addr(q), _addr(n), z3.Or(z3.Not(_lt(d, n)), z3.Not(_lt(m, n)))))


OV = {"x86_clear": _clear, "x86_separate": _sep}


def evalg(f, g, ins):
    v = dict(zip(g.inputs(), ins))
    for e in topological(g):
        l = str(g.edge_data(e).value)
        src = [v[i] for i in g.source(e)]
        t = list(g.target(e))
        if l in OV and all(isinstance(x, N) for x in src):
            r = [OV[l](*src)]
        elif l in f.defs:
            r = evalg(f, f.defs[l], src)
        else:
            k = constant(l)
            if k is not None:
                if not isinstance(k, int):
                    raise Unsup(l)
                r = [C(k)]
            else:
                p = prim_name(l)
                if p is None:
                    raise Unsup(l)
                r = src * 2 if p == "copy" else [] if p == "del" else [src[0]] if p == "dyn" else [box(p, src)]
        for i, x in zip(t, r):
            v[i] = x
    return [v[o] for o in g.outputs()]


def memin(f, g, seen=()):
    """Which inputs are memories."""
    mem = set()
    order = list(topological(g))
    for e in reversed(order):
        l = str(g.edge_data(e).value)
        s = list(g.source(e))
        t = list(g.target(e))
        if l in f.defs:
            for i in memin(f, f.defs[l]):
                mem.add(s[i])
            if l not in seen and any(x in mem for x in t):
                pass
        elif prim_name(l) in ("peek", "poke") and constant(l) is None:
            mem.add(s[1])
        elif prim_name(l) == "copy" and (t[0] in mem or t[1] in mem):
            mem.add(s[0])
        elif prim_name(l) == "ite" and t[0] in mem:
            mem |= set(s[1:])
    return [i for i, x in enumerate(g.inputs()) if x in mem]


def flagsin(g):
    """Which inputs are the wire with all flags: a condition reads them."""
    read = {v for e in g.edges() if str(g.edge_data(e).value).startswith(("x86.if_", "x86_if_")) for v in g.source(e)}
    return {i for i, v in enumerate(g.inputs()) if v in read}


def differ(x, y):
    if isinstance(x, tuple) and isinstance(y, tuple):
        return z3.Or(differ(x[1], y[1]), differ(x[2], y[2]))
    if not (isinstance(x, N) and isinstance(y, N)):
        raise Unsup("kinds differ")
    W = max(x.w, y.w)
    return x.low(W) != y.low(W)


def prove(f, n, width=64, timeout=8000, assume=None):
    r = f.rules.get(n) or f.prog.state.rules[n]
    k = len(r.lhs.inputs())
    mem = set(memin(f, r.lhs)) | set(memin(f, r.rhs))
    flags = flagsin(r.lhs) | flagsin(r.rhs)
    ins = []
    raw = []
    for i in range(k):
        if i in flags:
            a = [z3.Bool(f"x{i}.{j}") for j in range(4)]
            ins.append(("pair", B(a[0]), ("pair", B(a[1]), ("pair", B(a[2]), B(a[3])))))
            raw.append(z3.Concat(*[z3.If(b, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)) for b in a]))
        elif i in mem:
            a = z3.Array(f"m{i}", z3.BitVecSort(AW), z3.BitVecSort(8))
            ins.append(M(a))
            raw.append(a)
        else:
            a = z3.BitVec(f"x{i}", width)
            ins.append(N(-(1 << width - 1), (1 << width - 1) - 1, "in", a))
            raw.append(a)
    L = evalg(f, r.lhs, list(ins))
    R = evalg(f, r.rhs, list(ins))
    bad = []
    for x, y in zip(L, R):
        if isinstance(x, M) != isinstance(y, M):
            raise Unsup("kinds differ")
        if isinstance(x, M):
            q = z3.BitVec("q", AW)
            bad.append(z3.Select(x.arr, q) != z3.Select(y.arr, q))
        else:
            bad.append(differ(x, y))
    s = z3.Solver()
    s.set("timeout", timeout)
    if assume:
        s.add(assume(raw))
    s.add(z3.Or(*bad) if bad else z3.BoolVal(False))
    a = s.check()
    if a == z3.sat:
        m = s.model()
        return "FALSE", [m.eval(x, True).as_signed_long() if i not in mem else "memory" for i, x in enumerate(raw)]
    return ("proved" if a == z3.unsat else "unknown"), None


if __name__ == "__main__":
    width = int(sys.argv[1])
    for name in sys.argv[2:]:
        f = File(os.path.join(PRELUDE, "x86", name + ".chyp"))
        count = {}
        for n in f.rules:
            t = time.time()
            note = ""
            try:
                verdict, at = prove(f, n, width)
            except Unsup as e:
                verdict, at, note = "not covered", None, str(e)
            if verdict == "FALSE":
                note = str(at)
                if "memory" not in at:
                    left, right = f.both(n, at)
                    note += f" gives {left} and {right}"
                    if left == right:
                        verdict = "the model is wrong"
            count[verdict] = count.get(verdict, 0) + 1
            if verdict != "proved":
                print(f"  {n}: {verdict} {note} ({time.time() - t:.1f} s)")
        print(name, count)
