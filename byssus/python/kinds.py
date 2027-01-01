"""Where a value has to be a number, or a pair, and may not be: there the program stops, as Python does.

Chyp counts a pair as 0 in a sum and in a comparison, and dividing by 0 gives 0. So front.py's small Python gets checks here:
.number(x) is x if x is a number, .pair(x) is x if it is a pair, .divisor(x) is x if it is a number and not 0, and .shift(x) if it is not below 0.
If not, they stop. They are left out where the kind is known:

- A kind is NUMBER, NOT_0 for a number that is not 0, (a, b) for a pair with these kinds inside, ANY, or None for what never comes back.
- A variable that is surely needed as a number is checked once, `x = .number(x)`, and is a number from there on. What a loop needs is checked
  before the loop if its test says that it runs.
- After `type(x) is int` and the like the kind of x is known too, and after `x != 0` that it is not 0.
- What comes in is ANY, since byssus can run each function alone. Only for `compile` it is NUMBER, as C gives nothing else. What the file itself
  gives its functions, and gets back, is known: if that needs fewer checks, calls in the file go to a second function, NAME_known."""
from __future__ import annotations

import ast
import copy
from typing import Any, Optional

from .front import called, fresh, nodes

NUMBER, NOT_0, ANY = 'number', 'not 0', 'any'
GIVES = {'.number': NUMBER, '.divisor': NOT_0, '.shift': NUMBER, '.pair': (ANY, ANY)}
DEEP = 4                                       # how far inside pairs kinds are followed
SMALLER = (ast.Lt, ast.Gt, ast.LtE, ast.GtE)
DIVIDES, SHIFTS = (ast.FloorDiv, ast.Mod), (ast.LShift, ast.RShift)
TURNED = {ast.Lt: ast.Gt, ast.Gt: ast.Lt, ast.LtE: ast.GtE, ast.GtE: ast.LtE}         # a < b is b > a
WITHOUT_0 = {ast.Eq: lambda c: c != 0, ast.NotEq: lambda c: c == 0, ast.Gt: lambda c: c >= 0, ast.GtE: lambda c: c > 0, ast.Lt: lambda c: c <= 0, ast.LtE: lambda c: c < 0}
OPPOSITE = {ast.Eq: ast.NotEq, ast.NotEq: ast.Eq, ast.Gt: ast.LtE, ast.LtE: ast.Gt, ast.Lt: ast.GtE, ast.GtE: ast.Lt}
Names = dict[str, Any]                         # variable -> its kind


def is_number(k: Any) -> bool:
    return k in (NUMBER, NOT_0)


def enough(k: Any, what: str) -> bool:
    """whether a value of this kind needs no such check"""
    return k is None or (isinstance(k, tuple) if what == '.pair' else k == NOT_0 if what == '.divisor' else is_number(k) and what == '.number')


def either(a: Any, b: Any, deep: int = DEEP) -> Any:
    if a is None or a == b:
        return b
    if b is None:
        return a
    if is_number(a) and is_number(b):
        return NUMBER
    if isinstance(a, tuple) and isinstance(b, tuple) and deep:
        return either(a[0], b[0], deep - 1), either(a[1], b[1], deep - 1)
    return ANY


def cut(a: Any, deep: int = DEEP) -> Any:
    return a if not isinstance(a, tuple) else (cut(a[0], deep - 1), cut(a[1], deep - 1)) if deep else ANY


def both(a: Optional[Names], b: Optional[Names]) -> Optional[Names]:
    """after one of two ways. None: that way never gets here"""
    if a is None or b is None:
        return b if a is None else a
    return {n: either(a[n], b[n]) for n in a if n in b}


def check(what: str, x: ast.expr) -> ast.Call:
    out = ast.Call(ast.Name(what, ast.Load()), [x], [])
    out.number = what != '.pair'               # for is_number in front.py
    return out


def told(body: list[ast.stmt]) -> str:
    return '\n'.join(map(ast.dump, body))


def plain(s: ast.stmt) -> ast.stmt:
    """x += y as x = x + y"""
    return ast.Assign([s.target], ast.BinOp(ast.Name(s.target.id, ast.Load()), s.op, s.value)) if isinstance(s, ast.AugAssign) else s


class Kinds:
    def __init__(self, checked: Any, numbers: bool = False) -> None:
        self.functions = checked.functions
        self.comes_in = NUMBER if numbers else ANY
        every = [*self.functions.values()] + ([checked.start] if checked.start else [])
        lasts = {f.node: max([s.end_lineno for s in f.body] or [f.node.end_lineno]) for f in every}
        self.gives: dict[str, Any] = dict.fromkeys(self.functions)           # what calls in the file get back
        self.given: dict[str, list[Any]] = {n: [None] * len(f.inputs) for n, f in self.functions.items()}        # and what they give
        self.calls: set[str] = set()                                         # functions that the file calls
        while True:
            before = repr((self.gives, self.given, sorted(self.calls)))
            alone = [self.function(f, [self.comes_in] * len(f.inputs))[0] for f in every]
            inside = {}
            for n in sorted(self.calls):
                inside[n], answer = self.function(self.functions[n], self.given[n])
                self.gives[n] = cut(either(self.gives[n], answer))
            if before == repr((self.gives, self.given, sorted(self.calls))):
                break
        bodies = {f.name: body for f, body in zip(every, alone)}
        used = {*self.functions, *checked.taken, *(x.id for f in every for x in nodes(f.body, ast.Name)), *(i for f in every for i in f.inputs)}
        second = {n: fresh(n + '_known', used) for n, body in inside.items() if told(body) != told(bodies[n])}
        made = []
        for f in every:
            f.body = self.shorter(f, bodies[f.name], inside[f.name], second[f.name]) if f.name in second else bodies[f.name]
            made.append(f)
            if f.name in second:
                g = copy.copy(f)
                g.name, g.body, g.note = second[f.name], inside[f.name], f'{f.name}, where what comes in was checked before'
                made.append(g)
                if f.name in checked.prints:
                    checked.prints.add(g.name)
        for g in made:
            for c in nodes(g.body, ast.Call):
                if called(c) in second:
                    c.func = ast.Name(second[called(c)], ast.Load())
            for s in g.body:
                s.end_lineno = lasts[g.node]
        checked.functions = {g.name: g for g in made if g is not checked.start}

    def function(self, f: Any, kinds: list[Any]) -> tuple[list[ast.stmt], Any]:
        self.answer, self.ends = None, []
        body = self.block(f.body, dict(zip(f.inputs, kinds)))[0]
        return body, self.answer

    def shorter(self, f: Any, body: list[ast.stmt], inside: list[ast.stmt], other: str) -> list[ast.stmt]:
        """only the checks, and then the second function, if that is all that is different"""
        known = dict.fromkeys(f.inputs, self.comes_in)
        for i, s in enumerate(body):
            if told(body[i:]) == told(inside):
                if all(either(known[n], k) == k for n, k in zip(f.inputs, self.given[f.name])):
                    c = ast.Call(ast.Name(other, ast.Load()), [ast.Name(n, ast.Load()) for n in f.inputs], [])
                    return body[:i] + [ast.Return(c) if f.gives else ast.Expr(c)]
                return body
            if not (isinstance(s, ast.Assign) and called(s.value) in GIVES and isinstance(s.targets[0], ast.Name)):
                return body
            known[s.targets[0].id] = GIVES[called(s.value)]
        return body

    # --- what is surely needed as a number or a pair, before any function is called
    def needs(self, e: Any, out: dict[str, str]) -> bool:
        """variable -> its check, in `out`. False: a function was called, and what comes later waits for it"""
        def need(x: ast.expr, what: str) -> None:
            if isinstance(x, ast.Name):
                add(out, x.id, what)
        if isinstance(e, (ast.BinOp, ast.Compare)):
            a, b = (e.left, e.right) if isinstance(e, ast.BinOp) else (e.left, e.comparators[0])
            if isinstance(e, ast.Compare) and isinstance(e.ops[0], (ast.Is, ast.IsNot)):
                return self.needs(a.args[0], out)
            if not (self.needs(a, out) and self.needs(b, out)):
                return False
            if isinstance(e, ast.BinOp) or isinstance(e.ops[0], SMALLER):
                need(a, '.number')
                need(b, '.divisor' if isinstance(e, ast.BinOp) and isinstance(e.op, DIVIDES) else '.number')
            return True
        if isinstance(e, ast.Subscript):
            if not self.needs(e.value, out):
                return False
            need(e.value, '.pair')
            return True
        if isinstance(e, ast.Tuple):
            return all(self.needs(x, out) for x in e.elts)
        if isinstance(e, ast.UnaryOp):
            if not self.needs(e.operand, out):
                return False
            if not isinstance(e.op, ast.Not):
                need(e.operand, '.number')
            return True
        if isinstance(e, ast.IfExp):
            return self.needs(e.test, out) and not any(nodes([e.body, e.orelse], ast.Call))
        if isinstance(e, ast.BoolOp):
            return self.needs(e.values[0], out) and not any(nodes(e.values[1:], ast.Call))
        if isinstance(e, ast.Call):
            for x in e.args:
                if not self.needs(x, out):
                    break
            return False
        return True

    def first(self, body: list[ast.stmt]) -> dict[str, str]:
        """what these statements need before anything can be seen from outside"""
        out: dict[str, str] = {}
        new: set[str] = set()
        for s in map(plain, body):
            here: dict[str, str] = {}
            e = s.value if isinstance(s, (ast.Assign, ast.Return)) else s.test if isinstance(s, (ast.If, ast.While)) else None
            more = e is not None and self.needs(e, here)
            if more and isinstance(s, ast.Assign) and isinstance(s.targets[0], ast.Tuple) and isinstance(e, ast.Name):
                add(here, e.id, '.pair')
            for n, what in here.items():
                if n not in new:
                    add(out, n, what)
            if not more or not isinstance(s, (ast.Assign, ast.If)) or any(nodes([s], ast.Call, ast.While, ast.For, ast.Return, ast.Break)):
                break
            new |= {n.id for n in nodes([s], ast.Name) if isinstance(n.ctx, ast.Store)}
        return out

    def sure(self, needs: dict[str, str], known: Names) -> tuple[list[ast.stmt], Names]:
        """(the checks that are missing, what is known after them)"""
        out: list[ast.stmt] = []
        for n, what in needs.items():
            if n in known and not enough(known[n], what):
                out.append(ast.Assign([ast.Name(n, ast.Store())], check(what, ast.Name(n, ast.Load()))))
                known = {**known, n: GIVES[what]}
        return out, known

    def before(self, e: Any, known: Names) -> tuple[list[ast.stmt], Names]:
        needs: dict[str, str] = {}
        self.needs(e, needs)
        return self.sure(needs, known)

    # --- statements
    def block(self, body: list[ast.stmt], known: Optional[Names]) -> tuple[list[ast.stmt], Optional[Names]]:
        out: list[ast.stmt] = []
        for i, s in enumerate(body):
            if known is None:
                break
            checks, known = self.sure(self.first(body[i:]), known)
            made, known = self.statement(plain(s), known)
            out += checks + made
        return out or [ast.Pass()], known

    def statement(self, s: ast.stmt, known: Names) -> tuple[list[ast.stmt], Optional[Names]]:
        if isinstance(s, ast.Return):
            if s.value is None or isinstance(s.value, ast.Constant) and s.value.value is None:
                return [s], None
            out, known = self.before(s.value, known)
            e, k = self.value(s.value, known)
            self.answer = either(self.answer, k)
            return out + [ast.Return(e)], None
        if isinstance(s, ast.Break):
            self.ends[-1].append(known)
            return [s], None
        if isinstance(s, ast.Assign):
            out, known = self.before(s.value, known)
            t = s.targets[0]
            if isinstance(t, ast.Name):
                e, k = self.value(s.value, known)
                return out + [ast.Assign([t], e)], {**known, t.id: cut(k)}
            e, k = self.pair(s.value, known)
            a, b = k if isinstance(k, tuple) else (k, k)
            return out + [ast.Assign([t], e)], {**known, t.elts[0].id: a, t.elts[1].id: b}
        if isinstance(s, ast.If):
            out, known = self.before(s.test, known)
            test, yes, no = self.test(s.test, known)
            a, one = self.block(s.body, yes)
            b, two = self.block(s.orelse, no) if s.orelse else ([], no)
            return out + [ast.If(test, a, b)], both(one, two)
        if isinstance(s, (ast.While, ast.For)):
            return self.loop(s, known)
        if isinstance(s, ast.Expr):
            out, known = self.before(s.value, known)
            return out + [ast.Expr(self.value(s.value, known)[0])], known
        return [s], known

    def loop(self, s: Any, known: Names) -> tuple[list[ast.stmt], Optional[Names]]:
        counts = isinstance(s, ast.For)
        always = not counts and isinstance(s.test, ast.Constant) and bool(s.test.value)
        runs_at_all: Optional[ast.expr]                          # a test that says if the body runs, where that is easy to say
        if counts:
            runs_at_all, out, known = self.range(s, known)
        else:
            runs_at_all = s.test
            out, known = self.before(s.test, known)
        ahead: list[ast.stmt] = []
        inside = known                                           # what is known when the body starts
        if runs_at_all is not None and not any(called(c) in self.functions for c in nodes([runs_at_all], ast.Call)):
            needs = self.first(s.body)
            if counts:
                needs.pop(s.target.id, None)
            test, yes, _ = self.test(runs_at_all, known)
            ahead = self.sure(needs, yes)[0]
            if ahead:
                inside = self.sure(needs, known)[1]
                # the body needs it from its first time on. If it never runs, nothing is known after the loop
                out = out + (ahead if always else [ast.If(test, ahead, [])])
                known = inside if always else known
        while True:
            self.ends.append([])
            test, yes, no = (None, {**inside, s.target.id: NUMBER}, inside) if counts else self.test(s.test, inside)
            body, end = self.block(s.body, yes)
            ends = self.ends.pop()
            more = both(inside, end)
            if more == inside:
                break
            inside = more
        after = None if always else both(no, known if counts else self.test(s.test, known)[2])
        for e in ends:
            after = both(after, e)
        if counts:
            args = [self.need(x, '.divisor' if i == 2 else '.number', known) for i, x in enumerate(s.iter.args)]
            return out + [ast.For(s.target, ast.Call(s.iter.func, args, []), body, [])], after
        return out + [ast.While(test, body, [])], after

    def range(self, s: ast.For, known: Names) -> tuple[Optional[ast.expr], list[ast.stmt], Names]:
        """(a test that says if the body runs, the checks before the loop, what is known then)"""
        needs: dict[str, str] = {}
        args = s.iter.args
        for i, x in enumerate(args):
            if not self.needs(x, needs):
                break
            if isinstance(x, ast.Name):
                add(needs, x.id, '.divisor' if i == 2 else '.number')
        out, known = self.sure(needs, known)
        step = args[2] if len(args) == 3 else ast.Constant(1)
        down = isinstance(step, ast.UnaryOp) and isinstance(step.operand, ast.Constant)
        if not (down or isinstance(step, ast.Constant)) or not all(isinstance(x, (ast.Name, ast.Constant)) for x in args[:2]):
            return None, out, known
        a, b = args[:2] if len(args) > 1 else (ast.Constant(0), args[0])
        return ast.Compare(a, [ast.Gt() if down else ast.Lt()], [b]), out, known

    # --- expressions: (the same with its checks, its kind)
    def need(self, e: ast.expr, what: str, known: Names) -> ast.expr:
        made, k = self.value(e, known)
        return made if enough(k, what) or what == '.shift' and isinstance(e, ast.Constant) and type(e.value) is int else check(what, made)

    def pair(self, e: ast.expr, known: Names) -> tuple[ast.expr, Any]:
        made, k = self.value(e, known)
        return (made, k) if enough(k, '.pair') else (check('.pair', made), (ANY, ANY))

    def value(self, e: Any, known: Names) -> tuple[Any, Any]:
        if isinstance(e, ast.Name):
            k = known.get(e.id, ANY)
            out = ast.Name(e.id, ast.Load())
            out.number = is_number(k)
            return out, k
        if isinstance(e, ast.BinOp):
            what = '.divisor' if isinstance(e.op, DIVIDES) else '.shift' if isinstance(e.op, SHIFTS) else '.number'
            return ast.BinOp(self.need(e.left, '.number', known), e.op, self.need(e.right, what, known)), NUMBER
        if isinstance(e, ast.UnaryOp) and not isinstance(e.op, ast.Not):
            return ast.UnaryOp(e.op, self.need(e.operand, '.number', known)), NOT_0 if self.value(e.operand, known)[1] == NOT_0 else NUMBER
        if isinstance(e, ast.IfExp):
            test, yes, no = self.test(e.test, known)
            (a, one), (b, two) = self.value(e.body, yes), self.value(e.orelse, no)
            return ast.IfExp(test, a, b), either(one, two)
        if isinstance(e, ast.Tuple):
            (a, one), (b, two) = (self.value(x, known) for x in e.elts)
            return ast.Tuple([a, b], ast.Load()), (one, two)
        if isinstance(e, ast.Subscript):
            a, k = self.pair(e.value, known)
            return ast.Subscript(a, e.slice, ast.Load()), None if k is None else k[e.slice.value]
        if isinstance(e, ast.Call):
            f = called(e)
            if f == 'letters':
                return e, ANY
            args = [self.value(x, known) for x in e.args]
            out = ast.Call(e.func, [x for x, _ in args], e.keywords)
            if f in self.given:
                self.calls.add(f)
                self.given[f] = [cut(either(a, k)) for a, (_, k) in zip(self.given[f], args)]
            k = self.gives.get(f, ANY)
            out.number = is_number(k)
            return out, k
        assert isinstance(e, ast.Constant), ast.dump(e)
        return e, ANY if type(e.value) is str else NOT_0 if e.value else NUMBER

    def test(self, e: ast.expr, known: Names) -> tuple[ast.expr, Names, Names]:
        """(it, what is known if it holds, and if not)"""
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Not):
            t, yes, no = self.test(e.operand, known)
            return ast.UnaryOp(e.op, t), no, yes
        if isinstance(e, ast.BoolOp):
            t, yes, no = self.test(e.values[0], known)
            out = [t]
            for v in e.values[1:]:
                if isinstance(e.op, ast.And):
                    t, yes, other = self.test(v, yes)
                    no = both(no, other)
                else:
                    t, other, no = self.test(v, no)
                    yes = both(yes, other)
                out.append(t)
            return ast.BoolOp(e.op, out), yes, no
        if isinstance(e, ast.Compare):
            a, b, op = e.left, e.comparators[0], type(e.ops[0])
            if op in (ast.Is, ast.IsNot):
                x = a.args[0]
                made, k = self.value(x, known)
                same, what = known, {'int': '.number', 'tuple': '.pair'}.get(b.id)
                if isinstance(x, ast.Name) and what and not enough(k, what):
                    same = {**known, x.id: GIVES[what]}
                return ast.Compare(ast.Call(a.func, [made], []), e.ops, [b]), *((same, known) if op is ast.Is else (known, same))
            if op in SMALLER:
                x, y = self.need(a, '.number', known), self.need(b, '.number', known)
            else:
                x, y = self.value(a, known)[0], self.value(b, known)[0]
            yes, no = known, known
            for v, how, c in ((a, op, b), (b, TURNED.get(op, op), a)):
                if isinstance(v, ast.Name) and is_number(known.get(v.id)) and isinstance(c, ast.Constant) and type(c.value) is int:
                    not_0 = {**known, v.id: NOT_0}
                    yes, no = not_0 if WITHOUT_0[how](c.value) else yes, not_0 if WITHOUT_0[OPPOSITE[how]](c.value) else no
            return ast.Compare(x, e.ops, [y]), yes, no
        if isinstance(e, ast.Name) and is_number(known.get(e.id)):
            return self.value(e, known)[0], {**known, e.id: NOT_0}, known
        return self.value(e, known)[0], known, known


def add(needs: dict[str, str], n: str, what: str) -> None:
    """the first check counts, and .divisor is more than .number"""
    if n not in needs or needs[n] == '.number' and what == '.divisor':
        needs[n] = what
