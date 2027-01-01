"""From a Python file as people write it to Chyp definitions to read: what comes before and after the translator in translator.py.

- What the translator doesn't know is refused, with the line and the reason (Checker).
- `print` works where Python lets it: the world goes through every function that prints or calls one that does (Worlds).
- Names that the library of byssus has are changed (names_for).
What Python does beyond this (floats, texts as values, dicts, objects, exceptions, closures) stays outside: Chyp doesn't have it."""
import ast, os, re, warnings
from . import exporter, translator as T
from .letters import letters, text
from ..diagram import term
from ..specialize import PRELUDE

WORDS = set()
_t = T.words()
while _t:
    WORDS.add(_t[0][1])
    _t = _t[1]
RESERVED = {'range', 'type', 'int', 'tuple', 'str', 'letters', 'print'}       # these have a meaning here

BINARY = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*', ast.FloorDiv: '//', ast.Mod: '%', ast.BitAnd: '&', ast.BitOr: '|', ast.BitXor: '^', ast.LShift: '<<', ast.RShift: '>>'}
COMPARED = (ast.Lt, ast.Gt, ast.LtE, ast.GtE, ast.Eq, ast.NotEq)
TRUTH = 'this is True or False, and Chyp has only 1 and 0: write `1 if ... else 0`'
TEXT = 'Chyp values are whole numbers and pairs, so a text can only be printed'
WHY = {
    ast.Dict: 'Chyp has no dicts', ast.Set: 'Chyp has no sets', ast.List: 'Chyp has no lists that change: use pairs, (first, rest)',
    ast.ListComp: 'Chyp has no lists that change: use pairs, (first, rest)', ast.DictComp: 'Chyp has no dicts', ast.SetComp: 'Chyp has no sets',
    ast.GeneratorExp: 'generators are not translated', ast.Lambda: 'Chyp has no closures: write a function of its own',
    ast.JoinedStr: 'f-strings are not translated: give print several values, as in print("n is", n)', ast.Attribute: 'Chyp has no objects, so there is nothing after a dot',
    ast.Await: 'await is not translated', ast.Yield: 'generators are not translated', ast.YieldFrom: 'generators are not translated',
    ast.NamedExpr: ':= is not translated: give the name its value on a line before', ast.Starred: '* before a value is not translated',
    ast.Try: 'Chyp has no exceptions', ast.Raise: 'Chyp has no exceptions', ast.Assert: 'Chyp has no exceptions, so an assert cannot stop the program',
    ast.With: '`with` is not translated', ast.ClassDef: 'Chyp has no objects', ast.Import: 'no modules are translated', ast.ImportFrom: 'no modules are translated',
    ast.Global: 'Chyp has no variables outside functions: pass the value as an input and give it back', ast.Nonlocal: 'Chyp has no closures',
    ast.Delete: '`del` is not translated', ast.Match: '`match` is not translated: use `if`', ast.Continue: '`continue` is not translated: put the rest of the loop in an `if`',
    ast.FunctionDef: 'Chyp has no closures: put this function outside', ast.AsyncFunctionDef: 'async is not translated', ast.AnnAssign: 'type hints are not translated',
}


class Refused(Exception):
    """reasons: [(line, what is there, why not)]"""
    def __init__(self, file, reasons):
        self.reasons = reasons
        lines, said = [], {}
        for n, what, why in reasons:                  # the same reason once, with the other lines
            if why in said: lines[said[why]][1].append(str(n))
            else:
                said[why] = len(lines)
                lines.append((f'{file}:{n}: {f"`{what}`: " if what else ""}{why}', []))
        super().__init__('\n'.join(l + (f' (also in line {", ".join(dict.fromkeys(more))})' if more else '') for l, more in lines))


def is_text(e):
    return isinstance(e, ast.Constant) and type(e.value) is str


def is_none(e):
    return e is None or isinstance(e, ast.Constant) and e.value is None


def called(e):
    return e.func.id if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) else None


def nodes(body, *kinds):
    return [n for s in body for n in ast.walk(s) if isinstance(n, kinds)]


def stored(body):
    return {n.id for n in nodes(body, ast.Name) if isinstance(n.ctx, ast.Store)}


def fresh(name, used):
    while name in used:
        name += '_'
    used.add(name)
    return name


class Function:
    note = ''                                  # said above its definitions instead of its lines in the file

    def __init__(self, node, body):
        self.node, self.name, self.body = node, node.name, body
        self.inputs = [a.arg for a in node.args.args]
        self.gives = any(not is_none(r.value) for r in nodes(body, ast.Return))      # or only does something, as `void` in C
        self.calls = {called(c) for c in nodes(body, ast.Call)}


# ------------------------------------------------------------ what is not translated, and why
class Checker:
    def __init__(self, source, file):
        self.source, self.file, self.reasons, self.functions, self.start = source, file, {}, {}, None
        self.has_letters, self.taken = False, set(taken())

    def no(self, node, why):
        n = getattr(node, 'lineno', 1)
        what = (ast.get_source_segment(self.source, node) or '').split('\n')[0].strip() if hasattr(node, 'lineno') else ''
        self.reasons.setdefault((n, why), what if len(what) <= 60 else what[:57] + '...')

    def run(self, numbers=False):
        """numbers: only numbers come in, as from C"""
        try:
            with warnings.catch_warnings():
                warnings.simplefilter('ignore')
                tree = ast.parse(self.source)
                compile(self.source, self.file, 'exec')       # for what only this finds, such as a break outside a loop
        except SyntaxError as e:
            raise Refused(self.file, [(e.lineno or 1, (e.text or '').strip(), f'this is not Python: {e.msg}')])
        except ValueError as e:
            raise Refused(self.file, [(1, '', f'this is not Python: {e}')])
        top, first = [], None
        for i, s in enumerate(tree.body):
            if isinstance(s, ast.FunctionDef):
                if first:
                    self.no(first, 'this runs before a function below it exists: put it after the last function')
                    first = None
                self.declare(s)
            elif i == 0 and isinstance(s, ast.Expr) and is_text(s.value):
                pass
            elif isinstance(s, ast.ImportFrom) and s.module == 'letters' and [a.name for a in s.names] == ['letters']:
                self.has_letters = True
            else:
                first = first or s
                top += s.body if self.is_guard(s) else [s]
        if top:
            node = ast.parse('def start(): pass').body[0]
            node.lineno, node.name = top[0].lineno, ''
            self.start = Function(node, top)
        everything = [*self.functions.values()] + ([self.start] if self.start else [])
        for f in everything:
            self.function(f)
        self.prints = {f.name for f in everything if 'print' in f.calls}
        while more := {f.name for f in everything if f.name not in self.prints and f.calls & self.prints}:
            self.prints |= more
        for f in everything:
            self.uses(f)
        if not self.reasons and not everything:
            self.no(tree, 'there is no function here')
        if self.reasons:
            raise Refused(self.file, [(n, what, why) for (n, why), what in sorted(self.reasons.items(), key=lambda r: r[0][0])])
        from .kinds import Kinds
        self.numbers = numbers and not (self.prints or self.start or 'main' in self.functions)       # a function for C
        Kinds(self, self.numbers)
        if self.start:
            self.prints.add('')
        return self

    def is_guard(self, s):
        return isinstance(s, ast.If) and not s.orelse and ast.unparse(s.test) in ("__name__ == '__main__'",)

    def declare(self, s):
        a = s.args
        if s.name in self.functions:
            self.no(s, f'there are two functions named {s.name}')
        if s.name in RESERVED:
            self.no(s, f'{s.name} has a meaning of its own here: take another name')
        if s.decorator_list:
            self.no(s.decorator_list[0], 'decorators are not translated')
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults:
            self.no(s, 'inputs with *, / or a value of their own are not translated')
        if s.returns or any(x.annotation for x in a.args) or getattr(s, 'type_params', None):
            self.no(s, 'type hints are not translated')
        for x in a.args:
            self.name(x, x.arg)
        self.name(s, s.name)
        body = s.body[1:] if isinstance(s.body[0], ast.Expr) and is_text(s.body[0].value) else s.body
        self.functions[s.name] = Function(s, body)

    def name(self, node, name):
        if not name.isascii():
            self.no(node, 'names in Chyp have only the letters a to z')
        if name in ('print', 'range', 'type') and not isinstance(node, ast.FunctionDef):
            self.no(node, f'{name} has a meaning of its own here: take another name')

    # --- a block, with the names that surely have a value -> those after it, or None if it never gets there
    def function(self, f):
        self.f, self.loops = f, []
        self.local = {*f.inputs, *stored(f.body)}
        if self.block(f.body, set(f.inputs)) is not None and f.gives:
            self.no(f.node, f'{f.name} can end without a return, and Python then gives None, which Chyp does not have')

    def block(self, body, known):
        for i, s in enumerate(body):
            known = self.statement(s, known)
            if known is None:
                for later in body[i + 1:]:          # never runs, but it has to be something that we know
                    self.statement(later, set(self.local))
                return None
        return known

    def statement(self, s, known):
        self.known = known
        if isinstance(s, ast.Return):
            if is_none(s.value):
                if self.f.gives:
                    self.no(s, f'this gives None, which Chyp does not have, and {self.f.name} gives a value elsewhere')
            else:
                self.value(s.value)
            return None
        if isinstance(s, ast.Pass):
            return known
        if isinstance(s, ast.Break):
            if self.loops:
                self.loops[-1].append(known)
            return None
        if isinstance(s, ast.Assign):
            self.value(s.value)
            t = s.targets[0]
            if len(s.targets) > 1:
                self.no(s, 'one name at a time: write two lines')
                return known | stored([s])
            return self.target(t, known)
        if isinstance(s, ast.AugAssign):
            self.value(s.value)
            if not isinstance(s.target, ast.Name):
                return self.target(s.target, known)
            self.value(ast.copy_location(ast.Name(s.target.id, ast.Load()), s.target))
            if type(s.op) not in BINARY:
                self.operator(s, s.op)
            return known
        if isinstance(s, ast.If):
            self.test(s.test)
            a, b = self.block(s.body, known), self.block(s.orelse, known)
            return b if a is None else a if b is None else a & b
        if isinstance(s, (ast.While, ast.For)):
            if s.orelse:
                self.no(s.orelse[0], '`else` after a loop is not translated')
                self.block(s.orelse, set(self.local))
            inside = known
            if isinstance(s, ast.While):
                self.test(s.test)
            else:
                self.range_of(s)
                self.known = known
                if isinstance(s.target, ast.Name):
                    inside = self.target(s.target, known)
                else:
                    self.no(s.target, '`for` takes one name')
                    inside = known | stored([s.target])
            self.loops.append([])
            self.block(s.body, inside)
            ends = self.loops.pop()
            if isinstance(s, ast.While) and isinstance(s.test, ast.Constant) and s.test.value:
                return set.intersection(*ends) if ends else None
            return known
        if isinstance(s, ast.Expr):
            self.done(s.value)
            return known
        self.refuse(s)
        for n in ast.walk(s):                       # what is inside is not looked at, but its names may be used later
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                known = known | {n.id}
        return known

    def target(self, t, known):
        names = [t] if isinstance(t, ast.Name) else t.elts if isinstance(t, (ast.Tuple, ast.List)) else []
        if isinstance(t, (ast.Subscript, ast.Attribute)):
            self.no(t, 'nothing inside a value can change in Chyp: make a new pair')
        elif not all(isinstance(n, ast.Name) for n in names):
            self.no(t, 'only names can stand here')
        elif not isinstance(t, ast.Name) and len(names) != 2:
            self.no(t, 'Chyp has pairs only: two names, not more or less')
        for n in names:
            if isinstance(n, ast.Name):
                self.name(n, n.id)
        return known | stored([t])

    def range_of(self, s):
        c = s.iter
        if called(c) != 'range':
            self.no(c, '`for` goes through a range only')
            return
        if c.keywords or not 1 <= len(c.args) <= 3:
            self.no(c, 'range takes one, two or three inputs')
        for a in c.args:
            self.value(a)
        if len(c.args) == 3 and isinstance(c.args[2], ast.Constant) and c.args[2].value == 0:
            self.no(c, 'steps of 0 never get anywhere: Python stops here with an error')

    # --- expressions
    def refuse(self, n):
        if isinstance(n, ast.Constant):
            v = n.value
            if type(v) is str:
                self.no(n, TEXT)
            elif type(v) in (float, complex):
                self.no(n, 'Chyp has whole numbers only, no floats')
            elif v is None:
                self.no(n, 'Chyp has no None')
            else:
                self.no(n, TRUTH if type(v) is bool else 'Chyp does not have this value')
        else:
            self.no(n, WHY.get(type(n), 'this is not translated'))

    def operator(self, node, op):
        self.no(node, {ast.Div: '/ gives a float, and Chyp has whole numbers only: use //', ast.Pow: '** is not translated: write a function with a loop'}.get(type(op), 'this operation is not translated'))

    def value(self, e):
        if isinstance(e, ast.Constant):
            if type(e.value) is not int and not (type(e.value) is str and e.value in WORDS):
                self.refuse(e)
        elif isinstance(e, ast.Name):
            self.read(e)
        elif isinstance(e, ast.BinOp):
            if type(e.op) not in BINARY:
                self.operator(e, e.op)
            self.value(e.left); self.value(e.right)
        elif isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            self.value(e.operand)
        elif isinstance(e, ast.UnaryOp) and not isinstance(e.op, ast.Not):
            self.operator(e, e.op)
        elif isinstance(e, (ast.Compare, ast.UnaryOp)):
            self.no(e, TRUTH)
        elif isinstance(e, ast.BoolOp):
            self.no(e, '`and` and `or` are translated in a test only: write `... if ... else ...`')
        elif isinstance(e, ast.IfExp):
            self.test(e.test); self.value(e.body); self.value(e.orelse)
        elif isinstance(e, ast.Tuple):
            if len(e.elts) != 2:
                self.no(e, 'Chyp has pairs only: write (a, (b, c)) for more than two')
            for x in e.elts:
                self.value(x)
        elif isinstance(e, ast.Subscript):
            i = e.slice
            if not (isinstance(i, ast.Constant) and type(i.value) is int and i.value in (0, 1)):
                self.no(e, 'a pair has only [0] and [1]')
            self.value(e.value)
        elif isinstance(e, ast.Call):
            self.call(e, True)
        else:
            self.refuse(e)

    def test(self, e):
        if isinstance(e, ast.Constant) and type(e.value) is bool:
            return
        if isinstance(e, ast.BoolOp):
            for x in e.values:
                self.test(x)
        elif isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Not):
            self.test(e.operand)
        elif isinstance(e, ast.Compare):
            if len(e.ops) > 1:
                self.no(e, 'one comparison at a time: write a < b and b < c')
            elif isinstance(e.ops[0], (ast.Is, ast.IsNot)):
                t = e.comparators[0]
                if called(e.left) != 'type' or len(e.left.args) != 1 or not isinstance(t, ast.Name) or t.id not in ('int', 'tuple', 'str') or t.id in self.local:
                    self.no(e, '`is` is translated in `type(x) is int`, tuple or str only: use ==')
                else:
                    self.value(e.left.args[0])
                return
            elif not isinstance(e.ops[0], COMPARED):
                self.no(e, '`in` is not translated')
            for x in (e.left, *e.comparators):
                self.value(x)
        else:
            self.value(e)

    def read(self, e):
        if e.id in self.known:
            return
        if e.id in self.local:
            self.no(e, f'{e.id} may have no value here: give it one before')
        elif e.id in self.functions:
            self.no(e, 'a function is no value here, it can only be called')
        else:
            self.no(e, f'{e.id} gets no value in this function, and Chyp has no variables outside functions')

    def call(self, c, wanted):
        g = called(c)
        if g is None:
            if isinstance(c.func, ast.Attribute):
                self.refuse(c.func)
            else:
                self.no(c, 'only a function of this file can be called, by its name')
            return
        if c.keywords and g != 'print':
            self.no(c, 'inputs by name are not translated')
        if g == 'print':
            if wanted:
                self.no(c, 'print gives None, which Chyp does not have')
            for k in c.keywords:
                if k.arg not in ('sep', 'end') or not is_text(k.value):
                    self.no(c, 'of what print takes by name, only a text for `sep` or `end` is translated')
            for a in c.args:
                self.printed(a)
            return
        if g == 'letters' and self.has_letters and len(c.args) == 1 and is_text(c.args[0]):
            return
        f = self.functions.get(g)
        if g in self.local:
            self.no(c, f'{g} is a variable here, and only a function of this file can be called')
        elif g == 'range':
            self.no(c, 'range is translated in a `for` only')
        elif g == 'type':
            self.no(c, 'type is translated in `type(x) is int`, tuple or str only')
        elif f is None:
            self.no(c, f'{g} is no function of this file, and nothing else can be called')
        elif len(c.args) != len(f.inputs):
            self.no(c, f'{g} takes {len(f.inputs)} input{"s" * (len(f.inputs) != 1)}, not {len(c.args)}')
        elif wanted and not f.gives:
            self.no(c, f'{g} gives nothing back')
        for a in c.args:
            self.value(a)

    def printed(self, a):
        if is_text(a):
            return
        if is_conditional_text(a):
            self.test(a.test); self.printed(a.body); self.printed(a.orelse)
        else:
            self.value(a)

    def done(self, e):
        """a call that stands alone"""
        if isinstance(e, ast.Call):
            self.call(e, False)
        elif not is_text(e):
            self.no(e, 'this value is not used') if isinstance(e, (ast.Name, ast.Constant, ast.BinOp, ast.Compare)) else self.refuse(e)

    def uses(self, f):
        if not f.gives and f.name not in self.prints and f.name:
            self.no(f.node, f'{f.name} gives nothing back and prints nothing')
        for s in nodes(f.body, ast.Expr):
            g = called(s.value)
            if g in self.functions and g not in self.prints:
                self.no(s, f'this does nothing: {g} does not print, and its answer is not used')
        for c in nodes(f.body, ast.Call):
            if called(c) == 'print':
                for a in c.args:
                    if is_conditional_text(a) and any(called(x) in self.prints for b in (a.body, a.orelse) for x in nodes([b], ast.Call)):
                        self.no(a, 'a function that prints is called in one half of a choice between texts: use `if`')


def is_conditional_text(e):
    return isinstance(e, ast.IfExp) and any(is_text(x) or is_conditional_text(x) for x in (e.body, e.orelse))


def taken():
    """the words of small Python"""
    t = T.taken()
    while t:
        yield text(t[0])
        t = t[1]


# ------------------------------------------------------------ what stops the program. kinds.py says where
# check -> (its name in Chyp, what it does, the same in small Python). STOP is the box of Chyp
CHECKS = {
    '.number': ('py.number', 'the same number. It stops for anything else, as a sum does in Python', '''def NAME(a):
    if type(a) is int:
        return a
    return STOP(6)'''),
    '.pair': ('py.pair', 'the same pair. It stops for anything else, which has nothing inside', '''def NAME(a):
    if type(a) is tuple:
        return a
    return STOP(6)'''),
    '.divisor': ('py.divisor', 'the same number. It stops for 0, since nothing can be divided by it, and for what is no number', '''def NAME(a):
    if type(a) is int and a != 0:
        return a
    return STOP(6)'''),
    '.shift': ('py.shift', 'the same number. It stops below 0, since bits are not shifted by less than nothing, and for what is no number', '''def NAME(a):
    if type(a) is int and a >= 0:
        return a
    return STOP(6)'''),
}
STOP = 6                                       # an operation that is not supported, as in process.chyp
STOPPED = 'it divides by 0, takes a pair or a text for a number or a number for a pair, or shifts by a number below 0. Python stops there with an error, or joins or compares pairs, which is not translated'


# ------------------------------------------------------------ the world, through every function that prints
class Worlds:
    """Makes small Python without print. The world is one more input, the last, and comes back beside the answer: (answer, world).
    A function without an answer gives only the world. Calls that print are taken out of expressions, in the order in which Python does them."""

    def __init__(self, checked):
        self.c, self.functions, self.prints = checked, checked.functions, checked.prints
        every = list(self.functions.values()) + ([checked.start] if checked.start else [])
        self.used = {*self.functions, *RESERVED, *(n for f in every for n in (*f.inputs, *(x.id for x in nodes(f.body, ast.Name))))}
        self.used |= set(taken())
        self.helpers, self.made = {}, []                         # check -> its name here, and what it does
        self.world, self.texts, self.boxes = fresh('world', self.used), {}, {}
        self.every = every

    def helper(self, check):
        if check not in self.helpers:
            self.helpers[check] = own = fresh(CHECKS[check][0].replace('.', '_'), self.used)
            self.made.append(CHECKS[check][2].replace('NAME', own).replace('STOP', self.box('stop', 'stop', 1)))
        return self.helpers[check]

    def box(self, name, chyp, inputs):
        """a function that stands for a box of Chyp"""
        for k, (c, _) in self.boxes.items():
            if c == chyp:
                return k
        k = fresh(name, self.used)
        self.boxes[k] = (chyp, inputs)
        return k

    def run(self):
        out = []
        for f in self.every:
            node = ast.parse('def f(): pass').body[0]
            self.f, self.names = f, {}
            f.python = fresh('start', self.used) if f.name == '' else f.name
            self.numbers = numbers(f)
            # a variable with the name of a function or of a word that is taken gets another one
            for n in sorted({*f.inputs, *stored(f.body)}):
                if n in self.functions or n in RESERVED:
                    self.names[n] = fresh(n, self.used)
            node.name = f.python
            world = f.name in self.prints
            node.args.args = [ast.arg(self.names.get(a, a)) for a in f.inputs] + ([ast.arg(self.world)] if world else [])
            node.body = self.block(f.body)
            if world and not f.gives:
                node.body.append(ast.Return(self.name(self.world)))
            out.append(node)
        stubs = [ast.parse(f'def {k}({", ".join("abc"[:n - 1])}{", " if n > 1 else ""}w):\n    return w').body[0] for k, (_, n) in self.boxes.items()]
        text = '\n\n\n'.join([ast.unparse(ast.fix_missing_locations(n)) for n in stubs + out] + self.made) + '\n'
        return re.sub(r'^( *)\((\w+), (\w+)\) = ', r'\1\2, \3 = ', text, flags=re.M)       # Python 3.10 writes (a, b) = ...

    def name(self, n, store=False):
        return ast.Name(n, ast.Store() if store else ast.Load())

    def assign(self, to, e):
        t = [self.name(n, True) for n in to]
        return ast.Assign([t[0] if len(t) == 1 else ast.Tuple(t, ast.Store())], e)

    def io(self, e):
        return any(called(c) in self.prints for c in nodes([e], ast.Call))

    def block(self, body):
        out = []
        for s in body:
            out += self.statement(s)
            if isinstance(s, (ast.Return, ast.Break)):
                break
        return out or [ast.Pass()]

    def statement(self, s):
        if isinstance(s, ast.Return):
            if self.f.name not in self.prints:
                return [ast.Return(self.expression(s.value)[1])]
            if not self.f.gives:
                return [ast.Return(self.name(self.world))]
            before, e = self.expression(s.value)
            return before + [ast.Return(ast.Tuple([e, self.name(self.world)], ast.Load()))]
        if isinstance(s, ast.Assign):
            t = s.targets[0]
            if isinstance(t, ast.Name):
                if called(s.value) in self.prints:            # no name in between
                    return self.call(s.value, self.names.get(t.id, t.id))
                before, e = self.expression(s.value)
                return before + [self.assign([self.names.get(t.id, t.id)], e)]
            before, e = self.expression(s.value)
            return before + [self.assign([self.names.get(n.id, n.id) for n in t.elts], e)]
        if isinstance(s, ast.Break):
            return [ast.Break()]
        if isinstance(s, ast.AugAssign):
            before, e = self.expression(s.value)
            n = self.names.get(s.target.id, s.target.id)
            return before + [self.assign([n], ast.BinOp(self.name(n), s.op, e))]
        if isinstance(s, ast.If):
            before, t = self.test(s.test)
            return before + [ast.If(t, self.block(s.body), self.block(s.orelse) if s.orelse else [])]
        if isinstance(s, ast.While):
            before, t = self.test(s.test)
            if not before:
                return [ast.While(t, self.block(s.body), [])]
            stop = ast.If(ast.UnaryOp(ast.Not(), t), [ast.Break()], [])
            return [ast.While(ast.Constant(1), before + [stop] + self.block(s.body), [])]
        if isinstance(s, ast.For):
            before, args = self.several(s.iter.args)
            return before + [ast.For(self.name(self.names.get(s.target.id, s.target.id), True), ast.Call(self.name('range'), args, []), self.block(s.body), [])]
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
            return self.print(s.value) if called(s.value) == 'print' else self.call(s.value, None)
        return []

    # --- a value -> (what has to be done before, the value)
    def several(self, es):
        before, out = [], []
        for e in es:
            b, e = self.expression(e)
            before += b
            out.append(e)
        return before, out

    def new(self):
        return fresh('answer', self.used)

    def call(self, c, to):
        """a call that prints. to: the name for its answer, or None"""
        g = self.functions[called(c)]
        before, args = self.several(c.args)
        c = ast.Call(self.name(g.name), args + [self.name(self.world)], [])
        if not g.gives:
            return before + [self.assign([self.world], c)]
        return before + [self.assign([to or self.new(), self.world], c)]

    def expression(self, e):
        if called(e) in CHECKS:
            b, x = self.expression(e.args[0])
            return b, ast.Call(self.name(self.helper(called(e))), [x], [])
        if isinstance(e, ast.Name):
            return [], self.name(self.names.get(e.id, e.id))
        if isinstance(e, ast.Constant):
            return [], e
        if isinstance(e, ast.BinOp):
            b, (x, y) = self.several([e.left, e.right])
            return b, ast.BinOp(x, e.op, y)
        if isinstance(e, ast.UnaryOp):
            b, x = self.expression(e.operand)
            return b, ast.UnaryOp(e.op, x)
        if isinstance(e, ast.Tuple):
            b, out = self.several(e.elts)
            return b, ast.Tuple(out, ast.Load())
        if isinstance(e, ast.Subscript):
            b, x = self.expression(e.value)
            return b, ast.Subscript(x, e.slice, ast.Load())
        if isinstance(e, ast.IfExp):
            b, t = self.test(e.test)
            (yes, x), (no, y) = self.expression(e.body), self.expression(e.orelse)
            if not yes and not no:
                return b, ast.IfExp(t, x, y)
            n = self.new()
            return b + [ast.If(t, yes + [self.assign([n], x)], no + [self.assign([n], y)])], self.name(n)
        if called(e) in self.prints:
            n = self.new()
            return self.call(e, n), self.name(n)
        if called(e) == 'letters':
            return [], e
        b, args = self.several(e.args)
        return b, ast.Call(e.func, args, [])

    def test(self, e):
        if isinstance(e, ast.Constant) and type(e.value) is bool:
            return [], ast.Constant(int(e.value))
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Not):
            b, x = self.test(e.operand)
            return b, ast.UnaryOp(ast.Not(), x)
        if isinstance(e, ast.Compare):
            if isinstance(e.ops[0], (ast.Is, ast.IsNot)):
                b, x = self.expression(e.left.args[0])
                return b, ast.Compare(ast.Call(e.left.func, [x], []), e.ops, e.comparators)
            b, (x, y) = self.several([e.left, e.comparators[0]])
            return b, ast.Compare(x, e.ops, [y])
        if isinstance(e, ast.BoolOp):
            b, x = self.test(e.values[0])
            for v in e.values[1:]:
                more, y = self.test(v)
                if not more:
                    x = ast.BoolOp(e.op, [x, y])
                    continue
                n, one, zero = self.new(), ast.Constant(1), ast.Constant(0)     # y is only worked out if x does not decide
                more.append(self.assign([n], ast.IfExp(y, one, zero)))
                known = [self.assign([n], zero if isinstance(e.op, ast.And) else one)]
                b = b + [ast.If(x, more, known) if isinstance(e.op, ast.And) else ast.If(x, known, more)]
                x = self.name(n)
            return b, x
        return self.expression(e)

    # --- print
    def print(self, c):
        how = {k.arg: k.value.value for k in c.keywords}
        before, pieces = [], []
        for i, a in enumerate(c.args):
            if i:
                pieces.append(how.get('sep', ' '))
            b, p = self.piece(a)
            before += b
            pieces.append(p)
        pieces.append(how.get('end', '\n'))
        return before + self.write(pieces)

    def piece(self, a):
        if is_text(a):
            return [], a.value
        if is_conditional_text(a):
            b, t = self.test(a.test)
            return b, (t, self.piece(a.body)[1], self.piece(a.orelse)[1])
        if isinstance(a, ast.Constant) and type(a.value) is int:
            return [], str(a.value)
        b, x = self.expression(a)
        n = is_number(a, self.numbers)
        if n and isinstance(x, ast.UnaryOp) and isinstance(x.operand, ast.Constant):
            return b, str(-x.operand.value)
        return b, (self.box('write_number', 'py.write.number', 2) if n else self.box('write_value', 'py.write', 2), x)

    def write(self, pieces):
        out, i = [], 0
        while i < len(pieces):
            p = pieces[i]
            i += 1
            if type(p) is str:
                while i < len(pieces) and type(pieces[i]) is str:
                    p += pieces[i]
                    i += 1
                if p:
                    if p not in self.texts:
                        self.texts[p] = f'py.text.{len(self.texts) + 1}'
                    out.append(self.assign([self.world], ast.Call(self.name(self.box('write_text', self.texts[p], 1)), [self.name(self.world)], [])))
            elif len(p) == 3:
                out.append(ast.If(p[0], self.write([p[1]]) or [ast.Pass()], self.write([p[2]]) or [ast.Pass()]))
            else:
                out.append(self.assign([self.world], ast.Call(self.name(p[0]), [p[1], self.name(self.world)], [])))
        return out


def is_number(e, names):
    """surely a number, whatever comes in"""
    if isinstance(e, ast.IfExp):
        return is_number(e.body, names) and is_number(e.orelse, names)
    return getattr(e, 'number', False) or isinstance(e, (ast.BinOp, ast.UnaryOp)) or isinstance(e, ast.Constant) and type(e.value) is int or isinstance(e, ast.Name) and e.id in names


def numbers(f):
    """the variables that are never anything but a number"""
    names = stored(f.body) - set(f.inputs)
    while True:
        bad = set()
        for s in nodes(f.body, ast.Assign):
            for t in s.targets:
                if not isinstance(t, ast.Name):
                    bad |= stored([t])
                elif not is_number(s.value, names):
                    bad.add(t.id)
        if not bad & names:
            return names
        names -= bad


# ------------------------------------------------------------ names, and the file
HELPERS = {
    'py.write.number': ('# number, world -> world', 2, 'cons ; write.number'),
    'py.write': ('# any value as Python prints it: 7, or (1, (2, 3)). Value, world -> world', 2, 'copy * id ; (pairp * quote.py.write.pair * quote.write.atom ; ite) * cons ; run'),
    'py.write.pair': ('', 1, 'unpair ; unpair * (n.40 * id ; write.char) ; sw * id ; id * (py.write.in ; n.44 * id ; write.char ; n.32 * id ; write.char) ; py.write.in ; n.41 * id ; write.char'),
    'py.write.in': ('# the same inside a pair, where Python puts a text in quotes', 2, 'copy * id ; (pairp * quote.py.write.pair * quote.py.write.atom ; ite) * cons ; run'),
    'py.write.atom': ('', 1, 'copy ; ((fst ; copy ; id * (id * n.0 ; add) ; eq) * quote.write.number * quote.py.write.quoted ; ite) * id ; run'),
    'py.write.quoted': ('', 1, 'unpair ; id * (n.39 * id ; write.char) ; cons ; write.name ; n.39 * id ; write.char'),
}


def text_box(t):
    """world -> world"""
    if re.fullmatch(r'[A-Za-z0-9 ]+\n', t):
        return f'n.1 * s.{t[:-1].replace(" ", "_")} * id ; write.text'
    out = []
    for p in re.findall(r'[A-Za-z0-9_]+|[^A-Za-z0-9_]', t):
        out += [f'n.1 * s.{p} * id ; write.symbol'] if re.match(r'\w', p) and p.isascii() else [f'n.{b} * id ; write.char' for b in p.encode('utf-8', 'surrogatepass')]
    return ' ; '.join(out)


_library = {}


def read(path):
    with open(path, encoding='utf-8') as f:
        return f.read()


def library(module='lib.process'):
    """the names that a file has when it imports this"""
    if module not in _library:
        found, todo, seen = set(), [module], set()
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            seen.add(m)
            source = read(os.path.join(PRELUDE, *m.split('.')[1:]) + '.chyp')
            found |= set(re.findall(r'^(?:gen|def|let|rule|rewrite)\s+([\w.]+)', source, re.M))
            todo += [x for x in re.findall(r'^import\s+([\w.]+)', source, re.M) if x.startswith('lib.')]
        grammar = read(os.path.join(os.path.dirname(PRELUDE), 'kernel', 'parser.py'))
        _library[module] = found | set(re.findall(r'"([a-z]\w*)"', grammar)) | {'id', 'id0', 'sw'}
    return _library[module]


def names_for(functions, start, wrapped, helpers_too=()):
    """name in Python -> name in Chyp, and what to say about it. What the library has, or Chyp itself, can't be used again."""
    lib, out, notes, used = library(), {}, [], {*helpers_too}
    lib_first = {n.split('.')[0] for n in lib if re.search(r'\.(loop\d*|then\d+|else\d+)\b', n)}
    for n in functions:
        new = n
        if n == start:
            new = 'py.start'
        elif n == 'main' and wrapped:
            new = 'py.main'
        elif n in lib or n in lib_first or n in ('py', 'n', 's', 'quote') or re.search(r'_(then|else)\d+$', n):
            new = 'py.' + n
        while new in used or new in HELPERS or new in lib or re.search(r'_(then|else)\d+$', new) or re.match(r'py\.(text|write|start)$', new) and n != start:
            new += '_'
        used.add(new)
        out[n] = new
        if new != n and n != start and not (n == 'main' and wrapped):
            notes.append(f'{n} is {new} here: the library or Chyp itself has something named {n}.' if n in lib else f'{n} is {new} here.')
    return out, notes


class Writer(exporter.Writer):
    def __init__(self, functions, names, boxes):
        super().__init__(choices(functions), '')
        for key in self.table:
            f = text(key if type(key[0]) is int else key[0])
            if type(key[0]) is int:
                self.names[key] = boxes[f][0] if f in boxes else names[f]
            else:
                self.names[key] = names[f] + self.names[key][len(f):]

    def write(self, key):
        """[(name, inputs, chyp)]"""
        functions = super().write(key)
        new = {n: re.sub(r'_(then|else)(\d+)$', r'.\1\2', n) for f in functions for n in (f.name,) if f.name != self.names[key]}
        # the sides of a choice inside a side: every part of the name
        full = lambda n: re.sub(r'_(then|else)(\d+)(?=_|$)', r'.\1\2', n)
        new = {n: self.names[key] + full(n[len(self.names[key]):]) for n in new}
        change = lambda t: re.sub(r'[\w.]+', lambda m: 'quote.' + new[m[0][6:]] if m[0][:6] == 'quote.' and m[0][6:] in new else new.get(m[0], m[0]), t)
        return [(new.get(f.name, f.name), f.inputs, change(term(f.body))) for f in functions]


def choices(v):
    """as exporter.boxes, but fst and snd are functions like any other here"""
    if type(v) is not tuple:
        return v
    if v[0] == 'if' and v[1][1][1][1] == 0:
        t, (a, (b, _)) = v[1]
        return ('if', (choices(t), (choices(a), (choices(b), ((('id', 0), ('id', 0)), ('S', 0))))))
    return (choices(v[0]), choices(v[1]))


def small(source, file='file.py', numbers=False):
    """(the checked file, the same without print in small Python, Worlds)"""
    checked = Checker(source, file).run(numbers)
    worlds = Worlds(checked)
    return checked, ('from letters import letters\n\n\n' if checked.has_letters else '') + worlds.run(), worlds


def translate(source, file='file.py'):
    """a Chyp file. Raises Refused, with the lines and the reasons"""
    return translated(source, file)[0]


def translated(source, file='file.py', numbers=False):
    """(a Chyp file, {function in Python: its name there}). numbers: only numbers come in, as from C"""
    checked, simple, worlds = small(source, file, numbers)
    checks = {n: CHECKS[k][:2] for k, n in worlds.helpers.items()}
    made = T.functions_of(T.read_functions(T.pieces(letters(simple))))
    assert made, f'front.py let something through that the translator does not know:\n{simple}'
    start = checked.start
    f = checked.functions.get('main')
    entry = None                                   # the function that a program starts with, if that needs a main around it
    if start:
        entry = start
        body = [s for s in start.body if not isinstance(s, ast.Pass)]
        if len(body) == 1 and isinstance(body[0], ast.Expr) and called(body[0].value) in checked.functions and not body[0].value.args:
            entry = checked.functions[called(body[0].value)]          # only main(), or another one
    elif f and 'main' in checked.prints and (len(f.inputs) == 0 or len(f.inputs) == 2 and not f.gives):
        entry = f
    order = [g.python for g in worlds.every if not (g is start and entry is not start)]
    names, notes = names_for(order, start.python if start else None, entry is not None, {c for c, _ in checks.values()})
    w = Writer(made, {**names, **{n: c for n, (c, _) in checks.items()}, **({start.python: 'py.start'} if start else {})}, worlds.boxes)
    parts, defs = [], []
    lines = source.splitlines()

    def definitions(name):
        mine = [k for k in w.table if text(k if type(k[0]) is int else k[0]) == name]
        here = [d for k in sorted(mine, key=lambda k: type(k[0]) is int) for d in reversed(w.write(k))]
        defs.extend(here)
        return [f'def {n} = {t}' for n, _, t in here]

    for n, (_, what) in checks.items():
        parts.append('\n'.join([f'# {what}'] + definitions(n)))
    for g in worlds.every:
        if g.python not in order:
            continue
        last = max(s.end_lineno for s in g.body) if g.body else g.node.end_lineno
        first = g.node.lineno
        while g is not start and first > 1 and lines[first - 2].startswith('#'):
            first -= 1
        said = ['# ' + g.note] if g.note else ['# ' + l if l else '#' for l in lines[first - 1:last]]
        parts.append('\n'.join(said + definitions(g.python)))
    # what print needs
    needed = [c for c, _ in worlds.boxes.values() if c in HELPERS]
    if 'py.write' in needed:
        needed += ['py.write.pair', 'py.write.in', 'py.write.atom', 'py.write.quoted']
    helpers = [(n, HELPERS[n][1], HELPERS[n][2]) for n in HELPERS if n in needed] + [(n, 1, text_box(t)) for t, n in worlds.texts.items()]
    if helpers:
        head = ['# what print writes here: world -> world']
        for n, _, t in helpers:
            head += ([HELPERS[n][0]] if n in HELPERS and HELPERS[n][0] else []) + [f'def {n} = {t}']
        parts.insert(0, '\n'.join(head))
    if entry:
        n = names[entry.python]
        chyp = ('' if entry.inputs else 'no.arguments ; ') + n
        if not entry.gives:
            chyp += ' ; exit.zero'
        elif start:
            chyp += ' ; snd ; exit.zero'
        parts.append('# argc, argv, world -> (status . world)\n' + f'def main = {chyp}')
        helpers.append(('main', 3, chyp))
    every = helpers + defs
    prints = bool(entry or checked.prints or f and len(f.inputs) == 3)       # a main with argc, argv, world is a program too
    constants = {m for _, _, t in every for m in re.findall(r'(?<![\w.])(?:n|s|quote)\.[\w.]+', t)}
    spells = any(re.search(r'(?<![\w.])spell(?![\w.])', t) for _, _, t in every)
    gens = sorted([f'gen {c} : 0 -> 1' for c in constants] + [f'gen {n} : {i} -> 1' for n, i, _ in every])
    bits = any(re.search(r'(?<![\w.])(band|bor|bxor|shl|shr)(?![\w.])', t) for _, _, t in every)
    stops = any(re.search(r'(?<![\w.])stop(?![\w.])', t) for _, _, t in every)
    head = [f'# Made from {os.path.basename(file)}'] + ['# Only numbers come in, as from C. `byssus run` has the checks for anything else.'] * checked.numbers + ['# ' + n for n in notes]
    chyp = '\n'.join(head + ['import lib.process' if prints else 'import lib.run'] + ['import lib.native'] * (stops and not prints) + ['import lib.bits'] * (bits and not prints) + (['import spell'] if spells else []) + [''] + gens + [''] + ['\n\n'.join(parts)]) + '\n'
    return chyp, {n: names[n] for n, f in checked.functions.items() if not f.note}
