"""Made-up programs for test_translate.py, and how to run them in Python and in Chyp."""
import ast
import contextlib
import io
import os
import random
import re
import signal
import sys
from pathlib import Path

from byssus.loader import load
from byssus.python import front, translator as T
from byssus.python.letters import letters, text
from byssus.runtime import Runtime, _poke

FOLDER = Path(__file__).parents[1] / 'examples' / 'from-python'
sys.path[:0] = [str(FOLDER), str(FOLDER / 'python')]          # make.py, and letters.py for programs in small Python


class Late(Exception):
    pass


def alarm(*_):
    raise Late()


STOPS = (TypeError, ZeroDivisionError, ValueError, UnboundLocalError, NameError, IndexError, OverflowError, MemoryError)


def answer(f, *a, seconds=2):
    """('answer', v), or why there is none. Some made-up programs never end"""
    before = signal.signal(signal.SIGALRM, alarm)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return ('answer', f(*a))
    except Late:
        return ('late', 0)
    except RecursionError:
        return ('deep', 0)
    except STOPS as e:
        return ('stops', type(e).__name__)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, before)


class Careful(ast.NodeTransformer):
    """Python that stops where + gets something that is no number, and [0] no pair. Python itself joins pairs, and
    small Python counts them as 0"""
    def visit_BinOp(self, n):
        self.generic_visit(n)
        n.left, n.right = [ast.Call(ast.Name('_number', ast.Load()), [x], []) for x in (n.left, n.right)]
        return ast.fix_missing_locations(n)
    def visit_AugAssign(self, n):
        return self.visit(ast.copy_location(ast.Assign([n.target], ast.BinOp(ast.Name(n.target.id, ast.Load()), n.op, n.value)), n))
    def visit_Compare(self, n):
        self.generic_visit(n)
        if type(n.ops[0]) in (ast.Lt, ast.Gt, ast.LtE, ast.GtE):
            n.left, n.comparators = ast.Call(ast.Name('_number', ast.Load()), [n.left], []), [ast.Call(ast.Name('_number', ast.Load()), [x], []) for x in n.comparators]
        return ast.fix_missing_locations(n)
    def visit_Subscript(self, n):
        self.generic_visit(n)
        n.value = ast.Call(ast.Name('_pair', ast.Load()), [n.value], [])
        return ast.fix_missing_locations(n)


def _number(a):
    if type(a) is not int: raise TypeError('no number')
    if abs(a) > 1 << 100000: raise OverflowError()
    return a
def _pair(a):
    if type(a) is not tuple: raise TypeError('no pair')
    return a


def small_python(y, careful=False):
    """The text as Python itself understands it: the last function, whose inputs come as pairs in pairs"""
    scope = {'_number': _number, '_pair': _pair}
    tree = ast.parse(text(y))
    if careful: tree = Careful().visit(tree)
    exec(compile(tree, 'program', 'exec'), scope)
    f = [v for k, v in scope.items() if callable(v) and k not in ('letters', '_number', '_pair', '__builtins__')][-1]
    n = f.__code__.co_argcount
    def go(x):
        a = []
        for _ in range(n - 1): a.append(x[0]); x = x[1]
        return f(*a, x)
    return go


INPUTS = [0, 1, 2, 7, -3, 300, 'seq', (5, 3), (2, (3, 4)), ((1, 2), (3, 0)), (0, 0), (('op', 'fst'), (8, 9)), (12, (0, (5, 0)))]


# ------------------------------------------------------------ made-up programs
WORDS, t = [], T.words()
while t: WORDS.append(t[0][1]); t = t[1]
OPS = ['fst', 'snd', 'pairp', 'eq', 'lt', 'add', 'sub', 'mul', 'div', 'mod', 'ite', 'pev', 'comp', 'dyn', 'assoc', 'band', 'bor', 'bxor', 'shl', 'shr', 'wrap']


def value(R, n):
    if n <= 0 or R.random() < .3: return R.choice([0, 1, 2, -1, 10, 97, 255, 300, R.randrange(-9, 99), R.choice(WORDS), 10**30, letters('hello, it\'s \\ me\n')])
    return (value(R, n - 1), value(R, n - 1))


def code(R, n):
    if n <= 0: return R.choice([('id', 0), ('const', value(R, 2)), ('op', R.choice(OPS))])
    k = R.random()
    if k < .35: return ('seq', (code(R, n - 1), code(R, n - 1)))
    if k < .7: return ('fork', (code(R, n - 1), code(R, n - 1)))
    if k < .85: return ('if', (code(R, n - 1), (code(R, n - 1), code(R, n - 1))))
    if k < .9: return ('seq', (('fork', (('const', code(R, n - 2)), code(R, n - 1))), ('op', 'run')))
    if k < .93: return ('op', 'run')
    if k < .96: return value(R, 2)
    return code(R, 0)


def expr(R, vs, fs, n, test=False):
    if test:
        k = R.random()
        if k < .5: return f'{expr(R, vs, fs, n - 1)} {R.choice(["<", ">", "<=", ">=", "==", "!="])} {expr(R, vs, fs, n - 1)}'
        if k < .6: return f'not {R.choice(vs)}'
        if k < .75 and n > 0: return f'({expr(R, vs, fs, n - 1, True)} {R.choice(["and", "or"])} {expr(R, vs, fs, n - 1, True)})'
        if k < .85: return f'type({R.choice(vs)}) is {R.choice(["", "not "])}{R.choice(["int", "tuple", "str"])}'
        return R.choice(vs)
    if n <= 0: return R.choice([*vs, *vs, str(R.randrange(12)), '-1'])
    k = R.random()
    if k < .5: return f'({expr(R, vs, fs, n - 1)} {R.choice(["+", "-", "*", "//", "%", "&", "|", "^", "+", "-"])} {expr(R, vs, fs, n - 1)})'
    if k < .6: return f'{expr(R, vs, fs, n - 1)} + {expr(R, vs, fs, n - 1)} * {expr(R, vs, fs, 0)} - {R.choice(vs)}'
    if k < .7: return f'({expr(R, vs, fs, n - 1)}, {expr(R, vs, fs, n - 1)}){R.choice(["[0]", "[1]", "[0]", ""])}'
    if k < .85: return f'({expr(R, vs, fs, n - 1)} if {expr(R, vs, fs, n - 1, True)} else {expr(R, vs, fs, n - 1)})'
    if fs:
        f, m = R.choice(fs); return f'{f}({", ".join(expr(R, vs, fs, n - 1) for _ in range(m))})'
    return R.choice(vs)


def block(R, vs, fs, n, pad, loops):
    vs, out = list(vs), []
    for _ in range(R.randrange(1, 4)):
        k = R.random()
        if k < .5:
            v = R.choice('abcxyz'); out.append(f'{pad}{v} = {expr(R, vs, fs, 2)}'); vs.append(v)
        elif k < .6: out.append(f'{pad}{R.choice(vs)} {R.choice(["+=", "-=", "*="])} {expr(R, vs, fs, 1)}')
        elif k < .7: a, b = R.sample('abcxyz', 2); out.append(f'{pad}{a}, {b} = ({expr(R, vs, fs, 1)}, {expr(R, vs, fs, 1)})'); vs += [a, b]
        elif k < .9 and n > 0:
            out.append(f'{pad}if {expr(R, vs, fs, 1, True)}:'); out += block(R, vs, fs, n - 1, pad + '    ', loops)[0]
            if R.random() < .3: out.append(f'{pad}    return {expr(R, vs, fs, 1)}')
            if R.random() < .3: out.append(f'{pad}elif {expr(R, vs, fs, 1, True)}:'); out += block(R, vs, fs, n - 1, pad + '    ', loops)[0]
            if R.random() < .5: out.append(f'{pad}else:  # or'); out += block(R, vs, fs, n - 1, pad + '    ', loops)[0]
        elif n > 0 and R.random() < .5:
            # `for`, and `while True`, which has to break: after a few rounds it always does
            i = f'i{loops[0]}'; loops[0] += 1; k = R.random(); before = list(vs)
            if k < .7:
                how = R.choice(['{0}', '{0}, {1}', '{0}, {1}, 2', '{1}, {0}, -1', '{0}, {1}, {2}']).format(expr(R, vs, fs, 0), R.randrange(6), R.choice(vs))
                v = R.choice([i, i, R.choice('abcxyz')]); out.append(f'{pad}for {v} in range({how}):'); inside = vs + [v]
            else:
                out += [f'{pad}{i} = {R.randrange(4)}', f'{pad}while {R.choice(["True", "1"])}:', f'{pad}    {i} = {i} - 1', f'{pad}    if {i} < 0:', f'{pad}        break']; inside = vs = vs + [i]
            b, inner = block(R, inside, fs, n - 1, pad + '    ', loops); out += b
            if R.random() < .6: out += [f'{pad}    if {expr(R, inside, fs, 1, True)}:'] + ([f'{pad}        {R.choice(vs)} = {expr(R, inside, fs, 1)}'] if R.random() < .5 else []) + [f'{pad}        break']
            if R.random() < .3: out += [f'{pad}    if {expr(R, inside, fs, 1, True)}:', f'{pad}        return {expr(R, inside, fs, 1)}']
            if R.random() < .3: out.append(f'{pad}    {R.choice(vs)} += {expr(R, inside, fs, 1)}')
        elif n > 0:
            i = f'i{loops[0]}'; loops[0] += 1
            out += [f'{pad}{i} = {R.randrange(5)}', f'{pad}while {i} > 0:', f'{pad}    {i} = {i} - 1']
            b, _ = block(R, vs + [i], fs, n - 1, pad + '    ', loops); out += b
            if R.random() < .2: out += [f'{pad}    if {expr(R, vs, fs, 1, True)}:', f'{pad}        return {i}']
    return out or [pad + 'pass'], vs


def small_program(R):
    fs, out = [], []
    for i in range(R.randrange(1, 4)):
        ps = R.sample('abcxyz', R.randrange(1, 4)); body, vs = block(R, ps, fs, 2, '    ', [0])
        out += [f'def f{i}({", ".join(ps)}):', *body, f'    return {expr(R, vs, fs, 2)}', '']
        if R.random() < .3: out.append('# a remark')
        fs.append((f'f{i}', len(ps)))
    return '\n'.join(out), len(ps)


def shaped(R, n):
    v = R.choice([0, 1, 2, 3, 5, 10, -4, 77, (1, 2), 'seq'] if R.random() < .2 else [0, 1, 2, 3, 5, 10, -4, 77])
    return v if n == 1 else (v, shaped(R, n - 1))


def change(R, s):
    for _ in range(R.choice([1, 1, 1, 2])):
        i = R.randrange(len(s)); k = R.random()
        if k < .4: s = s[:i] + s[i + 1:]
        elif k < .7: s = s[:i] + R.choice(' \n():=+-*/%<>[],01ab\'"#\\&|^~.;@éif') + s[i:]
        elif k < .85: j = R.randrange(len(s)); s = s[:i] + s[j:j + R.randrange(9)] + s[i:]
        else: l = s.split('\n'); j = R.randrange(len(l)); l[j] = R.choice(['  ', '    ', '\t', '']) + l[j].strip(); s = '\n'.join(l)
        s = s or 'x'
    return s


# ------------------------------------------------------------ files as people write them, with print
NAMES = ['failed', 'leave', 'id', 'sw', 'theorem', 'proof', 'gcd', 'show', 'digits', 'f_then1', 'main', 'start', 'number', 'copy', 'loop', 'world', 'write_text', 'py', 'n', 'print_value', 'answer']
TEXTS = ['a', 'hello world', 'n =', ' two  spaces ', "it's", '', 'under_score', 'é ñ', 'x\ty', '10', 'the end.', 'a_b c', '%d \\ "q"']


def argument(R, vs, fs):
    k = R.random()
    if k < .35: return repr(R.choice(TEXTS))
    if k < .5: return f'{R.choice(TEXTS)!r} if {expr(R, vs, fs, 1, True)} else {R.choice([repr(R.choice(TEXTS)), R.choice(vs)])}'
    if k < .6: return f'({R.choice(vs)}, {expr(R, vs, [], 1)})'
    return expr(R, vs, fs, 1)


def printing(R, vs, fs):
    how = ''.join(f', {k}={R.choice(["", " ", ", ", "-", "."])!r}' for k in ('sep', 'end') if R.random() < .15)
    a = ', '.join(argument(R, vs, fs) for _ in range(R.randrange(4)))
    return f'print({a}{how})' if a else f'print({how[2:]})'


def printing_program(R):
    """a file, with print anywhere"""
    source = small_program(R)[0]
    tree = ast.parse(source); sizes = []
    for f in tree.body:
        ps = [a.arg for a in f.args.args]
        fs = list(sizes)
        if fs and R.random() < .5: fs = fs[-1:]
        def into(body):
            for s in list(body):
                for b in ('body', 'orelse'):
                    if getattr(s, b, None): into(getattr(s, b))
            if R.random() < .45:
                body.insert(R.randrange(len(body) + (not isinstance(body[-1], (ast.Return, ast.Break)))), ast.parse(printing(R, ps, fs)).body[0])
        into(f.body)
        used = any(front.called(c) == f.name for g in tree.body for c in ast.walk(g))
        if R.random() < .5 and not used and not any(isinstance(n, ast.Return) for s in f.body[:-1] for n in ast.walk(s)):
            f.body[-1] = ast.parse(printing(R, ps, fs)).body[0]        # a function without an answer
            f.done = True
        else: sizes.append((f.name, len(ps)))
    void = [(f.name, len(f.args.args)) for f in tree.body if hasattr(f, 'done')]
    for f in tree.body:
        if void and not hasattr(f, 'done') and R.random() < .7:
            g, n = R.choice(void); ps = [a.arg for a in f.args.args]
            if not any(front.called(c) == f.name for h in tree.body if h.name == g for c in ast.walk(h)):
                f.body.insert(0, ast.parse(f'{g}({", ".join(expr(R, ps, [], 1) for _ in range(n))})').body[0])
    names = dict(zip((f.name for f in tree.body), R.sample(NAMES, len(tree.body))))
    if R.random() < .3: names = {n: n for n in names}
    out = [ast.unparse(f) for f in tree.body]
    top = []
    for f in tree.body:
        n = len(f.args.args)
        call = lambda: f'{f.name}({", ".join(str(R.choice([0, 1, 2, 3, 5, -4, 77])) for _ in range(n))})'
        for _ in range(2): top.append(call() if hasattr(f, 'done') else f'print({call()})')
    if R.random() < .3: top = ["if __name__ == '__main__':"] + ['    ' + l for l in top]
    elif R.random() < .4: top = ['def go():'] + ['    ' + l for l in top] + ['', '', 'go()']
    s = '\n\n\n'.join(out + ['\n'.join(top)]) + '\n'
    return re.sub(r'\bf\d\b', lambda m: names.get(m[0], m[0]), s)


def python(source):
    """what Python prints"""
    out = io.StringIO()
    code = compile(Careful().visit(ast.parse(source)), 'program', 'exec')

    def go():
        with contextlib.redirect_stdout(out):
            exec(code, {'_number': _number, '_pair': _pair, '__name__': '__main__'})
        return out.getvalue().encode()
    return answer(go)


STACK = 1 << 20


def interpreted(path):
    """exit status and output, by running `start` in Python, as tests/test_native.py of byssus does"""
    rt = Runtime(load(path))
    status, printed = rt.call('start', [rt.quotes['main'], STACK, (_poke(((STACK, 8), 0), 0), 0)])
    parts = []
    while isinstance(printed, tuple):
        printed, (_, data) = printed
        if isinstance(data, str): parts.append((data.replace('_', ' ') + '\n').encode())
        else:
            out = b''
            while isinstance(data, tuple):
                out += bytes([data[0]]) if isinstance(data[0], int) else str(getattr(data[0], 'name', data[0])).encode()
                data = data[1]
            parts.append(out)
    return status, b''.join(reversed(parts))


REFUSED = [
    ('def f(x):\n    return x + 1.5\n', 2, 'floats'), ('def f(x):\n    return x / 2\n', 2, 'use //'), ('def f(x):\n    return {x: 1}\n', 2, 'dicts'),
    ('def f(x):\n    return [x]\n', 2, 'lists'), ('class A:\n    pass\n', 1, 'objects'), ('def f(x):\n    return x.y\n', 2, 'objects'),
    ('def f(x):\n    try:\n        return x\n    except E:\n        return 0\n', 2, 'exceptions'), ('def f(x):\n    raise x\n', 2, 'exceptions'),
    ('def f(x):\n    g = lambda y: x\n    return x\n', 2, 'closures'), ('def f(x):\n    def g():\n        return x\n    return 1\n', 2, 'closures'),
    ('def f(x):\n    return "text"\n', 2, 'only be printed'), ('def f(x):\n    x[0] = 1\n    return x\n', 2, 'can change'),
    ('def f(x):\n    for a in x:\n        pass\n    return 1\n', 2, 'range only'), ('def f(x):\n    for a in range(x):\n        continue\n    return 1\n', 3, 'continue'),
    ('def f(x):\n    for a in range(x):\n        pass\n    return a\n', 4, 'may have no value'), ('def f(x):\n    if x:\n        return 1\n', 1, 'None'),
    ('def f(x):\n    while x:\n        x -= 1\n    else:\n        x = 1\n    return x\n', 5, 'else'), ('def f(x):\n    return g(x)\n', 2, 'no function of this file'),
    ('N = 3\n\n\ndef f(x):\n    return x + N\n', 5, 'outside functions'), ('def f(x):\n    return f(x, 1)\n', 2, 'takes 1 input'), ('def f(x):\n    return f\n', 2, 'only be called'),
    ('def f(x):\n    return x > 1\n', 2, '1 if'), ('def f(x):\n    return (x, x, x)\n', 2, 'pairs only'), ('def f(x):\n    return print(x)\n', 2, 'None'),
    ('def f(x):\n    print(f"{x}")\n', 2, 'f-strings'), ('def f(x):\n    break\n', 2, 'outside loop'), ('def f(x)\n    return x\n', 1, 'not Python'), ('import os\n', 1, 'modules'), ('def f(x=1):\n    return x\n', 1, 'inputs'),
    ('def f(x: int):\n    return x\n', 1, 'type hints'), ('def f(x):\n    return 1 < x < 5\n', 2, '1 if'), ('def f(x):\n    if 1 < x < 5:\n        return 1\n    return 0\n', 2, 'one comparison'),
    ('def f(x):\n    return x[2]\n', 2, '[0] and [1]'), ('def f(x):\n    f(x)\n    return x\n', 2, 'does nothing'), ('def f(x):\n    global y\n    return x\n', 2, 'outside functions'),
    ('def f(x):\n    return len(x)\n', 2, 'no function of this file'), ('def f(x):\n    return x ** 2\n', 2, '**'), ('def f(x):\n    return x or 1\n', 2, 'test only'), ('', 1, 'no function'),
]
