"""For test_unify.py: terms between the way they are written on paper, f(X, a), and Chyp's values, and a second algorithm for unification."""
import re


def read(text, names):
    """f(X, a) -> ('f', (-1, ('a', 0))). `names` keeps the number of each variable, from -1 down."""
    tokens = re.findall(r'\w+|[(),]', text)

    def term():
        t = tokens.pop(0)
        if tokens and tokens[0] == '(':
            args = []
            while tokens.pop(0) != ')':
                args.append(term())
            out = 0
            for a in reversed(args):
                out = (a, out)
            return (t, out)
        return names.setdefault(t, -1 - len(names)) if t[0].isupper() else int(t) if t.isdigit() else t
    return term()


def show(v, names={}):
    if type(v) is int and v < 0:
        return {n: k for k, n in names.items()}.get(v, f'V{-v}')
    if type(v) is tuple and type(v[0]) is str:
        args, rest = [], v[1]
        while type(rest) is tuple:
            args.append(show(rest[0], names))
            rest = rest[1]
        if rest == 0:
            return f"{v[0]}({', '.join(args)})"
    if type(v) is tuple:
        return f'<{show(v[0], names)} . {show(v[1], names)}>'
    return str(v)


def items(v):
    while type(v) is tuple:
        yield v[0]
        v = v[1]


# ------------------------------------------------------------ a second implementation: the rules of Martelli and Montanari (1982)
def variable(t):
    return type(t) is int and t < 0


def fill(x, t, u):
    return (fill(x, t, u[0]), fill(x, t, u[1])) if type(u) is tuple else t if u == x and type(u) is type(x) else u


def inside(x, u):
    return inside(x, u[0]) or inside(x, u[1]) if type(u) is tuple else type(u) is type(x) and u == x


def martelli(equations):
    """The substitution as a dict, or None, and the names of the rules that were used"""
    todo, found, steps = list(equations), {}, []
    while todo:
        a, b = todo.pop(0)
        if a == b:
            steps.append('delete')
        elif type(a) is tuple and type(b) is tuple:
            steps.append('decompose')
            todo[:0] = [(a[0], b[0]), (a[1], b[1])]
        elif variable(a):
            if inside(a, b):
                return None, [*steps, 'occurs check']
            steps.append('eliminate')
            todo = [(fill(a, b, l), fill(a, b, r)) for l, r in todo]
            found = {x: fill(a, b, t) for x, t in found.items()} | {a: b}
        elif variable(b):
            steps.append('swap')
            todo.insert(0, (b, a))
        else:
            return None, [*steps, 'clash']
    return found, steps


def filled(s, u):
    """a substitution (dict) on a term, all at once"""
    return (filled(s, u[0]), filled(s, u[1])) if type(u) is tuple else s.get(u, u) if variable(u) else u
