"""The theories of this library as equations between terms, read from their files: or(X, Y) for the diagram `or`, and the variables X, Y, Z ... in
the order of the wires. A wire that is copied is a variable that stands twice, and one that is erased does not stand on that side.

CASES['relations/basics'] has the theories below it that it names (`on`), its axioms (with the known theorems of granted/ that it names), its definitions and its theorems (`goals`), one a line. That values can be copied and
erased is left out: the terms have it already. So is what has no terms, such as two outputs."""
import os
import re

import chyp.parser

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VARIABLES = 'XYZWVUTSRQPONMLKJIHGFEDCBA'


STATED = r'(?m)^(rule|def|gen) (\S+)'


def statements(path):
    with open(path) as f:
        return re.findall(STATED, f.read())


def known(text, seen):
    """the statements of the known theorems that this text imports, and the rules of those that they build on"""
    out = []
    for m in re.findall(r'(?m)^import granted\.(\S+)', text):
        if m not in seen:
            seen.add(m)
            with open(os.path.join(ROOT, 'granted', m + '.chyp')) as f:
                inside = f.read()
            out += [x for x in known(inside, seen) if x[0] != 'def'] + re.findall(STATED, inside)
    return out


def below(text, seen):
    """the theories whose given.chyp this text imports, itself or through the known theorems that it imports"""
    out = []
    for m in re.findall(r'(?m)^import (\S+)', text):
        if m.endswith('.given'): out.append(m[:-6].replace('.', '/'))
        elif m.startswith('granted.') and m not in seen:
            seen.add(m)
            with open(os.path.join(ROOT, *m.split('.')) + '.chyp') as f:
                out += below(f.read(), seen)
    return list(dict.fromkeys(out))


class NoTerm(Exception):
    pass


def terms(g):
    """the outputs of a diagram as terms: ('v', 0) for the first input, and (box, *terms)"""
    maker = {v: g.edge_data(e) for e in g.edges() for v in g.edge_data(e).t}
    inputs = {v: i for i, v in enumerate(g.inputs())}

    def term(v):
        if v in inputs:
            return 'v', inputs[v]
        box = maker[v]
        if box.value == 'copy':
            return term(box.s[0])
        if len(box.t) != 1:
            raise NoTerm
        return box.value, *map(term, box.s)
    return [term(v) for v in g.outputs()]


def written(t):
    if t[0] == 'v':
        return VARIABLES[t[1]] if t[1] < len(VARIABLES) else f'X{t[1]}'
    return t[0] + ('(' + ', '.join(map(written, t[1:])) + ')' if len(t) > 1 else '')


def places(*sides):
    """for each variable, by its number, the places where it stands: {0: {('put', 0), ('get', 0)}} if it is always the first thing that goes into put or get"""
    out = {}

    def go(t, box, i):
        if t[0] == 'v':
            out.setdefault(t[1], set()).add((box, i))
        else:
            for k, x in enumerate(t[1:]):
                go(x, t[0], k)
    for t in sides:
        go(t, '', 0)
    return out


class Theory(dict):
    """read when it is asked for; `rules` has Chyp's own rules, by name"""

    def __init__(self, name):
        path = lambda f: os.path.join(ROOT, name, f + '.chyp')
        mine = {}
        for f in 'given', 'says':
            text = ''
            if os.path.exists(path(f)):                                             # a theory of definitions only has no says.chyp
                with open(path(f)) as x:
                    text = x.read()
            mine[f] = known(text, set()) + re.findall(STATED, text)
            if f == 'given':
                on = below(text, set())
                about = re.findall(r'(?m)\A(?:#.*\n)*', text)[0]
        state = chyp.parser.parse(f'import {name.replace("/", ".")}.{"says" if os.path.exists(path("says")) else "given"}\n', os.path.join(ROOT, 'all.chyp'))
        wrong = [e for e in state.errors if 'already defined' not in str(e)]        # two theories may both say what `copy` does
        if wrong:
            raise ValueError(f'{name}: {wrong[0]}')
        self.rules = state.rules
        self.boxes = {n: state.graphs[n] for k, n in mine['given'] if k != 'rule'}
        self.equations = {}
        super().__init__(on=on, about=re.sub(r'(?m)^# ?', '', about), axioms=self.lines(mine['given'], 'rule'), defs=self.lines(mine['given'], 'def'),
                         goals=self.lines(mine['says'], 'rule'))

    def lines(self, statements, kind):
        out = []
        for k, n in statements:
            rule = self.rules[n + '_def' * (kind == 'def')] if k == kind else None
            if rule and not copies(rule.lhs):
                try:
                    a, b = terms(rule.lhs), terms(rule.rhs)
                except NoTerm:
                    continue
                if len(a) == len(b) == 1:
                    self.equations[n] = a[0], b[0]
                    out.append(f'{n} : {written(a[0])} = {written(b[0])}')
        return '\n'.join(out)


def copies(g):
    """a box and then `copy` or `del`, or nothing else than these"""
    value = lambda e: g.edge_data(e).value
    wires = [e for e in g.edges() if value(e) in ('copy', 'del')]
    return len(wires) == len(list(g.edges())) or any(value(e) not in ('copy', 'del') for w in wires for e in g.in_edges(g.edge_data(w).s[0]))


class Theories(dict):
    def __missing__(self, name):
        self[name] = Theory(name)
        return self[name]

    def names(self):
        """all theories, each one after those that it names"""
        found = sorted(os.path.relpath(d, ROOT).replace(os.sep, '/') for d, _, files in os.walk(ROOT) if 'says.chyp' in files)
        out = {}

        def add(name):
            if name in found and name not in out:
                with open(os.path.join(ROOT, name, 'given.chyp')) as f:
                    for m in below(f.read(), set()):
                        add(m)
                out[name] = None
        for name in found:
            add(name)
        return list(out)

    def items(self):
        return [(n, self[n]) for n in self.names()]


CASES = Theories()
