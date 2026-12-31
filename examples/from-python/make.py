"""Makes the files of the translator again, after a change in python/:

    python make.py

python/{helpers,run}.py     -> python/sources.py       what a translated program may need, as texts
python/*.py                 -> python/translator.py    all of the translator in one file
python/translator.py        -> {values,to_python,to_chyp}.chyp, by the translator itself, which is in the small Python that it translates"""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
P = os.path.join(here, 'python')
sys.path.insert(0, P)
from letters import letters, text
from byssus.diagram import term
from byssus.export import Module
from byssus.runtime import deeply
from exporter import Exporter


def read(name):
    with open(os.path.join(P, name), encoding='utf-8') as f:
        return f.read()


def sources():
    """python/sources.py and python/translator.py: {file: text}"""
    quote = lambda t: "'" + t.replace('\\', '\\\\').replace("'", "\\'").replace('\n', '\\n') + "'"
    functions = dict((m[1], m[0].strip() + '\n') for m in re.finditer(r'def (\w+).*?(?=\n\n\n|\Z)', read('helpers.py'), re.S))
    run = '\n'.join(l for l in read('run.py').splitlines() if not l.startswith('#')).strip()
    run = [p.strip() + '\n' for p in run.split('\n\n\n')]
    functions['assoc'] = run[0]
    out = '# Made by make.py from helpers.py and run.py: what a translated program may need, as texts\n'
    for n, t in functions.items():
        out += f"def source_{n}():\n    return letters({quote(chr(10) * 2 + t)})\n\n\n"
    out += "def source_run():\n    out = letters(" + quote(chr(10) * 2 + run[-1]) + ")\n"
    for p in reversed(run[:-1]):
        out += "    out = join(letters(" + quote(chr(10) * 2 + p) + "), out)\n"
    out = (out + "    return out\n").rstrip() + '\n'
    whole = read('values.py') + '\n\n' + '\n\n'.join([out, read('to_python.py'), read('to_chyp.py')])
    return {'sources.py': out, 'translator.py': whole}


PRIMS = ('fst', 'snd')


def is_letters(v):
    n = 0
    while type(v) is tuple:
        if type(v[0]) is not int or not 0 < v[0] < 256:
            return False
        v, n = v[1], n + 1
    return v == 0 and n > 0


def spelled(v):
    return int.from_bytes(text(v).encode(), 'little')


def boxes(v):
    """fst and snd are boxes of Chyp already."""
    if type(v) is not tuple:
        return v
    if v[0] == 'call' and type(v[1]) is tuple and is_letters(v[1][0]) and text(v[1][0]) in PRIMS:
        return ('op', (text(v[1][0]), boxes(v[1][1])))
    if v[0] == 'if' and v[1][1][1][1] == 0:
        t, (a, (b, _)) = v[1]
        return ('if', (boxes(t), (boxes(a), (boxes(b), ((('id', 0), ('id', 0)), ('S', 0))))))
    return (boxes(v[0]), boxes(v[1]))


class Writer(Exporter):
    def __init__(self, functions, prefix):
        super().__init__(('rec', (functions, 0)), '')
        self.prefix, self.loops = prefix, {}
        for key in reversed(self.table):          # the first loop that is made is the inner one
            if type(key[0]) is int:
                self.names[key] = prefix + text(key)
            else:
                n = self.loops[key[0]] = self.loops.get(key[0], 0) + 1
                self.names[key] = f'{prefix}{text(key[0])}.loop{n if n > 1 else ""}'

    def shape(self, d, s, env):
        if s[0] == 'S' and is_letters(s[1]) and s[1][1] != 0:
            return d.box('spell', [d.box(f'n.{spelled(s[1])}', [])[0]])[0]
        return super().shape(d, s, env)

    def choice(self, d, arg, env):
        old, self.name = self.name, self.name
        return super().choice(d, arg, env)

    def write(self, key):
        """The function and the sides of its choices, as Chyp definitions."""
        self.module, self.name, self.fresh = Module(''), self.names[key], 0
        self.function(self.name, *self.table[key], None)
        return self.module.functions


def rename(t):
    return re.sub(r'_(then|else)(\d+)\b', r'.\1\2', t)


def translate(source, prefix):
    """[(name in Python, its source, [chyp definitions])]"""
    made = translator().functions_of(translator().read_functions(translator().pieces(letters(source))))
    assert made, 'this is not small Python'
    w = Writer(boxes(made), prefix)
    sources = re.split(r'\n\n\n(?=def |# )', source)
    by_name = {}
    for p in sources:
        for m in re.finditer(r'^def (\w+)', p, re.M):
            by_name[m[1]] = p.strip()
    out = []
    for name, p in by_name.items():
        keys = [k for k in w.table if (text(k) if type(k[0]) is int else text(k[0])) == name]
        if name not in PRIMS:
            out.append((name, p, [f for k in sorted(keys, key=lambda k: type(k[0]) is int) for f in w.write(k)]))
    return out


def chyp(functions, known, imports, head):
    """known: the boxes that need no gen here"""
    lines, gens, body = [], {}, []
    for name, source, defs in functions:
        lines = [f'gen {rename(f.name)} : {f.inputs} -> 1' for f in defs]
        for g in lines:
            gens[g] = 1
        body.append('\n'.join('# ' + l if l else '#' for l in source.splitlines()))
        for f in reversed(defs):
            body.append(f'def {rename(f.name)} = {rename(term(f.body))}')
            for e in f.body.edges():
                l = str(f.body.edge_data(e).value)
                if re.match(r'(n|s|quote)\.', l) and l not in known:
                    gens[f'gen {rename(l)} : 0 -> 1'] = 1
        body.append('')
    known |= {g.split()[1] for g in gens}
    return '\n'.join(['# ' + l for l in head.splitlines()] + imports + [''] + sorted(gens) + [''] + body).rstrip() + '\n'


def translator():
    import translator as T
    return T


HEAD = '''Made by make.py from python/{0}.py, which is small Python: the translator translated itself.
Above each definition is the Python that it comes from. A text such as 'def ' is a number here, its characters
as digits in base 256, and `spell` makes the list of characters. `py.f.then1` and `py.f.else1` are the two sides of a choice in f.'''


def chyp_files():
    """{file: text}"""
    made = {f[0]: f for f in translate(read('translator.py'), 'py.')}
    known, before, out = {'n.0', 'n.1', 'n.2', 'n.256', 'quote.spell.more', 'quote.spell.end'}, 'spell', {}
    for file, parts in (('values', ['values']), ('to_python', ['sources', 'to_python']), ('to_chyp', ['to_chyp'])):
        names = [n for p in parts for n in re.findall(r'^def (\w+)', read(p + '.py'), re.M) if n in made]
        out[file + '.chyp'] = chyp([made[n] for n in names], known, [f'import {before}'], HEAD.format(file))
        before = file
    return out


def write(folder, files):
    for name, t in files.items():
        with open(os.path.join(folder, name), 'w', encoding='utf-8') as f:
            f.write(t)


def main():
    write(P, sources())
    write(here, chyp_files())


if __name__ == '__main__':
    deeply(main)
