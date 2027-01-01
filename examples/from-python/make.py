"""Makes the files of the translator again, after a change in python/:

    python make.py

python/{helpers,run}.py          -> python/sources.py       what a translated program may need, as texts
python/*.py                      -> byssus/python/translator.py    all of the translator in one file, for the command
all of the translator            -> {values,to_python,to_chyp}.chyp, by the translator itself, which is in the small Python that it translates"""
import os, re
here = os.path.dirname(os.path.abspath(__file__))
P = os.path.join(here, 'python')
import byssus.python
from byssus.diagram import term
from byssus.python import translator as T
from byssus.python.exporter import PRIMS, Writer, boxes, rename
from byssus.python.letters import letters, text
from byssus.runtime import deeply
PACKAGE = os.path.dirname(byssus.python.__file__)


def read(name):
    with open(os.path.join(P, name), encoding='utf-8') as f:
        return f.read()


def sources():
    """python/sources.py and all of the translator: {file: text}"""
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


def packaged(translator):
    """as a module of byssus"""
    return translator.replace('from letters import letters\n', 'from .letters import letters\n', 1)


def translate(source, prefix):
    """[(name in Python, its source, [chyp definitions])]"""
    made = T.functions_of(T.read_functions(T.pieces(letters(source))))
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


HEAD = '''Made by make.py from python/{0}.py, which is small Python: the translator translated itself.
Above each definition is the Python that it comes from. A text such as 'def ' is a number here, its characters
as digits in base 256, and `spell` makes the list of characters. `py.f.then1` and `py.f.else1` are the two sides of a choice in f.'''


def chyp_files():
    """{file: text}"""
    made = {f[0]: f for f in translate(sources()['translator.py'], 'py.')}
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
    made = sources()
    write(P, {'sources.py': made['sources.py']})
    write(PACKAGE, {'translator.py': packaged(made['translator.py'])})
    write(here, chyp_files())


if __name__ == '__main__':
    deeply(main)
