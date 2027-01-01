"""Build the site and the pictures of the README with byssus itself.

    pip install -e '.[laws]' && python docs/build.py

Nothing on the page is typed in by hand that a command can say: this runs the commands that the page
shows, on a copy of examples/, and puts in what they print. The diagrams are those of `byssus draw`.
If a command fails, or an answer is not what the text around it says, the build stops.
"""
from __future__ import annotations

import glob
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from byssus.draw import STYLE, diagram, frames, load_closed, svg
from byssus.loader import check_proofs, load

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SITE = os.path.join(ROOT, 'site')
IMAGES = os.path.join(HERE, 'images')
PAPER = ('<style>:root{color:#ffee05;--box:#000;--const:#2b2806;background:#000}</style><path')      # the pictures of the README, on any background
LINE = re.compile(r'^\t[a-z]', re.M)          # an instruction in an assembly file


def run(command: str, folder: str, status: int = 0) -> str:
    """What a command prints. HOME is elsewhere, so that nothing is remembered from an earlier build."""
    here = dict(os.environ, HOME=tempfile.gettempdir() + '/byssus-docs-home', PATH=os.path.dirname(sys.executable) + os.pathsep + os.environ['PATH'])
    done = subprocess.run(command, shell=True, cwd=folder, env=here, capture_output=True, text=True)
    if done.returncode != status:
        raise SystemExit(f'$ {command}\n{done.stdout}{done.stderr}')
    return done.stdout.strip()


def session(folder: str, *commands: str, status: int = 0) -> str:
    """Commands with what they print, as in a terminal. Of a long list, the last two lines."""
    out = []
    for c in commands:
        lines = run(c, folder, status).replace(os.path.realpath(folder) + os.sep, '').splitlines()
        if len(lines) > 12:
            lines = ['...', *lines[-2:]]
        out.append(f'<b>$ {html.escape(c)}</b>\n' + html.escape(''.join(line + '\n' for line in lines)))
    return '\n'.join(out).replace('</b>\n\n<b>', '</b>\n<b>').rstrip()


def source(path: str, *names: str) -> str:
    """The lines of a chyp file that define these names, with the comments right above them."""
    lines, out = open(path).read().splitlines(), []
    for name in names:
        at = next(i for i, l in enumerate(lines) if re.match(rf'(def|let|rule) {re.escape(name)}\s*[=:]', l))
        first = at
        while first and lines[first - 1].startswith('#'):
            first -= 1
        out += lines[first:at + 1]
    return html.escape('\n'.join(out))


def piece(path: str, name: str) -> str:
    """The instructions of one definition, in the assembly of a whole program."""
    after = open(path).read().split(f'\n.L{name}:\n')[1]
    return html.escape(re.split(r'\n(?=#|\S+:)', after)[0].rstrip())


def draw(path: str, name: str) -> str:
    graph = diagram(load_closed(path, name), name)
    assert graph is not None, (path, name)
    return svg(graph, title=f'{name}, as a string diagram', style=False)


def walk(path: str, name: str) -> tuple[str, int]:
    """A proof as hidden sections, one for each step, for the player on the page."""
    prog = load(path)
    assert all(p.ok for p in check_proofs(prog.state))
    steps = frames(prog.state, name)
    out = [f'<section data-rule="{html.escape(f.rule)}" hidden>{svg(f.graph, f.new, style=False)}</section>' for f in steps]
    return ''.join(out), len(steps) - 1


Z3 = '''
import re, sys
sys.path.insert(0, 'tests')
from z3_laws import PRELUDE, File, Unsup, prove
f = File(path := f'{PRELUDE}/{sys.argv[1]}.chyp')
for name in f.rules.keys() & re.findall(r'(?m)^rule (\\S+)', open(path).read()):
    try:
        if prove(f, name, 100, timeout=1000)[0] == 'proved':
            print(name)
    except Unsup:
        pass
'''

INDUCTION = 'pure.only_',                 # the page says that these are what `check` can't run


def facts() -> dict[str, str]:
    """Counts for the list of what is proved, tested and assumed."""
    prelude = os.path.join(ROOT, 'byssus', 'prelude')
    sys.path.insert(0, os.path.join(ROOT, 'tests'))
    from test_z3_laws import FILES
    about = [f'x86/{f}' for f in FILES]        # and the laws about numbers and words that those of x86 are proved from
    about += [os.path.relpath(f, prelude).removesuffix('.chyp') for part in ('machine', 'category/numbers') for f in glob.glob(f'{prelude}/{part}/**/*.chyp', recursive=True)
              if re.search('(?m)^rule ', open(f).read())]
    found = sorted(glob.glob(f'{prelude}/**/*.chyp', recursive=True), key=os.path.getsize, reverse=True)       # the long proofs first
    with ThreadPoolExecutor(os.cpu_count()) as pool:                                      # a file at a time: one process for all took more than half an hour
        checked = pool.map(lambda f: json.loads(run(f'byssus check --json {f}', ROOT)), found)
        proofs = pool.map(z3, about)
        report, proved = [r for rs in checked for r in rs], sum(proofs)
    assert len(report) == len(found)
    assert all(r['ok'] for r in report)
    assumed = {rule for r in report for rule in r['rules_assumed']}
    assumed -= {'must_turn', 'pick_same'}               # about `must.equal`, which may stop the program, so `check` can't tell that both sides end alike; the page says so
    assumed -= {'other_is_right', 'pure.del_where'}     # what the theorem of double_compiling.chyp supposes, and what test_trust.py looks at, as the page says
    assert all(rule.startswith(INDUCTION) for rule in assumed), assumed
    files = [os.path.join(d, f) for d, _, names in os.walk(prelude) for f in names]
    kernel = [os.path.join(d, f) for d, _, names in os.walk(os.path.join(ROOT, 'byssus', 'kernel')) for f in names if f.endswith('.py')]
    code = {f: len(open(f).readlines()) for d, _, names in os.walk(os.path.join(ROOT, 'byssus')) for n in names if (f := os.path.join(d, n)).endswith('.py')}
    rules = {f: len(re.findall(r'^rule ', open(f).read(), re.M)) for f in files if f.endswith('.chyp')}

    def x86(sizes: dict[str, int]) -> str:
        return str(round(100 * sum(n for f, n in sizes.items() if f'{os.sep}x86{os.sep}' in f) / sum(sizes.values())))
    return {'X86CODE': x86(code), 'X86RULES': x86(rules),
            'ASSUMED': str(len(assumed)),
            'THEOREMS': str(sum(len(r['proofs']) for r in report)),
            'RULES': str(sum(rules.values())),
            'Z3': str(proved // 10 * 10),           # z3 has a second for each rule, so the last digit can change
            'KERNEL': f'{sum(len(open(f).readlines()) for f in kernel) // 100 * 100:,}'}


def z3(name: str) -> int:
    """How many `rule`s of a file, which chyp takes as given, z3 proves for all numbers of up to 100 bits."""
    done = subprocess.run([sys.executable, '-c', Z3, name], cwd=ROOT, capture_output=True, text=True, check=True)
    return len(set(done.stdout.split()))


def hashes() -> str:
    """The files of the last release. docs/SHA256SUMS comes in a commit after the release, because the source archive can't hold its own hash."""
    path = os.path.join(HERE, 'SHA256SUMS')
    if not os.path.exists(path):
        return ''
    shutil.copy(path, SITE)
    rows = ''.join(f'<tr><td data-l="File">{html.escape(name)}</td><td data-l="SHA-256"><code style="overflow-wrap:anywhere">{digest}</code></td></tr>'
                   for digest, name in (line.split() for line in open(path)))
    return ('<section id="hashes"><div class="in"><h2>Download, and compare</h2><p>Files of the <a href="https://github.com/widip/byssus/releases/latest">release</a>, '
            'and their SHA-256, also <a href="SHA256SUMS">as a file</a>. In a clone of its tag, <code>python tools/release.py --check SHA256SUMS</code> makes the source, the package and the searcher again and compares.</p>'
            f'<table class="stack"><thead><tr><th>File</th><th>SHA-256</th></tr></thead><tbody>{rows}</tbody></table></div></section>\n')


def main() -> None:
    shutil.rmtree(tempfile.gettempdir() + '/byssus-docs-home', ignore_errors=True)
    os.makedirs(SITE, exist_ok=True)
    os.makedirs(IMAGES, exist_ok=True)
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(1) as aside:
        counts = aside.submit(facts)
        ex = shutil.copytree(os.path.join(ROOT, 'examples'), os.path.join(work, 'examples'))
        basics, asm, native, unsound = (os.path.join(ex, d) for d in ('basics', 'assembly', 'native', 'unsound'))
        steps, count = walk(f'{basics}/power5_proof.chyp', 'power5_def')
        text = {
            'STYLE': STYLE,
            'STEPS': steps, 'COUNT': str(count),
            'START': session(work, 'byssus new hello', 'byssus run hello/hello.chyp scale n.3 n.4'),
            'SPECIALIZE': session(basics, 'byssus specialize power.chyp power n.5 --as power5', 'byssus run power5.chyp power5 n.3'),
            'NATIVE': session(native, 'byssus compile power.chyp', 'build/power 5 3'),
            'TODO': session(native, 'byssus compile todo.chyp', 'build/todo buy some bread', 'build/todo'),
            'SEARCH_LINES': f'{sum(len(open(f).readlines()) for f in glob.glob(f"{ex}/search/*.chyp")) // 100 * 100:,}',
            'RUN_SEARCH': session(ex, "byssus run search -n '^def main' native"),
            'ECHO': session(native, 'byssus compile echo.chyp', r"printf 'one\ntwo\n' | build/echo"),
            'ECHO_SOURCE': source(f'{native}/echo.chyp', 'echo', 'echo.line', 'echo.newline', 'echo.end', 'main'),
            'ECHO_DIAGRAM': draw(f'{native}/echo.chyp', 'echo.line'),
            'ECHO_ASM': piece(f'{native}/build/echo.s', 'echo.line'),
            'ECHO_COUNT': str(len(LINE.findall(open(f'{native}/build/echo.s').read()))),
            'ECHO_SIZE': str(round(os.path.getsize(f'{native}/build/echo') / 1000)),
            'OPTIMIZE': session(asm, 'byssus optimize power.s power 5 --as power5'),
            'ZERO': session(unsound, 'byssus check zero_is_one.chyp', status=1),
            'POWER': source(f'{basics}/power.chyp', 'power.step', 'power.even', 'power.odd'),
            'POWER_STEP': draw(f'{basics}/power.chyp', 'power.step'),
            'POWER_ODD': draw(f'{basics}/power.chyp', 'power.odd'),
            'GCC': html.escape(open(f'{asm}/power.s').read().split('power:\n')[1].split('\t.size')[0].rstrip()),
            'GCC_COUNT': str(len(LINE.findall(open(f'{asm}/power.s').read()))),
            'FAST': html.escape(open(f'{asm}/power5.s').read().split('power5:\n')[1].split('\t.size')[0].rstrip()),
            'FAST_COUNT': str(len(LINE.findall(open(f'{asm}/power5.s').read()))),
            'FAST_DIAGRAM': draw(f'{asm}/power5.chyp', 'power5'),
            'FAST_SOURCE': source(f'{asm}/power5.chyp', 'power5'),
            'LINE_SOURCE': source(f'{asm}/power.chyp', 'power_line17'),
            'LINE_DIAGRAM': draw(f'{asm}/power.chyp', 'power_line17'),
            **counts.result(),
        }
        there = ''.join(open(f).read() for f in glob.glob(os.path.join(ROOT, 'examples', '*', '*.chyp')))
        for line in re.findall(r'^    (def .*)', open(os.path.join(ROOT, 'README.md')).read(), re.M):
            assert line + '\n' in there, f'the README shows a definition that the examples do not have: {line}'
        assert text['FAST_COUNT'] == '5' and text['GCC_COUNT'] == '27', 'the page says how many instructions there are'
        assert 'which is not known to end' in text['ZERO']
        assert f"in {text['ECHO_COUNT']} instructions" in open(os.path.join(ROOT, 'README.md')).read(), f"the README says how many instructions there are: {text['ECHO_COUNT']}"
        for name, path, what in ('power-step', f'{basics}/power.chyp', 'power.step'), ('power5', f'{asm}/power5.chyp', 'power5'), \
                ('echo-line', f'{native}/echo.chyp', 'echo.line'):
            graph = diagram(load_closed(path, what), what)
            assert graph is not None
            with open(os.path.join(IMAGES, f'{name}.svg'), 'w') as f:
                f.write(svg(graph, title=what).replace('<path', PAPER, 1))
    with open(os.path.join(HERE, 'page.html')) as f:
        page = f.read()
    text['HASHES'] = hashes()
    shutil.copy(os.path.join(HERE, 'card.png'), SITE)
    page = re.sub(r'\{\{(\w+)\}\}', lambda m: text[m[1]], page)
    if not text['HASHES']:       # no release yet, so nothing to link to
        page = re.sub(r'<a href="https://github\.com/widip/byssus/releases[^"]*">(.*?)</a>', r'\1 (coming with the release)', page)
    with open(os.path.join(SITE, 'index.html'), 'w') as f:
        f.write(page)
    print(f'wrote site/index.html ({len(page) // 1024} KB) and docs/images/', {k: text[k] for k in ('THEOREMS', 'RULES', 'Z3', 'KERNEL', 'COUNT')})


if __name__ == '__main__':
    main()
