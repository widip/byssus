"""The list of the known theorems in granted/: granted/README.md, written from the lines at the top of the files.

    PYTHONPATH=/tmp/chyp python tools/granted.py            # writes it
"""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from check import Library          # noqa: E402

TOP = """# Known theorems that are used here without a proof

`tools/granted.py` writes this list from the files. Each file says where the theorem is proved, and who read what.
A theorem with no proof of ours is open work. The groups say who has read the original source, a paper or a book. Where nobody has, the statement
comes from a formal proof elsewhere, or from another text: the line `Checked` of the file says which.

"""


GROUPS = [('read', 'The original source was read'), ('through a summary', 'The original source was only read through a summary'),
          ('not read', 'Nobody has read the original source for this'), ('none named', 'No original source is named: it follows from another theorem')]
HEAD = """| File | Theorem | Rules | Kind | Our own proof | Formal proof elsewhere |
|---|---|---|---|---|---|
"""


def listed():
    library, rows, count, ours = Library(HERE), {k: [] for k, _ in GROUPS}, 0, 0
    for path in sorted(glob.glob(os.path.join(HERE, 'granted', '*.chyp'))):
        name = os.path.basename(path).removesuffix('.chyp')
        head = library.granted(f'granted.{name}')
        with open(path) as f:
            n = sum(not r.startswith(('dup.', 'drop.')) for r in re.findall(r'^rule ([\w.]+)', f.read(), re.M))
        count, ours = count + n, ours + ('Proof' in head)
        cell = lambda k: head.get(k, 'none').replace('|', '\\|')
        rows[head.get('Original', 'not read')].append(
            f'| [`{name}`]({name}.chyp) | {cell("Theorem")} | {n} | {cell("Kind")} | {cell("Proof")} | {"yes" if "Formal" in head else "none named"} |\n')
    groups = ''.join(f'## {title} ({len(rows[k])})\n\n{HEAD}{"".join(rows[k])}\n' for k, title in GROUPS if rows[k])
    return f'{TOP}{groups}{sum(map(len, rows.values()))} files with {count} rules. {ours} have a proof of ours, at least in part.\n'


if __name__ == '__main__':
    with open(os.path.join(HERE, 'granted', 'README.md'), 'w') as f:
        f.write(listed())
