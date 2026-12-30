"""Make a theory out of a file with everything in it: split.py FILE FOLDER THEOREM ..."""
import os, re, sys
src, name, goals = sys.argv[1], sys.argv[2], sys.argv[3:]
def flat(path, seen):
    if path in seen: return []
    seen.add(path); out = []
    text = open(path).read(); comment = []; block = []
    def close():
        nonlocal block
        if block: out.append(block); block = []
    for line in text.split('\n'):
        if re.match(r'(gen|def|let|rule|rewrite|theorem|import)\b', line):
            close()
            if line.startswith('import'):
                p = os.path.join(os.path.dirname(src) or '.', *line.split()[1].split('.')) + '.chyp'
                out.extend(flat(p, seen)); comment = []; continue
            block = comment + [line]; comment = []
        elif line.startswith('#'): close(); comment.append(line)
        elif not line.strip(): close(); comment = []
        else: block.append(line)
    close(); return out
blocks = flat(src, set())
kind = lambda b: next(l for l in b if not l.startswith('#')).split()[0]
title = lambda b: next(l for l in b if not l.startswith('#')).split()[1].rstrip(':')
os.makedirs(name, exist_ok=True)
head = []
for l in open(src):
    if not l.startswith('#'): break
    head.append(l.rstrip())
have = set(); given = []; proof = []; says = []
for b in blocks:
    if kind(b) in ('rewrite', 'theorem'):
        proof.append('\n'.join(b))
        if title(b) in goals:
            body = [re.sub(r'\s+#.*', '', l) for l in b if not l.startswith('#')]
            t = ' '.join(body).split(' : ', 1)[1] if ' : ' in ' '.join(body) else ' '.join(body).split(' :', 1)[1]
            first = t.split(' = ')[0].strip(); last = t.rsplit(' = ', 1)[1].rsplit(' by ', 1)[0].strip()
            says.append('\n'.join([l for l in b if l.startswith('#')] + [f'rule {title(b)} : {first}\n  = {last}']))
    else:
        key = ('gen' if kind(b) == 'gen' else 'x', title(b), re.sub(r'\s+', ' ', re.sub('#.*', '', ' '.join(b))))
        if key not in have: have.add(key); given.append('\n'.join(b))
mod = name.replace('/', '.')
open(f'{name}/given.chyp', 'w').write('\n'.join(head) + '\n\n' + '\n'.join(given) + '\n')
open(f'{name}/says.chyp', 'w').write(f'import {mod}.given\n\n' + '\n\n'.join(says) + '\n')
open(f'{name}/proof.chyp', 'w').write(f'import {mod}.given\n\n' + '\n\n'.join(proof) + '\n')
assert len(says) == len(goals), (len(says), goals)
