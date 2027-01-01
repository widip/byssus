"""Takes out of given.chyp, copies.chyp and granted/ each import that another import already brings in: Chyp reads a file again each time it is imported, 1,396 reads of 25 files for one theory. Run it in theorems/, after joining theories."""
import re,glob,functools
I={}
for p in glob.glob('**/*.chyp',recursive=True): I[p[:-5].replace('/','.')]=re.findall(r'(?m)^import (\S+)',open(p).read())
@functools.cache
def all_(m): return frozenset([m]).union(*(all_(x) for x in I[m] if x in I))
c=0
for m in I:
    if m.endswith(('.proof','.says')) : continue
    L=list(I[m]); i=0
    while i<len(L):
        x=L[i]; rest=L[:i]+L[i+1:]
        if x in I and any(y in I and x in all_(y) for y in rest): L.pop(i)
        else: i+=1
    if L!=I[m]:
        p=m.replace('.','/')+'.chyp'; s=open(p).read(); left=list(L); out=[]
        for l in s.split('\n'):
            k=re.match(r'import (\S+)',l)
            if k:
                if k[1] in left: left.remove(k[1])
                else: c+=1; continue
            out.append(l)
        open(p,'w').write('\n'.join(out))
print('taken out',c)
