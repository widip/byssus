"""Fewer steps. Run in the library: PYTHONPATH=FOLDER_OF_CHYP python knit.py FILE... [--dry]
Steps that follow each other become one simp, which goes from both of its sides to one diagram. If the two sides then differ in the order of the copies of
some wires, one diagram in the middle (two if need be) with marked copies gives both orders: copy.turned is copy ; sw, and it is also copy.
Nothing here is trusted: Chyp judges the result."""
import os
import re
import sys
import time

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import chyp.parser as CP
import lay
import shorten as S
from chyp.graph import Graph
from chyp.matcher import find_iso, match_rule
from chyp.rewrite import rewrite
from chyp.term import graph_to_term
import chyp.graph as CG
def quick(s):
    g=CG.Graph()
    def cp(d):
        n=object.__new__(type(d)); n.__dict__.update(d.__dict__)
        for k,v in n.__dict__.items():
            if type(v) is list: n.__dict__[k]=v[:]
            elif type(v) is set: n.__dict__[k]=set(v)
        return n
    g.vdata={k:cp(d) for k,d in s.vdata.items()}; g.edata={k:cp(d) for k,d in s.edata.items()}
    for k,v in s.__dict__.items():
        if k not in('vdata','edata'): g.__dict__[k]=v[:] if type(v) is list else dict(v) if type(v) is dict else v
    return g
CG.Graph.copy=quick
LIMIT=250; MARK=('copy.turned','copy.crossed')
class No(Exception): pass
class Knit(S.File):
    def __init__(s,path):
        S.File.__init__(s,path); s.rules=dict(s.st.rules); c=s.rules['copy_comm'].lhs; s.memo={}
        for m in MARK:
            r=CP.parse(f'gen copy : 1 -> 2\ngen {m} : 1 -> 2\nrule {m}_def : {m} = copy ; sw\nrule {m}_is : {m} = copy\n','c.chyp').rules; s.rules[m+'_def']=r[m+'_def']; s.rules[m+'_is']=r[m+'_is']
        s.box={}; s.pat={}
    def boxes(s,r):
        if r not in s.box: g=s.rules[r].rhs; s.box[r]={g.edge_data(e).value for e in g.edges()}
        return s.box[r]
    def needs(s,r):
        if r not in s.pat:
            g=s.rules[r].lhs; d={}
            for e in g.edges(): v=g.edge_data(e).value; d[v]=d.get(v,0)+1
            s.pat[r]=d
        return s.pat[r]
    def simp(s,g,names):
        """what Chyp's simp does with the list that is given back"""
        if g is None: raise No
        L=[n for n in names if n.endswith('_def')]+[n for n in('copy_del_l','copy_del_r') if n in s.rules]+[n for n in names if not n.endswith('_def') and n not in('copy_del_l','copy_del_r','copy_assoc')]
        bx={d.value for d in g.edata.values()}; [bx.update(s.boxes(n)) for n in L]
        drop=[n for b,n in sorted(s.drop.items()) if b in bx and n not in L]; dup=[n for b,n in sorted(s.dup.items()) if b in bx and n not in L]
        L+=drop+dup+(['copy_assoc'] if 'copy_assoc' in s.rules else []); g=g.copy(); used=set(); k=0; go=True; cnt={}
        for d in g.edata.values(): cnt[d.value]=cnt.get(d.value,0)+1
        while go:
            go=False
            for j,n in enumerate(L):
                r=s.rules[n]; need=s.needs(n)
                while all(cnt.get(b,0)>=q for b,q in need.items()):
                    m=next(iter(match_rule(r,g)),None)
                    if m is None: break
                    g=rewrite(r,m); k+=1; go=True; used.add(j)
                    for b,q in need.items(): cnt[b]-=q
                    for b,q in s.needs_r(n).items(): cnt[b]=cnt.get(b,0)+q
                    if k>LIMIT or g.num_edges()>1500: raise No
        return g,[L[j] for j in sorted(used)]
    def needs_r(s,r):
        k=('r',r)
        if k not in s.pat:
            g=s.rules[r].rhs; d={}
            for e in g.edges(): v=g.edge_data(e).value; d[v]=d.get(v,0)+1
            s.pat[k]=d
        return s.pat[k]
    def of(s,p):
        """the rules a step uses, without those that only move copies"""
        if p.tactic=='refl': return []
        A=[a.lstrip('-') for a in p.tactic_args if a[0]!='+']; return [a for a in A if a not in s.moves_ and a not in s.natural_]
    def norm(s,g,i,R):
        k=(i,tuple(R))
        if k not in s.memo:
            try: s.memo[k]=s.simp(g,R)
            except (No,KeyError,ValueError,IndexError): s.memo[k]=None
        return s.memo[k]
    def join(s,A,Z,a,z,R):
        """[(graph or None, simp)] from A to Z"""
        x=s.norm(A,a,R) if R is not None else (A,[])
        if x is None: return
        y=s.norm(Z,z,R) if R is not None else (Z,[])
        if y is None: return
        (g,ug),(h,uh)=x,y; U=lambda *u:s.order({n for q in u for n in q})
        if find_iso(g,h): return s.sure(A,Z,[(None,U(ug,uh))])
        m=S.matching(g,h)
        if not m: return
        to,seen=m; Q={}
        for v,w in seen.items():
            ends,_=S.comb(g,v); want,_=S.comb(h,w)
            if len(ends)<2: continue
            if len(ends)!=len(want) or any(x not in to for x in ends): return
            at={x:k for k,x in enumerate(want)}; q=[at[to[x]] for x in ends]
            if q!=list(range(len(q))): Q[v]=q
        if not Q: return
        global SELF; SELF=s
        for room in (None,240//len(Q),120//len(Q)):
            try: T={v:layers(q,room) for v,q in Q.items()}
            except No: continue
            n=max(map(len,T.values())); out=[]; cur=g; before=list(ug)
            for t in range(n):
                mk=MARK[t%2]; M,cur2=cur.copy(),cur.copy()
                for v,l in T.items():
                    if t<len(l): plant(M,v,l[t],mk); reorder(cur2,v,turned_order(l[t]))
                out.append((M,U(before,[mk+'_is','copy_assoc']))); before=[mk+'_def','copy_assoc']; cur=cur2
            out.append((None,U(before,uh)))
            out=s.sure(A,Z,out)
            if out: return out
    def sure(s,A,Z,out):
        """each step once more, as Chyp will do it"""
        seq=[A]+[q for q,_ in out[:-1]]+[Z]
        for (P,Q),(_,w) in zip(zip(seq,seq[1:]),out):
            try: p,_=s.exact(P,w); q,_=s.exact(Q,w)
            except No: return
            if not find_iso(p,q): return
        return out
    def exact(s,g,L):
        g=g.copy(); k=0; go=True
        while go:
            go=False
            for n in L:
                r=s.rules[n]
                while True:
                    m=next(iter(match_rule(r,g)),None)
                    if m is None: break
                    g=rewrite(r,m); k+=1; go=True
                    if k>LIMIT: raise No
        return g,None
    def order(s,u):
        """definitions first, then what the steps say, then erasing, then copying"""
        f=lambda n:(0 if n.endswith('_def') else 1 if n in('copy_del_l','copy_del_r') else 5 if n=='copy_assoc' else 3 if n in s.dropn else 4 if n in s.dupn else 2)
        return sorted(u,key=lambda n:(f(n),s.rank.get(n,0),n))
    def work2(s,say=False):
        s.dropn=set(s.drop.values()); s.dupn=set(s.dup.values()); s.natural_=(s.dropn|s.dupn|{'copy_assoc','copy_comm','copy_del_l','copy_del_r'}); s.moves_=s.laws-s.natural_; new={}; s.rank={}
        J=next((int(a[7:]) for a in sys.argv if a.startswith('--jobs=')),1); global SELF; SELF=s
        if J>1:
            import multiprocessing as mp
            with mp.get_context('fork').Pool(J) as p: R=[]; [(R.append(r),print(len(R),len(s.th),r[0],file=sys.stderr,flush=True)) for r in p.imap_unordered(one_,sorted(s.th,key=lambda n:-len(s.th[n])),chunksize=1)]
        else: R=[s.one(n) for n in s.th]
        for n,seq in R: ps=s.th[n]; new[n]=list(ps) if seq is None else [(x if isinstance(x,tuple) else ps[x]) for x in seq]
        return {n:new[n] for n in s.th}
    def one(s,n):
        ps=s.th[n]
        s.memo={}; G=[ps[0].lhs]+[p.rhs for p in ps]; i=0; seq=[]; N=len(ps); s.rank={}
        for p in ps:
            for r in s.of(p): s.rank.setdefault(r,len(s.rank))
        if n=='copy_swap' or n in s.laws and len(ps)<2: return n,None
        t0=time.time(); wt=[3 if p.tactic=='rule' and re.match(r'-?(order|turn|last|part|copy_swap)',p.tactic_args[0]) else 1 for p in ps]
        while i<N:
            best=None; R=s.of(ps[i])[:]; bad=0; j=i+1 if wt[i]==1 else i
            while '--orders' not in sys.argv and j<N and bad<4 and time.time()-t0<240:
                R=R+[r for r in s.of(ps[j]) if r not in R]; j+=1; r=s.join(G[i],G[j],i,j,R)
                if r and len(r)-sum(wt[i:j])<(len(best[1])-sum(wt[i:best[0]]) if best else 0): best=(j,r); bad=0
                elif not r: bad+=1
            if not best and wt[i]>1:                       # one wire's copies in another order, and nothing else
                r=s.join(G[i],G[i+1],i,i+1,None)
                if r: best=(i+1,r)
            if best: seq.append((best[1],best[0])); i=best[0]
            else:
                seq.append(ps[i]); i+=1
        return n,[(x if isinstance(x,tuple) else ps.index(x)) for x in seq]
    def text2(s,new):
        src=s.text; edits=[]; n0=0; T=(lambda g:lay.write(g)) if re.search(r'^let i9 =',s.text,re.M) else (lambda g:graph_to_term(g) or 'id0'); cut=lambda p:src[p.term_pos[0]:p.term_pos[1]].strip()
        for n,seq in new.items():
            ps=s.th[n]; n0+=len(ps); lines=[]
            for x in seq:
                if isinstance(x,tuple):
                    r,j=x
                    for g,u in r: lines.append(f"  = {cut(ps[j-1]) if g is None else T(g)} by simp({', '.join(['+nodefs','+nobound',*u])})")
                elif x.tactic!='refl': lines.append(f'  = {cut(x)} by {s.why(x)}')
            if not lines: lines=[f'  = {cut(ps[-1])}']
            a=ps[0].start; first=src[a:ps[0].term_pos[0]]; first=first[:first.rindex('=')].rstrip(); edits.append((a,ps[-1].end,first+'\n'+'\n'.join(lines),n,len(lines)))
        body={e[3]:e[2] for e in edits}; steps={e[3]:e[4] for e in edits}; says=s.wanted(); need,todo=set(),[n for n in body if n in says or not says]
        while todo:
            n=todo.pop()
            if n in need: continue
            need.add(n); todo+=[x for x in re.findall(r'(?<![\w.])-?([A-Za-z_][\w.]*)','\n'.join(re.findall(r'\bby (.*)',body[n]))) if x in body]
        out,at=[],len(s.pre)
        for a,b,t,n,_ in edits:
            out.append(src[at:a]); at=b
            if n in need: out.append(t)
            else: out[-1]=re.sub(r'(\n#(?!mport )[^\n]*)*\n?$','\n',out[-1])
        out.append(src[at:]); text=re.sub(r'^#mport','import',''.join(out),flags=re.M); marks=[m for m in MARK if m+'_is' in text and f'def {m} ' not in text]
        if marks:
            f=re.search(r'^(#[^\n]*\n)*(rewrite|theorem)\b',text,re.M); p=f.start()
            text=text[:p]+'# A marked copy: it is copy, and it is copy with its ends swapped. One step to marked copies and one from them put the copies of all wires in another order.\n'+''.join(f'def {m} = copy ; sw\nrewrite {m}_is : {m}\n  = copy ; sw by {m}_def\n  = copy by copy_comm\n' for m in marks)+'\n'+text[p:]
        return re.sub(r'\n{3,}','\n\n',text),n0
# ---- orders of copies as trees whose copies may be turned
def blocks(q):
    """a tree for the order q (q[i]: where leaf i goes) if turning copies is enough: ('+'/'-', a, b) or a place"""
    st=[]
    for i,x in enumerate(q):
        st.append((x,x,i))
        while len(st)>1:
            (a,b,s_),(c,d,t)=st[-2],st[-1]
            if b+1==c: st[-2:]=[(a,d,('+',s_,t))]
            elif d+1==a: st[-2:]=[(c,b,('-',s_,t))]
            else: break
    return st[0][2] if len(st)==1 else None
def turned_order(t):
    if isinstance(t,int): return [t]
    a,b=turned_order(t[1]),turned_order(t[2]); return a+b if t[0]=='+' else b+a
leaves_turned=turned_order
def best_tree(q,beam=10):
    """the tree that brings most neighbours together (x beside x + 1 or x - 1)"""
    n=len(q); D={}
    # runs that are together already stay so
    cut=[0]+[k for k in range(1,n) if abs(q[k]-q[k-1])!=1]+[n]; B=[]
    for a,b in zip(cut,cut[1:]):
        if b-a>2 and any(q[k+1]-q[k]!=q[a+1]-q[a] for k in range(a,b-1)): B+=[(k,k+1) for k in range(a,b)]
        else: B.append((a,b))
    def run(a,b):
        t=a
        for k in range(a+1,b): t=('+',t,k)
        return t
    def rev(t): return t if isinstance(t,int) else ('-' if t[0]=='+' else '+',rev(t[1]),rev(t[2]))
    m=len(B)
    for i,(a,b) in enumerate(B): D[i,i]={(q[a],q[b-1]):(0,run(a,b)),(q[b-1],q[a]):(0,rev(run(a,b)))}
    for w in range(1,m):
        for i in range(m-w):
            j=i+w; H={}
            for k in range(i,j):
                X,Y=D[i,k],D[k+1,j]
                for (f1,l1),(s1,t1) in X.items():
                    for (f2,l2),(s2,t2) in Y.items():
                        v=s1+s2+(abs(l1-f2)==1)
                        if (f1,l2) not in H or H[f1,l2][0]<v: H[f1,l2]=(v,('+',t1,t2))
                        v=s1+s2+(abs(l2-f1)==1)
                        if (f2,l1) not in H or H[f2,l1][0]<v: H[f2,l1]=(v,('-',t1,t2))
            D[i,j]=dict(sorted(H.items(),key=lambda x:-x[1][0])[:beam])
    return max(D[0,m-1].values(),key=lambda x:x[0])[1]
def lean(t,back):
    """the same order and the same turned copies, with rows of them hanging to the right (turned ones to the left if back is set): fewer moves for Chyp's simp"""
    if isinstance(t,int): return t
    k=t[0]; row=[]
    def go(x):
        if not isinstance(x,int) and x[0]==k: go(x[1]); go(x[2])
        else: row.append(lean(x,back))
    go(t)
    if k=='-' and back:
        r=row[0]
        for x in row[1:]: r=(k,r,x)
        return r
    r=row[-1]
    for x in row[-2::-1]: r=(k,x,r)
    return r
COST={}
def cost(t):
    """how many rewrites Chyp's simp needs to put this tree of copies in line, as marked copies and as turned ones: the larger number"""
    if t in COST: return COST[t]
    n=len(turned_order(t)); out=[]
    for turn in (False,True):
        g=Graph(); v=[g.add_vertex() for _ in range(n)]; top=g.add_vertex(); g.set_inputs([top]); g.set_outputs(v)
        def go(x,w):
            a=[]
            for y in x[1:]: a.append(v[y] if isinstance(y,int) else g.add_vertex())
            g.add_edge([w],a[::-1] if turn and x[0]=='-' else a,'copy')
            for y,b in zip(x[1:],a):
                if not isinstance(y,int): go(y,b)
        go(t,top); r=SELF.rules['copy_assoc']; k=0
        while k<=LIMIT:
            m=next(iter(match_rule(r,g)),None)
            if m is None: break
            g=rewrite(r,m); k+=1
        out.append(k+str(t).count("'-'"))
    COST[t]=max(out); return COST[t]
def fewer(t,d):
    """only the turned copies down to depth d stay turned"""
    if isinstance(t,int): return t
    return (t[0] if d>0 else '+',fewer(t[1],d-1),fewer(t[2],d-1))
def depth(t): return 0 if isinstance(t,int) else 1+max(depth(t[1]),depth(t[2]))
def layers(q,room=None):
    out=[]; cur=list(q)
    while cur!=list(range(len(cur))):
        t=blocks(cur)
        if t is None: t=best_tree(cur)
        if room:
            best=None
            for d in range(depth(t),0,-1):
                for back in (False,True):
                    x=lean(fewer(t,d),back)
                    if '-' in str(x) and cost(x)<=room: best=x; break
                if best: break
            if not best: raise No
            t=best
        o=turned_order(t); out.append(t); cur=[cur[k] for k in o]
        if len(out)>60: raise No
    return out
def reorder(g,v,order):
    """the ends of the row of copies at v in another order"""
    ends,_=S.comb(g,v); mp={}
    want=[ends[k] for k in order]
    n=len(ends); row=[e for e in rowedges(g,v)]
    for e in row: g.remove_edge(e)
    mid=[x for x in range(0)]
    cur=v
    for w in want[:-2]: r=g.add_vertex(); g.add_edge([cur],[w,r],'copy'); cur=r
    g.add_edge([cur],want[-2:],'copy'); clean(g)
def rowedges(g,v):
    out=[]
    while True:
        o=[e for e in g.out_edges(v) if g.edge_data(e).value=='copy']
        if not o: return out
        out.append(o[0]); v=g.edge_data(o[0]).t[1]
def clean(g):
    io=set(g.inputs())|set(g.outputs())
    for v in list(g.vertices()):
        if v not in io and not list(g.in_edges(v)) and not list(g.out_edges(v)): g.remove_vertex(v)
def plant(g,v,t,mark):
    """the row of copies at v becomes this tree; '-' is a marked copy"""
    ends,_=S.comb(g,v)
    for e in rowedges(g,v): g.remove_edge(e)
    def go(t,x):
        ends_=[]
        for y in t[1:]:
            if isinstance(y,int): ends_.append(ends[y])
            else: w=g.add_vertex(); ends_.append(w)
        g.add_edge([x],ends_,'copy' if t[0]=='+' else mark)
        for y,w in zip(t[1:],ends_):
            if not isinstance(y,int): go(y,w)
    go(t,v); clean(g)
def one_(n): return SELF.one(n)
if __name__=='__main__':
    dry='--dry' in sys.argv
    for p in [a for a in sys.argv[1:] if a[0]!='-']:
        t0=time.time(); f=Knit(p); b0=len(open(p).read()); new=f.work2(); text,n0=f.text2(new); n1=len(re.findall(r'^  = .* by ',text,re.M))
        better=n1<n0 or len(re.findall(r'by -?(?:order|turn|last|part)\.',text))<len(re.findall(r'by -?(?:order|turn|last|part)\.',open(p).read()))
        if not dry and better: open(p,'w').write(text)
        print(p,n0,'->',n1,'steps',b0,'->',len(text),'bytes',round(time.time()-t0),'s',flush=True)
