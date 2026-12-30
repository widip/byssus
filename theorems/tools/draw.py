"""Draws terms as diagrams of Chyp, and finds the steps that move copies and erased wires.

A variable that is used twice is a wire that is copied, and one that is not used is erased. Chyp's own tactic `simp` moves the copies."""
import re
import sys

import chyp.parser as CP
from chyp.graph import Graph
from chyp.matcher import find_iso, match_rule
from chyp.rewrite import rewrite
from chyp.rule import Rule
from chyp.term import graph_to_term

sys.setrecursionlimit(5000)
AR={}
class Fail(Exception): pass
def boxes(text): return set(re.findall(r'[A-Za-z_][\w.]*',text))-{'id','sw','id0'}
class Ctx:
    def __init__(s): s.b={}; s.defs=[]; s.lines=[]; s.known={}; s.rules={}; s.sources=[]; s.nat={}
    def arity(s,b): return AR[b]
    def need(s,text):
        for b in sorted(boxes(text)): s.b.setdefault(b,None)
    def graph(s,text):
        key=text
        if key not in s.known:
            bs=boxes(text); code='\n'.join('gen %s : %d -> %d'%(b,*AR[b]) for b in sorted(bs))+'\nlet the.graph = '+text
            st=CP.parse(code); 
            if st.errors: raise Fail('parse '+str(st.errors[0]))
            s.known[key]=st.graphs['the.graph']
        s.need(text); return s.known[key].copy()
    def rule(s,name,l,r,kind,src=''):
        if name in s.rules: return name
        s.rules[name]=Rule(s.graph(l),s.graph(r),name); s.lines.append((kind,name,l,r,src)); return name
    def natural(s,b,which):
        key=(b,which)
        if key in s.nat: return s.nat[key]
        n,m=AR[b]
        if m!=1: raise Fail('several outputs '+b)
        name=('dup.' if which=='copy' else 'drop.')+b
        s.nat[key]=name
        if which=='del': l,r=b+' ; del',' * '.join(['del']*n) or 'id0'
        else:
            l=b+' ; copy'
            r=b+' * '+b if n==0 else ' ; '.join([' * '.join(['copy']*n)]+(['sw[%s]'%', '.join(map(str,[2*i for i in range(n)]+[2*i+1 for i in range(n)]))] if n>1 else [])+[b+' * '+b])
        s.rule(name,l,r,'rule','structure')
        return name
    def comon(s):
        for n,l,r in (('copy_assoc','copy ; copy * id','copy ; id * copy'),('copy_comm','copy ; sw','copy'),('copy_del_l','copy ; del * id','id'),('copy_del_r','copy ; id * del','id')): s.rule(n,l,r,'rule','structure')
        s.rule('copy_swap','copy ; id * copy ; sw * id','copy ; id * copy','copy_swap')
        return ['copy_assoc','copy_del_l','copy_del_r']
    def simp(s,g,extra):
        """what Chyp's `simp` does, noting which rules it used"""
        base=s.comon(); used=[]; g=g.copy()
        for _ in range(400):
            done=True
            for e in extra:
                m=next(iter(match_rule(s.rules[e],g)),None)
                if m: g=rewrite(s.rules[e],m); used.append(e) if e not in used else 0; done=False; break
            if not done: continue
            # copy or del right after a box
            for e in list(g.edges()):
                d=g.edge_data(e)
                if d.value in('copy','del'):
                    ie=list(g.in_edges(d.s[0]))
                    if ie and g.edge_data(ie[0]).value!='copy':
                        b=g.edge_data(ie[0]).value; r=s.natural(b,d.value)
                        m=next(iter(match_rule(s.rules[r],g)),None)
                        if not m: raise Fail('no match '+r)
                        g=rewrite(s.rules[r],m); used.append(r) if r not in used else 0; done=False; break
            if not done: continue
            for e in base:
                m=next(iter(match_rule(s.rules[e],g)),None)
                if m: g=rewrite(s.rules[e],m); used.append(e) if e not in used else 0; done=False; break
            if done: return g,used
        raise Fail('simp does not end')
    def tree(s,g):
        """normal graph -> (term for each output, for each input its leaf wires in order)"""
        path={}
        def walk(v,p):
            path[v]=p; ie=list(g.in_edges(v))
            if ie:
                d=g.edge_data(ie[0])
                if d.value=='copy': return
                for i,x in enumerate(d.s): walk(x,p+(i,))
        for i,v in enumerate(g.outputs()): walk(v,(i,))
        order=[]
        for v in g.inputs():
            l=[]
            while True:
                o=list(g.out_edges(v))
                if o and g.edge_data(o[0]).value=='copy': a,b=g.edge_data(o[0]).t; l.append(path[a]); v=b
                elif o and g.edge_data(o[0]).value=='del': break
                else: l.append(path[v]); break
            order.append(l)
        return order
    def sort(s,g):
        """swap neighbours until every input's copies come in the order of the drawing"""
        out=[]
        while True:
            for k,l in enumerate(s.tree(g)):
                i=next((i for i in range(len(l)-1) if l[i]>l[i+1]),None)
                if i is not None: break
            else: return g,out
            g=g.copy(); v=g.inputs()[k]
            for _ in range(i): v=g.edge_data(list(g.out_edges(v))[0]).t[1]
            e=list(g.out_edges(v))[0]; a,b=g.edge_data(e).t
            o=[x for x in g.out_edges(b) if g.edge_data(x).value=='copy']
            src=v
            if o:
                c,d=g.edge_data(o[0]).t; g.remove_edge(e); g.remove_edge(o[0]); g.add_edge([src],[c,b],'copy'); g.add_edge([b],[a,d],'copy'); out.append((g,'copy_swap'))
            else: g.remove_edge(e); g.add_edge([src],[b,a],'copy'); out.append((g,'copy_comm'))
    def normal(s,g,extra):
        """[(graph, reason why it equals the one before)]"""
        n,u=s.simp(g,extra); st=[(n,'simp(%s)'%', '.join(['+nodefs']+u))] if u else []
        g,sw=s.sort(n); return g,st+sw
    def join(s,a,b,sa,sb,ga,gb):
        if not find_iso(ga,gb): raise Fail('sides differ')
        rev=[]; seq=[b]+[g for g,_ in sb]
        for i in range(len(sb)-1,-1,-1): rev.append((seq[i],sb[i][1]))
        return sa+rev
    def connect(s,a,b,extra):
        ga,sa=s.normal(a,extra); gb,sb=s.normal(b,extra); return s.join(a,b,sa,sb,ga,gb) or [(b,'refl')]
def build(n,outs,c,piece=None):
    """outs: terms; a node ('piece',i,args) is output i of the graph `piece`"""
    g=Graph(); ins=[g.add_vertex() for _ in range(n)]; uses=[[] for _ in range(n)]
    def go(t):
        if t[0]=='v': v=g.add_vertex(); uses[t[1]].append(v); return v
        if t[0]=='piece':
            a=[go(x) for x in t[2]]; mp=dict(zip(piece.inputs(),a)); po=piece.outputs()
            for v in piece.vertices():
                if v not in mp: mp[v]=g.add_vertex()
            for e in piece.edges():
                d=piece.edge_data(e); g.add_edge([mp[x] for x in d.s],[mp[x] for x in d.t],d.value)
            for i,o in enumerate(po):
                if i!=t[1]: g.add_edge([mp[o]],[],'del')
            return mp[po[t[1]]]
        a=[go(x) for x in t[1:]]; v=g.add_vertex(); g.add_edge(a,[v],t[0]); return v
    os_=[go(t) for t in outs]; sub={}
    for i,u in enumerate(uses):
        if not u: g.add_edge([ins[i]],[],'del'); continue
        v=ins[i]
        for w in u[:-1]: r=g.add_vertex(); g.add_edge([v],[w,r],'copy'); v=r
        sub[u[-1]]=v
    # the last copy is the wire itself
    h=Graph(); m={v:h.add_vertex() for v in g.vertices() if v not in sub}
    f=lambda v:m[sub.get(v,v)]
    for e in g.edges(): d=g.edge_data(e); h.add_edge([f(x) for x in d.s],[f(x) for x in d.t],d.value)
    h.set_inputs([f(v) for v in ins]); h.set_outputs([f(v) for v in os_]); return h
def match(p,t,s):
    if p[0]=='v':
        if p[1] in s: return s[p[1]]==t
        s[p[1]]=t; return True
    return p[0]==t[0] and len(p)==len(t) and all(match(a,b,s) for a,b in zip(p[1:],t[1:]))
def inst(t,s): return s.get(t[1],('v',0)) if t[0]=='v' else (t[0],)+tuple(inst(a,s) for a in t[1:])
def ground(t,n): return t if t[0]=='v' else (('v',0) if n else ('n.0',)) if t[0]=='free' else (t[0],)+tuple(ground(a,n) for a in t[1:])
def find(t1,t2,l,r):
    """where l -> r turns t1 into t2: context with a hole, and what the variables stand for"""
    out=[]
    def go(a,b,wrapf):
        s={}
        if match(l,a,s):
            s2=dict(s)
            if match(r,b,s2): out.append((wrapf,s2)); return True
        if a[0]==b[0] and a[0] not in('v',) and len(a)==len(b):
            df=[i for i in range(1,len(a)) if a[i]!=b[i]]
            if len(df)==1: i=df[0]; return go(a[i],b[i],lambda x,a=a,i=i,w=wrapf:w(a[:i]+(x,)+a[i+1:]))
        return False
    return out[0] if go(t1,t2,lambda x:x) else None

# ------------------------------------------------------------ from find.py
def signature(t):
    if t[0]!='v':
        AR.setdefault(t[0],(len(t)-1,1))
        for a in t[1:]: signature(a)
def size(t): return t[1]+1 if t[0]=='v' else max(map(size,t[1:]),default=0)
def paper(t):
    if t[0]=='v': return 'xyzwvabcdefgh'[t[1]]
    return t[0] if len(t)==1 else f"{t[0]}({', '.join(map(paper,t[1:]))})"
def theorem(c,name,way,eqs):
    """way: term, (name, direction), term, ..."""
    ts=way[::2]; n=max(size(ts[0]),size(ts[-1]))
    draw=lambda t: build(n,[t],c)
    g=draw(ts[0]); chain=[]
    for i,(rn,d) in enumerate(way[1::2]):
        l,r=eqs[rn]; m=max(size(l),size(r)); L,Rr=c.rules[rn].lhs,c.rules[rn].rhs; pl,pr=(l,r) if d>0 else (r,l)
        w=find(ts[i],ts[i+1],pl,pr)
        if not w: raise Fail(f'step not found {name} {rn} {paper(ts[i])} {paper(ts[i+1])}')
        ctx,s=w; args=tuple(s.get(k,('v',0)) for k in range(m)); hole=ctx(('piece',0,args))
        ga=build(n,[hole],c,L if d>0 else Rr); gb=build(n,[hole],c,Rr if d>0 else L)
        chain+=[x for x in c.connect(g,ga,[]) if x[1]!='refl']; chain.append((gb,('' if d>0 else '-')+rn)); g=draw(ts[i+1])
        chain+=[x for x in c.connect(gb,g,[]) if x[1]!='refl']
    A,B=draw(ts[0]),draw(ts[-1]); c.rules[name]=Rule(A,B,name); eqs[name]=(way[0],way[-1])
    c.lines.append(('rewrite',name,graph_to_term(A),chain,paper(ts[0])+' = '+paper(ts[-1])))
