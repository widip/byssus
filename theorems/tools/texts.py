"""texts.py PRELUDE : reads list.chyp of byssus and writes its programs as texts, in the terms of make.py.
A program that calls itself is text.rec of a body, which gets the couple of its own text and the input."""
import os,sys,tempfile
import chyp.parser
from theories import terms
ATOMS={'fst':'text.fst','snd':'text.snd','pairp':'text.pairp','ite':'text.ite','add':'text.add','sub':'text.sub','lt':'text.lt','run':'text.run'}
LOOPS=['list.turn.onto','list.size.from','list.map.from','list.keep.from','list.fold.from','list.each.from','list.skip.from','list.take.from']
PLAIN=['list.done','list.turn','list.size','list.map.end','list.fold.end','list.skip.end','list.take.end']                       # one input, and they call no loop that is around them
OPEN=['list.join','list.map','list.keep','list.fold','list.each','list.add','list.skip','list.at','list.take']                                # several inputs, here as one nest of pairs
def bodies(prelude):
    d=tempfile.mkdtemp(); os.symlink(os.path.abspath(prelude),d+'/lib')
    s=chyp.parser.parse('import lib.list\n',d+'/all.chyp'); assert not s.errors,s.errors[:2]
    return {n[:-4]:(terms(r.rhs)[0],len(r.rhs.inputs())) for n,r in s.rules.items() if n.startswith('list.') and n.endswith('_def') and len(r.rhs.outputs())==1}
def chain(a,b): return b if a=='text.same' else f'text.then({a}, {b})'
def texts(prelude):
    B=bodies(prelude); out={}
    def text(t,x,me):
        """t as a text whose input is found with x. me: the loop around it, whose text is the first half of what comes in"""
        if t[0]=='v': return x[t[1]]
        b,*a=t
        if b=='n.0' or b=='n.1': return f'text.always({b})'
        if b.startswith('quote.'):
            q=b[6:]
            if me and q==me[0]+'.more': return f'text.then(text.both(text.always({me[1]}.more), text.fst), text.pev)'
            return f'text.always({q})'
        a=[text(y,x,me) for y in a]
        if b=='cons': return f'text.both({a[0]}, {a[1]})'
        if b=='ite': return f'text.then(text.both({a[0]}, text.both({a[1]}, {a[2]})), text.ite)'
        if me and b==me[1]: return f'text.then(text.both(text.fst, {a[0]}), text.run)'
        if len(a)==1: return chain(a[0],ATOMS.get(b,b))
        return f'text.then(text.both({a[0]}, {a[1]}), {ATOMS.get(b,b)})'
    for n in LOOPS:
        short=n.rsplit('.',1)[0]; me=(short,n)
        out[n+'.more']=text(B[short+'.more'][0],['text.snd'],me)
        out[n+'.body']=text(B[n][0],['text.snd'],me)
        out[n]=f'text.rec({n}.body)'
    for n in PLAIN: out[n]=text(B[n][0],['text.same'],None)
    places={2:['text.fst','text.snd'],3:['text.fst','text.then(text.snd, text.fst)','text.then(text.snd, text.snd)']}
    for n in OPEN: out[n]=text(B[n][0],places[B[n][1]],None)
    order=['list.done','list.fold.end','list.turn.onto','list.turn','list.map.end','list.size.from','list.size','list.map.from','list.keep.from','list.fold.from','list.each.from','list.skip.end','list.skip.from','list.take.end','list.take.from',*OPEN]
    res=[]
    for n in order:
        for m in ((n+'.more',n+'.body',n) if n in LOOPS else (n,)): res.append((m,out[m]))
    return res
TREES={'term.look':['here','none','found','next'],'term.apply.from':['pair','leaf'],'term.occurs.from':['pair','leaf','rest'],'term.count':['pair','leaf'],'term.least':['pair','leaf'],'term.lower.from':['pair','leaf']}
SORTS={'list.merge':['both','last','left','right'],'list.sort':['two','one']}
def trees(prelude,loops=TREES,file='lib.unify',start='term.',others=['term.apply','term.occurs','term.fresh'],own=None):
    """the same for the programs of unify.chyp that go down a term, each with the programs that it is made of. What a program hands over to another one is written in place, with text.pev where that one calls the loop"""
    d=tempfile.mkdtemp(); os.symlink(os.path.abspath(prelude),d+'/lib')
    if own: os.symlink(os.path.abspath(own),f'{d}/{file}.chyp')
    s=chyp.parser.parse(f'import {file}\n',d+'/all.chyp'); assert not s.errors,s.errors[:2]
    B={n[:-4]:(terms(r.rhs)[0],len(r.rhs.inputs())) for n,r in s.rules.items() if n.startswith(start) and n.endswith('_def') and len(r.rhs.outputs())==1}
    def parts(t): return [t] if t[0]=='v' else [t,*(y for x in t[1:] for y in parts(x))]
    def calls(q,me): return q in B and any(y[0]==me or y[0].startswith('quote.') and y[0][6:]!=me and calls(y[0][6:],me) for y in parts(B[q][0]))
    ends={'eq':'text.eq','div':'text.div','mul':'text.mul','mod':'text.mod',**ATOMS}
    def text(t,x,me):
        if t[0]=='v': return x[t[1]]
        b,*a=t
        if b in ('n.0','n.1','n.2'): return f'text.always({b})'
        if b.startswith('quote.'): return f'text.then(text.both(text.always({b[6:]}), text.fst), text.pev)' if me and calls(b[6:],me) else f'text.always({b[6:]})'
        a=[text(y,x,me) for y in a]
        if b=='cons': return f'text.both({a[0]}, {a[1]})'
        if b=='ite': return f'text.then(text.both({a[0]}, text.both({a[1]}, {a[2]})), text.ite)'
        if b==me: return f'text.then(text.both(text.fst, {a[0] if len(a)==1 else f"text.both({a[0]}, {a[1]})"}), text.run)'
        return chain(a[0],ends.get(b,b)) if len(a)==1 else f'text.then(text.both({a[0]}, {a[1]}), {ends.get(b,b)})'
    def whole(t,x,me):
        """what the loop gives is worked out once, also where the line uses it twice"""
        own=[y for y in parts(t) if y[0]==me]; once=list(dict.fromkeys(own))
        if len(own)==len(once): return text(t,x,me)
        new=lambda u: ('v',once.index(u)) if u in once else (u[0],*(u[1:] if u[0]=='v' else map(new,u[1:])))
        return f"text.then({text(('cons',*once),x,me)}, {text(new(t),['text.fst','text.snd'],None)})"
    out=[]
    for n,ps in loops.items():
        short=n.removesuffix('.from')
        for q in reversed(ps): out.append((f'{short}.{q}',whole(B[f'{short}.{q}'][0],['text.snd' if calls(f'{short}.{q}',n) else 'text.same'],n)))
        if n=='term.occurs.from': out.insert(len(out)-3,('term.yes',whole(B['term.yes'][0],['text.same'],None)))
        out+=[(n+'.body',text(B[n][0],['text.snd'] if B[n][1]==1 else ['text.then(text.snd, text.fst)','text.then(text.snd, text.snd)'],n)),(n,f'text.rec({n}.body)')]
    for n in others: out.append((n,text(B[n][0],['text.fst','text.snd'],None)))
    return out
def sorting(prelude):
    """the same for list.merge and list.sort"""
    return trees(prelude,SORTS,'lib.list','list.',[])
def power(prelude):
    """the same for examples/basics/power.chyp"""
    return trees(prelude,{'power':['even','odd','step','zero']},'power','power',[],os.path.join(os.path.dirname(os.path.abspath(prelude)),'..','examples','basics','power.chyp'))
if __name__=='__main__':
    for n,t in [*texts(sys.argv[1]),*trees(sys.argv[1]),*sorting(sys.argv[1]),*power(sys.argv[1])]: print(f'def {n} = {t}')
