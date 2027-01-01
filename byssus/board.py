"""`byssus moves --page`: a proof as a picture where boxes and rules are chosen with the mouse.

Each choice is written into the proof file as a Chyp step. The page looks at the file every second, so what an
agent or an editor writes there shows up too. Only this computer can open the page.
"""
from __future__ import annotations

import json
import os
import re
import secrets
import webbrowser
from http.server import BaseHTTPRequestHandler, HTTPServer
from typing import Any

from .diagram import term
from .draw import STYLE, svg
from .files import Problem
from .kernel.graph import Graph
from .kernel.matcher import find_iso
from .moves import LEFT, Move, Work, drawings, moves, numbered, rest, take, undo, work


def picture(g: Graph, new: set[int] = frozenset()) -> str:           # type: ignore[assignment]
    """The drawing, where every box says its number, and dots have a place around them that is easy to hit."""
    number = numbered(g)
    order = iter([number[e] for e in g.edges()])

    def named(m: re.Match[str]) -> str:
        n = next(order)
        around = re.sub(r'class="[^"]*"|r="[^"]*"', '', m[0]).replace('<circle', '<circle class="hit" r="15"') if m[1] == 'circle' else ''
        return f'{m[0][:-2]} data-n="{n}"/>' + (f'{around[:-2]} data-n="{n}"/>' if around else '')
    return re.sub(r'<(circle|rect) [^>]*/>', named, svg(g, new, style=False))


def sides(w: Work, expr: str) -> list[str]:
    rule = w.prog.state.rules[expr.removeprefix('-')]
    pair = [svg(rule.lhs, style=False), svg(rule.rhs, style=False)]
    return pair[::-1] if expr.startswith('-') else pair


def shown(m: Move) -> dict[str, Any]:
    return {'rule': m.rule, 'places': m.places, 'term': term(m.result), 'done': m.done, 'same': bool(m.drawing)}


def state(path: str, name: str, goal: str) -> dict[str, Any]:
    w = work(path, name, goal)
    found = moves(w)
    with open(path, encoding='utf-8') as f:
        text = f.read()[w.start:max(w.end, 0)]
    return {'name': name, 'file': os.path.basename(path), 'text': text or term(w.now), 'svg': picture(w.now), 'steps': w.steps,
            'goal': svg(w.goal, style=False) if w.goal else '', 'goalTerm': goal,
            'finished': w.goal is not None and find_iso(w.now, w.goal) is not None,
            'left': LEFT[drawings(w)(w.now)] if w.goal else '', 'moves': [shown(m) for m in found], 'rules': {m.rule: sides(w, m.rule) for m in found}}


def act(path: str, name: str, goal: str, what: dict[str, Any]) -> None:
    w = work(path, name, goal)
    if what.get('undo'):
        undo(w)
        return
    if what.get('finish'):
        for m in rest(w):
            take(w, m)
            w = work(path, name, goal)
        return
    move = next((m for m in moves(w) if m.rule == what.get('rule') and term(m.result) == what.get('term')), None)
    if move is None:
        raise Problem('the file has changed, and this move no longer fits')
    take(w, move)


def serve(path: str, name: str, goal: str, port: int = 0, browser: bool = True) -> int:
    state(path, name, goal)                              # what is wrong is said here, not in the page
    server = server_for(path, name, goal, port)
    where = f'http://127.0.0.1:{server.server_port}/?key={server.key}'     # type: ignore[attr-defined]
    print(f'{where}\nEach rule that you choose is written to {path}. Ctrl-C ends it.', flush=True)
    if browser:
        webbrowser.open(where)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


def server_for(path: str, name: str, goal: str, port: int = 0) -> HTTPServer:
    key = secrets.token_urlsafe(16)

    class Handler(BaseHTTPRequestHandler):
        def allowed(self) -> bool:
            """Only this page: other sites know neither the key nor, by a changed name server, the right host."""
            host = self.headers.get('Host', '')
            given = self.path.partition('key=')[2]
            ok = host == f'127.0.0.1:{self.server.server_port}' and secrets.compare_digest(given.encode(), key.encode())    # type: ignore[attr-defined]
            if not ok:
                self.answer(403, 'text/plain', 'open the address that byssus printed')
            return ok

        def answer(self, code: int, kind: str, text: str) -> None:
            data = text.encode()
            self.send_response(code)
            self.send_header('Content-Type', f'{kind}; charset=utf-8')
            self.send_header('Content-Length', str(len(data)))
            self.send_header('Cache-Control', 'no-store')
            self.send_header('Referrer-Policy', 'no-referrer')
            self.end_headers()
            self.wfile.write(data)

        def now(self) -> None:
            try:
                self.answer(200, 'application/json', json.dumps(state(path, name, goal)))
            except Problem as e:
                self.answer(200, 'application/json', json.dumps({'problem': str(e)}))

        def do_GET(self) -> None:
            if self.allowed():
                if self.path.startswith('/state?'):
                    self.now()
                else:
                    self.answer(200, 'text/html', page('null'))

        def do_POST(self) -> None:
            if self.allowed():
                try:
                    act(path, name, goal, json.loads(self.rfile.read(int(self.headers.get('Content-Length', 0)))))
                except Problem as e:
                    self.answer(200, 'application/json', json.dumps({'problem': str(e)}))
                else:
                    self.now()

        def log_message(self, *_: Any) -> None:
            pass
    server = HTTPServer(('127.0.0.1', port), Handler)
    server.key = key                                     # type: ignore[attr-defined]
    return server


def everything(path: str, name: str, goal: str, limit: int = 2000) -> dict[str, Any]:
    """All diagrams that the rules reach from here, for a page that needs no server. Refuses when there are more than `limit`."""
    w = work(path, name, goal)
    first, graphs = w.now, [w.now]
    out: list[dict[str, Any]] = []
    places = {kinds(w.now): [0]}
    rules: dict[str, list[str]] = {}
    while len(out) < len(graphs):
        w.now = graphs[len(out)]
        found = []
        for m in moves(w):
            near = places.setdefault(kinds(m.result), [])
            to = next((i for i in near if find_iso(graphs[i], m.result)), None)
            if to is None:
                to = len(graphs)
                if to >= limit:
                    raise Problem(f'the rules reach more than {limit} diagrams')
                near.append(to)
                graphs.append(m.result)
            rules.setdefault(m.rule, sides(w, m.rule))
            found.append({'rule': m.rule, 'places': m.places, 'to': to, 'done': m.done, 'same': bool(m.drawing)})
        out.append({'svg': picture(w.now), 'term': term(w.now), 'moves': found, 'left': LEFT[drawings(w)(w.now)] if w.goal else '',
                    'finished': w.goal is not None and find_iso(w.now, w.goal) is not None})
    return {'name': name, 'file': os.path.basename(path), 'start': term(first), 'goal': svg(w.goal, style=False) if w.goal else '',
            'goalTerm': goal, 'rules': rules, 'diagrams': out}


def kinds(g: Graph) -> tuple[tuple[str, tuple[str, ...]], ...]:
    """The same for equal diagrams, and quick: each box with the boxes that it needs."""
    maker = {v: str(g.edge_data(e).value) for e in g.edges() for v in g.target(e)}
    return tuple(sorted((str(g.edge_data(e).value), tuple(maker.get(v, '') for v in g.source(e))) for e in g.edges()))


def page(data: str) -> str:
    return PAGE.replace('@STYLE@', STYLE).replace('@DATA@', data.replace('</', '<\\/'))


PAGE = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Prove it by hand</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
@STYLE@
:root{color-scheme:dark;--bg:#000;--ink:#f6f3df;--soft:#151406;--line:#4a4620;--sun:#ffee05}
*{box-sizing:border-box;min-width:0}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.5 Arimo,Arial,sans-serif;overflow-x:clip}
header,main{padding:20px max(4vw,16px)}
header{background:var(--sun);color:#000;--box:#ffee05;--const:#fff79a;--new:#000}
h1{font:400 clamp(32px,5vw,48px)/1.05 "Noto Serif","Times New Roman",serif;margin:0 0 6px}
h2{font-size:18px;margin:0 0 8px}p{margin:0 0 12px;max-width:68ch}
code,pre{font-family:"IBM Plex Mono",ui-monospace,Menlo,Consolas,monospace;font-size:14px}code{overflow-wrap:anywhere}
.ends{display:grid;grid-template-columns:minmax(0,1.7fr) minmax(0,1fr);gap:8px 32px;border-top:2px solid #000;padding-top:12px}
.art{overflow-x:auto;min-height:200px;display:flex;align-items:center}.art svg{flex:none;margin:auto;overflow:visible}
#now svg{zoom:1.35}#goal{opacity:.8}
svg{background:none}[data-n]{cursor:pointer}.hit{fill:transparent}
#now rect.on{fill:#000}#now rect.on+text{fill:#ffee05}#now rect:not(.on):hover,#now rect.may{stroke-width:4}
#now text{pointer-events:none}#now .dot.on,#now .dot.may{stroke:#000;stroke-width:9}#now .hit:hover{fill:#0002}
[data-n]:focus-visible{outline:3px solid #000;outline-offset:3px}
.bar{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-top:10px}
button{font:inherit;color:inherit;background:none;border:2px solid currentColor;border-radius:99px;min-height:44px;padding:0 18px;cursor:pointer}
button:disabled{opacity:.35;cursor:default}button:focus-visible{outline:3px solid currentColor;outline-offset:2px}
main{display:grid;grid-template-columns:minmax(0,1.2fr) minmax(0,1fr);gap:28px 40px}
#moves{display:grid;gap:8px}#moves button{border-radius:6px;border:1px solid var(--line);background:var(--soft);padding:8px 12px;text-align:left;--box:var(--soft);--const:#38340a}
#moves button:hover,#moves button:focus-visible{border-color:var(--sun)}#moves button.done{border:2px solid var(--sun)}
.rule{display:flex;align-items:center;gap:12px;overflow:hidden}.rule svg{flex:none;zoom:.72;color:var(--sun)}
pre{background:var(--soft);padding:14px;margin:0 0 12px;white-space:pre-wrap;overflow-wrap:anywhere;line-height:1.6}
#say{min-height:24px;margin:0}
@media(max-width:700px){.ends,main{grid-template-columns:minmax(0,1fr)}.art{min-height:120px}#now svg{zoom:1.1}}
</style></head><body>
<header><h1 id="title"></h1><p id="how">Click boxes to choose a part of the diagram. The list shows the rules that fit there.</p>
<div class="ends"><div><h2>Now</h2><div class="art" id="now"></div></div><div><h2>Goal</h2><div class="art" id="goal"></div></div></div>
<div class="bar"><button id="finish" hidden>Finish</button><button id="undo">Undo</button><button id="again">Start again</button><button id="none">Choose nothing</button><p id="say" role="status"></p></div></header>
<main><section><h2 id="count"></h2><div id="moves"></div></section>
<section><h2>The proof in Chyp</h2><pre id="text"></pre><button id="copy">Copy</button></section></main>
<script>{
const $=i=>document.getElementById(i),DATA=@DATA@,key=location.search;
let s,on=new Set(),walk=[],busy=false,last='';
const here=()=>{const at=walk.length?walk.at(-1).to:0,d=DATA.diagrams[at];
  return{...DATA,...d,steps:walk.length,moves:d.moves.map(m=>({...m,term:DATA.diagrams[m.to].term}))}};
const ask=async what=>{
  if(DATA){if(what?.undo)walk.pop();else if(what?.again)walk=[];else if(what)walk.push(what);return here()}
  const r=await fetch(what?'/act'+key:'/state'+key,what?{method:'POST',body:JSON.stringify(what)}:{});return r.json()};
const boxes=()=>[...$('now').querySelectorAll('[data-n]')];
const mark=(cls,want)=>boxes().forEach(b=>b.classList.toggle(cls,want.has(+b.dataset.n)));
const fits=m=>m.places.find(p=>[...on].every(n=>p.includes(n)));
const list=()=>{
  mark('on',on);const found=s.finished?[]:s.moves.filter(fits);
  $('count').textContent=s.finished?'The two diagrams are the same':`${found.length} rule${found.length===1?' fits':'s fit'}${on.size?' the boxes that you chose':''}`;
  $('none').disabled=!on.size;$('moves').textContent='';
  for(const m of found){const b=document.createElement('button'),r=document.createElement('div'),c=document.createElement('code');
    c.textContent=m.rule+(m.done?', reaches the goal':m.same?', same drawing':'');if(m.done)b.className='done';
    r.className='rule';r.innerHTML=s.rules[m.rule].join('<b>=</b>');b.append(c,r);
    const p=new Set(fits(m));b.onmouseenter=b.onfocus=()=>mark('may',p);b.onmouseleave=b.onblur=()=>mark('may',new Set);
    b.onclick=()=>go(m);$('moves').append(b)}};
const draw=t=>{
  if(t.problem){$('say').textContent=t.problem;return}
  const same=JSON.stringify(t);if(same===last)return;last=same;s=t;on=new Set;
  $('title').textContent=s.name;$('now').innerHTML=s.svg;$('goal').innerHTML=s.goal||'<p>No goal was given: add --to DIAGRAM.</p>';
  $('say').textContent=s.finished?`Proved in ${s.steps} steps.`:`${s.steps} step${s.steps===1?'':'s'} so far. ${s.left.replaceAll('`','')}`;
  $('finish').hidden=!!DATA||s.finished||!s.left.startsWith('The same');$('undo').disabled=!s.steps;$('again').hidden=!DATA;$('again').disabled=!s.steps;
  $('text').textContent=DATA?`rewrite ${s.name} :\n  ${DATA.start}`+walk.map(m=>`\n  = ${m.term} by ${m.rule}`).join(''):s.text;
  for(const b of boxes()){if(b.classList.contains('dot')&&!b.classList.contains('hit'))continue;
    b.tabIndex=0;b.setAttribute('role','button');b.setAttribute('aria-label','Box '+b.dataset.n);
    b.onclick=()=>{const n=+b.dataset.n;on.has(n)?on.delete(n):on.add(n);list()};
    b.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();b.onclick()}}}
  list()};
const go=async what=>{if(busy)return;busy=true;try{draw(await ask(what))}catch{$('say').textContent='byssus has ended. Start it again to go on.'}busy=false};
$('undo').onclick=()=>go({undo:1});$('finish').onclick=()=>go({finish:1});$('again').onclick=()=>go({again:1});$('none').onclick=()=>{on.clear();list()};
$('copy').onclick=async()=>{try{await navigator.clipboard.writeText($('text').textContent);$('copy').textContent='Copied'}catch{$('copy').textContent='Select the text to copy it'}};
go();if(!DATA)setInterval(()=>go(),1000)
}</script></body></html>
'''
