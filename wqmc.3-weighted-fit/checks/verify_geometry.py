#!/usr/bin/env python3
"""Exact symbolic graph/restriction checks for the concrete seven-leaf theorem.
Requires SymPy; never executes Lean and does not claim kernel verification.
"""
from itertools import combinations
from pathlib import Path
import json,re
import sympy as s
root=Path(__file__).resolve().parents[1]
source=root/'lean/WeightedFit'
geometry=(source/'Geometry.lean').read_text()
definitions=(source/'Defs.lean').read_text()
l=s.symbols('l0:11');u=s.symbols('u0:9');d=s.symbols('d0:11')
def parse(name,text,symbols):
    body=re.search(r'def '+name+r'.*?:=\s*!\[(.*?)\]',text,re.S).group(1)
    return [s.sympify(re.sub(r'l (\d+)',lambda m:str(symbols[int(m.group(1))]),v.strip()))
            for v in body.split(',')]
ci=parse('catI',definitions,u);cp=parse('catP',definitions,u)
I=parse('catSevenI',geometry,l);P=parse('catSevenP',geometry,l)
q7=list(combinations(range(7),4));q6=list(combinations(range(6),4))
# Ordinary adjacency graph, independent of the printed quartet tables.
positions=[0,0,1,2,3,4,4]
adj={i:[] for i in range(12)}
for i,v in enumerate(positions):
    adj[i].append((7+v,l[i]));adj[7+v].append((i,l[i]))
for j in range(4):
    adj[7+j].append((8+j,l[7+j]));adj[8+j].append((7+j,l[7+j]))
def distance(a,b):
    stack=[(a,-1,0)]
    while stack:
        v,parent,length=stack.pop()
        if v==b:return length
        stack.extend((w,v,length+x) for w,x in adj[v] if w!=parent)
    raise AssertionError('Disconnected tree')
for q,(a,b,c,e) in enumerate(q7):
    internal=(distance(a,c)+distance(b,e)-distance(a,b)-distance(c,e))/2
    pendant=distance(a,b)+distance(c,e)
    assert s.expand(internal-I[q])==0
    assert s.expand(pendant-P[q])==0
for letter,subset in [('D',[0,1,2,4,5,6]),('A',[1,2,3,4,5,6]),('G',[0,1,2,3,4,5])]:
    coords=parse('delete'+letter,geometry,l)
    idx=[q7.index(tuple(subset[i] for i in q)) for q in q6]
    # Also verify the actual Lean support-index table, not only the coordinate map.
    block=re.search(r'def delete'+letter+r'Index.*?:=\s*!\[(.*?)\]',geometry,re.S).group(1)
    assert idx==list(map(int,block.split(',')))
    for q,j in enumerate(idx):
        assert s.expand(ci[q].subs(dict(zip(u,coords)))-I[j])==0
        assert s.expand(cp[q].subs(dict(zip(u,coords)))-P[j])==0
for free,pend,other,qend in [(8,3,9,10),(7,0,1,0),(10,6,5,19)]:
    sub={x:0 for x in d};sub[d[free]]=d[free]
    sub[d[pend]]=-d[free];sub[d[other]]=-d[free]
    di=I[qend].subs(dict(zip(l,d))).subs(sub)
    dp=P[qend].subs(dict(zip(l,d))).subs(sub)
    assert s.expand(I[qend]*dp-di*P[qend]+d[free]*(P[qend]+2*l[free]))==0
a,b,t,A,B,T,K,w=s.symbols('a b t A B T K w')
old=(2-2*w)*a-w*(K+t+b);new=(2-2*w)*A-w*(K+T+B)
assert s.expand(new-old-w*(a+b-A-B)-((2-w)*(A-a)-w*(T-t)))==0
old=(2-2*w)*b-w*(K+a+t);new=(2-2*w)*B-w*(K+A+T)
assert s.expand(new-old-w*(a+b-A-B)-((2-w)*(B-b)-w*(T-t)))==0
report={'seven_graph_quartet_formulas':70,'restriction_identities':90,
        'restriction_support_maps':3,'kernel_coefficient_identities':3,
        'attachment_difference_identities':2,'arithmetic':'exact symbolic polynomials',
        'lean_compiled':False}
print(json.dumps(report,indent=2))
Path(__file__).with_name('geometry_results.json').write_text(json.dumps(report,indent=2)+'\n')
