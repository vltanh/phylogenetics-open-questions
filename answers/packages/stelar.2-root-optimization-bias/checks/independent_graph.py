from itertools import combinations
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
import sympy as s

def canon(t):
    if isinstance(t,int):return t
    return tuple(sorted((canon(t[0]),canon(t[1])),key=repr))

def leafset(t):
    if isinstance(t,int):return frozenset([t])
    return leafset(t[0])|leafset(t[1])

def clusters(t):
    if isinstance(t,int):return frozenset()
    return clusters(t[0])|clusters(t[1])|frozenset([leafset(t)])

@lru_cache(None)
def triplets(t):
    cs=clusters(t); ans=[]
    for tr in combinations(range(5),3):
        pairs=[pair for pair in combinations(tr,2)
               if any(set(pair)<=C and not (set(tr)-set(pair))<=C for C in cs)]
        assert len(pairs)==1
        ans.append(pairs[0])
    return tuple(ans)

@lru_cache(None)
def roots(t):
    adj=defaultdict(set); serial=[5]
    def visit(u):
        if isinstance(u,int):return u
        node=serial[0];serial[0]+=1
        for v in u:
            c=visit(v);adj[node].add(c);adj[c].add(node)
        return node
    r=visit(t)
    a,b=adj[r]
    adj[a].remove(r);adj[b].remove(r);del adj[r]
    adj[a].add(b);adj[b].add(a)
    def branch(v,parent):
        if v<5:return v
        child=sorted(adj[v]-{parent})
        assert len(child)==2
        return canon((branch(child[0],v),branch(child[1],v)))
    edges=[(a,b) for a in adj for b in adj[a] if a<b]
    assert len(edges)==7
    return frozenset(canon((branch(a,b),branch(b,a))) for a,b in edges)

S=canon((((0,1),2),(3,4)));C=canon((0,(1,(2,(3,4)))))
@lru_cache(None)
def best_gap(g):
    rs=roots(g)
    a=max(sum(x==y for x,y in zip(triplets(S),triplets(r))) for r in rs)
    b=max(sum(x==y for x,y in zip(triplets(C),triplets(r))) for r in rs)
    return b-a

@lru_cache(None)
def kingman(forest):
    if len(forest)==1:return ((forest[0],F(1)),)
    ans=defaultdict(F)
    pairs=list(combinations(range(len(forest)),2))
    for i,j in pairs:
        nxt=tuple(sorted([x for k,x in enumerate(forest) if k not in (i,j)]+[canon((forest[i],forest[j]))],key=repr))
        for g,p in kingman(nxt):ans[g]+=p/len(pairs)
    return tuple(ans.items())

left=[((0,1),2),(((0,1),2),),(0,1,2),((0,1),2),(((0,1),2),),((0,2),1),(((0,2),1),),((1,2),0),(((1,2),0),)]
right=[(3,4),((3,4),)]
table=[]; trees=set()
for i,l in enumerate(left):
    row=[]
    for j,r in enumerate(right):
        forest=tuple(sorted([canon(t) for t in l+r],key=repr))
        law=kingman(forest)
        assert sum(p for _,p in law)==1
        assert all(leafset(t)==frozenset(range(5)) and p>0 for t,p in law)
        trees.update(t for t,p in law)
        row.append(sum(p*best_gap(t) for t,p in law))
    table.append(row)
print('independent root-gap table:', [[str(x) for x in row] for row in table])
expected=[[F(8,3),F(0)],[F(0),F(0)],[F(34,15),-F(2,3)],[F(8,3),F(0)],[F(0),F(0)],[F(5,3),-F(1)],[-F(1),-F(1)],[F(1),-F(1)],[-F(1),-F(1)]]
assert table==expected
u,x,y=s.symbols('u x y')
w=[(1-u)*x,(1-u)*(1-x),u*x**3,u*(x-x**3)/2,u*(2-3*x+x**3)/6,u*(x-x**3)/2,u*(2-3*x+x**3)/6,u*(x-x**3)/2,u*(2-3*x+x**3)/6]
assert s.expand(sum(w))==1
law_gap=s.expand(sum(a*(y*s.Rational(row[0])+(1-y)*s.Rational(row[1])) for a,row in zip(w,table)))
formula=(40*x*y+u*(15*x*y-11*x**3*y-10))/15
assert s.expand(law_gap-formula)==0
assert formula.subs({u:1,x:s.Rational(1,2),y:s.Rational(1,2)})==s.Rational(49,240)
assert formula.subs({u:s.Rational(1,60),x:s.Rational(1,2),y:s.Rational(1,2)})==s.Rational(3163,4800)
assert roots(S)==roots(C)
assert len(trees)==105
print('105 rooted trees checked; expected formula:',s.factor(law_gap))
print('PASS: 18 root laws, exact gap table, symbolic polynomial, normalization, sharp boundary, positive point; S and C share unrooted topology.')
