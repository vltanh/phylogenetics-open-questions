#!/usr/bin/env python3
"""Independent exact graph and metric checks; no Lean invocation."""
from fractions import Fraction as F
from itertools import combinations, product
import json

E = {(0,1),(0,6),(1,2),(1,3),(2,3),(2,5),(3,4),(4,7),(4,8),(5,9),(5,10),(6,11),(6,12)}
LEAVES = tuple(range(7,13))

def tree_shape(edges, vertex=0):
    children=sorted(v for u,v in edges if u==vertex)
    if not children:
        assert vertex in LEAVES
        return ('leaf',vertex)
    sub=[tree_shape(edges,v) for v in children]
    return sub[0] if len(sub)==1 else ('fork',tuple(sorted(sub,key=repr)))

def splits(edges, leaves):
    adj={v:set() for e in edges for v in e}
    for a,b in edges: adj[a].add(b); adj[b].add(a)
    out=set()
    leaves=set(leaves)
    for a,b in edges:
        seen={a}; stack=[a]
        while stack:
            v=stack.pop()
            for w in adj[v]:
                if {v,w}=={a,b} or w in seen: continue
                seen.add(w); stack.append(w)
        x=frozenset(leaves & seen); y=frozenset(leaves-seen)
        if x and y: out.add(frozenset((x,y)))
    return out

def path_distance(edges, lengths, a, b):
    adj={v:[] for e in edges for v in e}
    for u,v in edges:
        adj[u].append((v,lengths[u,v])); adj[v].append((u,lengths[u,v]))
    stack=[(a,None,F(0))]
    while stack:
        x,parent,d=stack.pop()
        if x==b: return d
        stack.extend((y,x,d+t) for y,t in adj[x] if y!=parent)
    raise AssertionError('disconnected')

def arms(edges,lengths,ports=(7,9,11)):
    a,b,c=ports
    ab=path_distance(edges,lengths,a,b); ac=path_distance(edges,lengths,a,c); bc=path_distance(edges,lengths,b,c)
    return ((ab+ac-bc)/2,(ab+bc-ac)/2,(ac+bc-ab)/2)

def cov(states,weights,i,j):
    ex=sum(w*s[i] for w,s in zip(weights,states)); ey=sum(w*s[j] for w,s in zip(weights,states))
    return sum(w*s[i]*s[j] for w,s in zip(weights,states))-ex*ey

def main():
    for v in range(13):
        deg=(sum(b==v for a,b in E),sum(a==v for a,b in E))
        assert deg==((0,2) if v==0 else (2,1) if v==3 else (1,0) if v>=7 else (1,2))
    assert all(a<b for a,b in E)
    switch=[E-{(2,3)}, E-{(1,3)}]
    contracted={(0,1),(0,6),(1,4),(1,5),(4,7),(4,8),(5,9),(5,10),(6,11),(6,12)}
    assert tree_shape(switch[0])==tree_shape(switch[1])==tree_shape(contracted)
    assert splits(switch[0],LEAVES)==splits(switch[1],LEAVES)==splits(contracted,LEAVES)
    quartets=0
    for q in combinations(LEAVES,4):
        assert splits(switch[0],q)==splits(switch[1],q)==splits(contracted,q)
        quartets+=1
    # All proper nonempty three-port cuts are boundary cuts.
    ports=frozenset(range(3)); pendant={frozenset((frozenset([i]),ports-{i})) for i in ports}
    for k in [1,2]:
        for s in combinations(ports,k):
            s=frozenset(s); assert frozenset((s,ports-s)) in pendant
    # Derive arms from actual weighted switching graphs, not from the target covariance formula.
    metric_cases=noise_cases=0
    for g,t,h1,h2 in product([F(1,7),F(1,2),F(5,6)],[F(1,3),F(2),F(7,3)],[F(1,4),F(3,2)],[F(1,5),F(5,2)]):
        lengths={e:F(1+(e[0]+e[1])%5,3) for e in E}
        lengths[1,2]=t; lengths[1,3]=h1; lengths[2,3]=h2
        vals=[arms(s,lengths) for s in switch]
        weights=[1-g,g]
        # The non-hybrid ports are B and C. Port A is descended from hybrid vertex 3.
        assert cov(vals,weights,1,2)==-g*(1-g)*t*t
        metric_cases+=1
        # Independent 2-state decorations on B and C; exact product law.
        noisy=[]; prob=[]
        for z,i,j in product(range(2),repeat=3):
            a,b,c=vals[z]
            noisy.append((a,b+[F(1,9),F(4,3)][i],c+[F(2,7),F(8,5)][j]))
            prob.append(weights[z]*[F(2,5),F(3,5)][i]*[F(1,4),F(3,4)][j])
        assert sum(prob)==1
        assert cov(noisy,prob,1,2)==-g*(1-g)*t*t
        noise_cases+=1
    result={'status':'passed','graph_switchings':2,'quartet_restrictions':quartets,
            'proper_three_port_cuts':6,'metric_graph_cases':metric_cases,
            'independent_noise_cases':noise_cases,'arithmetic':'exact Fraction',
            'lean_compilation':'not run, as requested'}
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
