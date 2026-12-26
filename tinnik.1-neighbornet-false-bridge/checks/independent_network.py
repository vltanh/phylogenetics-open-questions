"""Independent root audit: four labelled lineages on literal directed edges.

No import from the authoring agent's implementation. Exact Fraction arithmetic.
At most two disjoint groups can coalesce on incomparable outgoing edges;
when both do, their two pairs specify the same unrooted quartet split.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json

from pathlib import Path
data=json.loads((Path(__file__).resolve().parent/'witness.json').read_text())
arcs=[tuple(e) for e in data['edges']]
V=sorted({x for e in arcs for x in e})
parents={v:sorted(p for p,c in arcs if c==v) for v in V}
children={v:sorted(c for p,c in arcs if p==v) for v in V}
ages={int(k):v for k,v in data['ages'].items()}
gamma={int(k):Q(v) for k,v in data['gamma'].items()}
survival={tuple(e):Q(y) for e,y in data['survival']}
leaves=set(range(6)); root=next(v for v in V if not parents[v])
assert all(ages[p]>ages[c] for p,c in arcs)
assert all((len(parents[v]),len(children[v])) in
           ([(0,2)] if v==root else [(1,0)] if v in leaves else [(1,2),(2,1)]) for v in V)
topo=[];done=set()
while len(done)<len(V):
    v=next(v for v in V if v not in done and set(children[v])<=done)
    topo.append(v);done.add(v)

def pair_split(i,j):
    side={i,j}
    if 0 not in side: side=set(range(4))-side
    return {frozenset({0,1}):0,frozenset({0,2}):1,frozenset({0,3}):2}[frozenset(side)]

def law(taxa):
    states={tuple(taxa):Q(1)}; answer=[Q(0)]*3
    for v in topo:
        after=defaultdict(Q)
        for loc,mass in states.items():
            ids=[i for i,p in enumerate(loc) if p==v]
            if not ids:
                after[loc]+=mass;continue
            ps=parents[v]
            if not ps:
                assert len(ids)==4
                for j in range(3):answer[j]+=mass/3
                continue
            for assignment in product(ps,repeat=len(ids)):
                w=mass
                if len(ps)==2:
                    w*=gamma[v]**assignment.count(ps[0])*(1-gamma[v])**assignment.count(ps[1])
                nl=list(loc)
                for i,p in zip(ids,assignment):nl[i]=p
                for p in ps:
                    group=[i for i,q in zip(ids,assignment) if q==p]
                    pairs=list(combinations(group,2))
                    if pairs:
                        z=survival[v,p]**len(pairs)
                        for i,j in pairs:answer[pair_split(i,j)]+=w*(1-z)/len(pairs)
                        w*=z
                after[tuple(nl)]+=w
        states=dict(after)
    assert not states
    assert sum(answer)==1
    return answer

taxa4=list(combinations(range(6),4))
laws=[law(q) for q in taxa4]
assert laws==[[Q(x) for x in row] for row in data['cfs']],(laws,data['cfs'])

# Actual displayed quartet supports from every full switching.
hybrids=sorted(gamma)
supports=[set() for _ in taxa4]
for bits in product([0,1],repeat=len(hybrids)):
    chosen={h:parents[h][b] for h,b in zip(hybrids,bits)}
    tree=[(p,c) for p,c in arcs if c not in chosen or chosen[c]==p]
    descendants={}
    for v in topo:
        descendants[v]=({v} if v in leaves else set()).union(
            *(descendants[c] for p,c in tree if p==v))
    splits=[descendants[c] for p,c in tree]
    for qi,q in enumerate(taxa4):
        qs=set(q); inferred=set()
        for split in splits:
            side=split & qs
            if len(side)==2:
                ids=[q.index(t) for t in side]
                inferred.add(pair_split(*ids))
        assert len(inferred)==1,(bits,q,inferred)
        supports[qi]|=inferred
assert all(max(cf[k] for k in range(3) if k not in sup)<min(cf[k] for k in sup)
           for cf,sup in zip(laws,supports) if len(sup)<3)

# NANUQ's discrete distance, independently reconstructed from quartet types.
D=[[Q(0) for _ in range(6)] for _ in range(6)]
for a,b in combinations(range(6),2):
    val=Q(8)
    for q,cf in zip(taxa4,laws):
        if a not in q or b not in q: continue
        k=pair_split(q.index(a),q.index(b))
        vals=sorted(cf)
        if vals[0]==vals[1]:
            best=cf.index(max(cf));val+=0 if k==best else 2
        else:
            worst=cf.index(min(cf));val+=2 if k==worst else 1
    D[a][b]=D[b][a]=val
assert D==data['D']

# Graph cut edges and level; only an edge with at least two taxa on both sides
# contributes a nontrivial tree-of-blobs split.
U={v:set() for v in V}
for p,c in arcs:U[p].add(c);U[c].add(p)
bridges=[]
for p,c in arcs:
    seen={p};todo=[p]
    while todo:
        v=todo.pop()
        for w in U[v]:
            if {v,w}=={p,c}:continue
            if w not in seen:seen.add(w);todo.append(w)
    if c not in seen:
        side=seen & leaves
        if 1<len(side)<5:
            if 0 not in side:side=leaves-side
            bridges.append(tuple(sorted(side)))
assert set(bridges)=={(0,1)},bridges
noncut_margins=[sorted(cf)[1]-min(cf) for cf in laws if len(set(cf))==3]
print(json.dumps({'quartet_laws':len(laws),'exact_law_match':True,
 'switchings':2**len(hybrids),'nonanomalous_quartets':len(laws),
 'noncut_minimum_margin':str(min(noncut_margins)),
 'NANUQ_distance_match':True,'true_nontrivial_splits':bridges},indent=2))
