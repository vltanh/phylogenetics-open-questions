"""Compare consensus results against all feasible completions on small profiles."""
from itertools import combinations,product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from consensus import Consensus,closure,mandatory,encode_graph
from compatibility import compatible,pair


def subsets(items):
    items=tuple(items)
    for n in range(len(items)+1):
        for sub in combinations(items,n):
            yield frozenset(sub)


def possible(taxa):
    features=[]
    for slots in product(range(3),repeat=len(taxa)):
        here=pair([x for x,t in zip(taxa,slots) if t==1],[x for x,t in zip(taxa,slots) if t==2])
        if here[0] and here not in mandatory(taxa):
            features.append(here)
    base=mandatory(taxa)
    systems=[base|s for s in subsets(features) if compatible(taxa,base|s)]
    return systems


def examine(taxa,rows):
    con=Consensus(taxa,rows)
    order=sorted(con.inc,key=lambda p:(-con.support[p],sorted(p[0]),sorted(p[1])))
    choices=[]
    for sub in subsets(order):
        closed=con.base|closure(sub)
        feasible=compatible(taxa,closed)
        assert feasible==all(not e<=sub for e in con.edges)
        if feasible and sub==closed-con.base:
            choices.append(closed)
    maximal=[s for s in choices if not any(s<t for t in choices)]
    assert con.loose()==frozenset.intersection(*maximal)
    greedy=con.greedy(order=order)
    assert greedy==max((s for s in choices if con.seed<=s),key=lambda s:tuple(p in s for p in order))
    tot=sum(con.support.values())
    loss=tot-max(sum(con.support[p] for p in s) for s in choices)
    assert con.within_loss(loss-1) is None
    optimum=con.within_loss(loss)
    assert optimum in choices and tot-sum(con.support[p] for p in optimum)==loss
    for features in (con.loose(),greedy,optimum):
        assert encode_graph(con.network(features))==set(features)
    return len(choices)


def realization(original_n,edges):
    colors=[0]*original_n
    h_edges=[]
    for a,b in edges:
        x=len(colors)
        colors.extend([1,2])
        h_edges.extend([(a,x),(x,x+1),(x+1,b)])
    v=len(colors)
    taxa=range(2*v+len(h_edges)+1)
    rows=[set(mandatory(taxa)) for _ in range(3)]
    features=[pair([2*i,2*i+1]+[2*v+j for j,e in enumerate(h_edges) if i in e]) for i in range(v)]
    for i,q in enumerate(features):
        rows[colors[i]].add(q)
    con=Consensus(taxa,rows)
    expected={frozenset((features[a],features[b])) for a,b in h_edges}
    assert con.edges==expected and all(con.support[q]==1 for q in features)
    orig=range(original_n)
    alpha=max(len(s) for s in subsets(orig) if all(not {a,b}<=s for a,b in edges))
    loss=v-len(edges)-alpha
    assert con.within_loss(loss-1) is None
    assert con.within_loss(loss) is not None


if __name__=='__main__':
    rng=Random(647)
    taxa=range(3)
    pool=possible(taxa)
    count=0
    for t in range(1,6):
        for _ in range(20):
            rows=[rng.choice(pool) for i in range(t)]
            count+=examine(taxa,rows)
    taxa=range(4)
    base=mandatory(taxa)
    marked=[pair([a],[3]) for a in range(3)]
    rows=[base|{q} for q in marked]
    con=Consensus(taxa,rows)
    assert con.edges=={frozenset(marked)} and con.loose()==base
    count+=examine(taxa,rows)
    for g in subsets(combinations(range(4),2)):
        realization(4,g)
    print(len(pool),'compatible systems on three taxa;',count,'closed feasible subsets in 101 profiles;')
    print('all 64 graphs on four vertices pass the three-tree reduction')
