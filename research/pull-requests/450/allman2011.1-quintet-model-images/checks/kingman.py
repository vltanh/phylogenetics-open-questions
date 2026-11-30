"""Independent finite Kingman merger-history oracle; no forward formula calls."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from model import SHAPES,TOPOLOGIES,canonical

def rate(k):return k*(k-1)//2

@lru_cache(None)
def mask(t):return 1<<t if isinstance(t,int) else mask(t[0])|mask(t[1])

@lru_cache(None)
def mergers(forest):
    out=[]
    for i,j in combinations(range(len(forest)),2):
        t=canonical((forest[i],forest[j]))
        out.append(tuple(sorted((t,)+tuple(v for k,v in enumerate(forest) if k not in (i,j)),key=repr)))
    return tuple(out)

@lru_cache(None)
def sequence_weight(k,r,q):
    answer=F(0)
    rates=[rate(k-i) for i in range(r+1)]
    for i,a in enumerate(rates):
        den=1
        for j,b in enumerate(rates):
            if j!=i:den*=b-a
        answer+=q**a/den
    return answer

@lru_cache(None)
def evolve(forest,q):
    states={forest:1};out=defaultdict(F);k=len(forest)
    for r in range(k):
        coefficient=sequence_weight(k,r,q)
        assert coefficient>=0
        if coefficient:
            for state,multiplicity in states.items():out[state]+=multiplicity*coefficient
        new=defaultdict(int)
        for state,multiplicity in states.items():
            for nxt in mergers(state):new[nxt]+=multiplicity
        states=new
    assert sum(out.values())==1
    return tuple(out.items())

def internal_masks(t):
    if isinstance(t,int):return ()
    return (mask(t),)+internal_masks(t[0])+internal_masks(t[1])

def unrooted(t):
    pairs=set()
    for m in internal_masks(t):
        if m.bit_count()==2:pairs.add(m)
        elif m.bit_count()==3:pairs.add(31^m)
    assert len(pairs)==2
    return tuple(sorted(pairs))

def gene_law(shape,x,y,z):
    tree=SHAPES[shape];x,y,z=map(F,(x,y,z))
    edge=({'balanced':{3:x,7:y,24:z},'caterpillar':{3:x,7:y,15:z},
           'pseudo':{3:x,24:y,27:z}}[shape])
    def visit(t):
        if isinstance(t,int):return {(t,):F(1)}
        out=defaultdict(F)
        for left,pl in visit(t[0]).items():
          for right,pr in visit(t[1]).items():
            forest=tuple(sorted(left+right,key=repr))
            for state,p in evolve(forest,edge.get(mask(t),F(0))):out[state]+=pl*pr*p
        return out
    gene=visit(tree);out=defaultdict(F)
    assert all(len(state)==1 for state in gene)
    for state,p in gene.items():out[unrooted(state[0])]+=p
    assert sum(out.values())==1
    return tuple(out[p] for p in TOPOLOGIES)
