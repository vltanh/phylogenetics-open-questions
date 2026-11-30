"""Independent exact finite-branch MSC and contraction audit.

No fixed gene-tree probability table is supplied. Population transitions use the
pure-death spectral formula and uniform unordered-pair merger histories.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import json
import importlib.util

HERE=Path(__file__).parent
spec=importlib.util.spec_from_file_location('audit',HERE/'independent_audit.py')
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
canon,root_law,score,models=audit.canon,audit.root_law,audit.score,audit.models

@lru_cache(None)
def lineage_probability(k,l,x):
    rates={i:i*(i-1)//2 for i in range(l,k+1)}
    out=F()
    prod=1
    for i in range(l+1,k+1):prod*=rates[i]
    for j in range(l,k+1):
        den=1
        for h in range(l,k+1):
            if h!=j:den*=rates[h]-rates[j]
        out+=x**rates[j]/den
    return prod*out

@lru_cache(None)
def exact_mergers(forest,remaining):
    if len(forest)==remaining:return ((forest,F(1)),)
    out=defaultdict(F)
    pairs=list(combinations(range(len(forest)),2))
    for i,j in pairs:
        fs=[t for k,t in enumerate(forest) if k not in(i,j)]
        fs.append(canon((forest[i],forest[j])))
        fs=tuple(sorted(fs,key=repr))
        for result,p in exact_mergers(fs,remaining):out[result]+=p/len(pairs)
    return tuple(out.items())

@lru_cache(None)
def population(forest,x):
    out=defaultdict(F)
    k=len(forest)
    for l in range(1,k+1):
        time_p=lineage_probability(k,l,x)
        assert time_p>=0
        for state,p in exact_mergers(forest,l):out[state]+=time_p*p
    assert sum(out.values())==1
    return tuple(out.items())

def product_laws(a,b):
    out=defaultdict(F)
    for x,px in a:
      for y,py in b:
        fs=tuple(sorted(x+y,key=repr));out[fs]+=px*py
    return tuple(out.items())

def extend(law,x):
    out=defaultdict(F)
    for fs,p in law:
      for gs,q in population(fs,x):out[gs]+=p*q
    return tuple(out.items())

def full_msc(species,epsilon=F(1,1000),z=F(1,2),w=F(1,2)):
    # Same six-label representation as the Lean model, protected C={2,3},D={4,5}.
    C=population((2,3),epsilon);D=population((4,5),epsilon)
    if species==0:
        left=population((0,1),z)
        right=extend(product_laws(C,D),w)
    else:
        left=extend(product_laws((((0,),F(1)),),C),z)
        right=extend(product_laws((((1,),F(1)),),D),w)
    out=defaultdict(F)
    for forest,p in product_laws(left,right):
      for tree,q in root_law(forest):out[tree]+=p*q
    assert sum(out.values())==1 and all(p>0 for p in out.values())
    return out

T0=((0,1),((2,3),(4,5)))
T1=((0,(2,3)),(1,(4,5)))
T2=((0,(4,5)),(1,(2,3)))
# Every physical-edge retention subset. Source calls are computed from literal
# splits, independently of the coefficient formula used in the Lean algebra.
def calls_from_splits(ss):
    out={}
    for q in combinations(range(6),4):
        Q=sum(1<<x for x in q)
        for s in ss:
            A=s&Q
            if A.bit_count()==2:out[q]=min(A,Q^A)
    return out
C0=audit.quartet_calls(T0);C1=audit.quartet_calls(T1)
mask_cases=0
for j,T in enumerate([T0,T1,T2]):
    edges=sorted(audit.splits(T))
    central=next(s for s in edges if s not in (12,15))
    for mask in range(8):
        kept=[s for i,s in enumerate(edges) if mask&(1<<i)]
        cs=calls_from_splits(kept)
        s0=sum(C0[q]==r for q,r in cs.items())
        s1=sum(C1[q]==r for q,r in cs.items())
        wanted=(-4 if j==0 else 4 if j==1 else 0)*(central in kept)
        assert s1-s0==wanted
        mask_cases+=1

report={'retention_mask_cases':mask_cases,'finite_MSC':{}}
for s,keep in [(0,(3,)),(1,(2,))]:
    law=full_msc(s)
    true,rival=(T0,T1) if s==0 else(T1,T0)
    gain=sum(p*(score(rival,t,keep)-score(true,t,keep)) for t,p in law.items())
    lower=F(999,1000)**2/F(3)-15*(2*F(1,1000)-F(1,1000)**2)
    assert gain>lower>F(3,10)
    report['finite_MSC'][str(s)]={'rooted_gene_trees':len(law),'mass':str(sum(law.values())),
       'gain':str(gain),'gain_decimal':float(gain),'proved_lower_bound':str(lower)}
# Only these algebra checks complement the general symbolic proof; no random sweep.
for m,M in [(F(0),F(1)),(F(1,4),F(3,4)),(F(9,10),F(1)),(F(0),F(1,100))]:
    u=(M+5*m)/(2*(M+2*m));delta=M-m;epsilon=delta/1000
    z=(1+u)/2;w=2*u/(1+u)
    assert 0<z<1 and 0<w<1 and z*w==u
    d=4*((M+2*m)*u/3-m)
    assert d==2*delta/3
    lower=(1-epsilon)**2*d-15*(2*epsilon-epsilon**2)
    assert lower>delta/2
(HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
