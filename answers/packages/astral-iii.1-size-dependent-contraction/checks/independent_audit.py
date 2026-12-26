"""Literal unrooted split scores and exact Kingman histories; no probability table input."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
import json
from pathlib import Path

def canon(t):
    if isinstance(t,int): return t
    return tuple(sorted((canon(x) for x in t), key=repr))

def clusters(t):
    if isinstance(t,int): return 1<<t, []
    parts=[clusters(x) for x in t]
    mask=0
    for x,_ in parts: mask|=x
    return mask,[mask]+[c for _,cs in parts for c in cs]

def splits(t):
    U,cs=clusters(t)
    return frozenset(min(c,U^c) for c in cs if 2<=c.bit_count()<=4)

def quartet_calls(t, keep=(2,3)):
    ss=[s for s in splits(t) if min(s.bit_count(),6-s.bit_count()) in keep]
    ans={}
    for q in combinations(range(6),4):
        Q=sum(1<<x for x in q)
        for s in ss:
            A=s&Q;B=Q^A
            if A.bit_count()==2:
                ans[q]=min(A,B)
    return ans

def score(candidate,gene,keep):
    C=quartet_calls(candidate); G=quartet_calls(gene,keep)
    return sum(C[q]==r for q,r in G.items())

@lru_cache(None)
def root_law(lineages):
    if len(lineages)==1: return ((lineages[0],F(1)),)
    out=defaultdict(F)
    pairs=list(combinations(range(len(lineages)),2))
    for i,j in pairs:
        ls=[x for k,x in enumerate(lineages) if k not in (i,j)]
        ls.append(canon((lineages[i],lineages[j])))
        state=tuple(sorted(ls,key=repr))
        for t,p in root_law(state): out[t]+=p/len(pairs)
    return tuple(out.items())

def conditional_law(pair1,pair2,z=F(1,2)):
    out=defaultdict(F)
    for first in [False,True]:
      for second in [False,True]:
        prior=(1-z if first else z)*(1-z if second else z)
        ls=[]
        for merged,pair in [(first,pair1),(second,pair2)]:
            ls.extend([canon(pair)] if merged else list(pair))
        for t,p in root_law(tuple(sorted(ls,key=repr))): out[t]+=prior*p
    assert sum(out.values())==1
    return out

models=[
  ('three_vs_two',((0,1),((2,3),(4,5))),((0,(2,3)),(1,(4,5))),
      (0,1),((2,3),(4,5))),
  ('two_vs_three',(((0,1),2),(3,(4,5))),((2,3),((0,1),(4,5))),
      ((0,1),2),(3,(4,5)))
]
report={}
for name,S,R,A,B in models:
    law=conditional_law(A,B)
    keep=(3,) if name=='three_vs_two' else (2,)
    rows=[];gain=F()
    for t,prob in sorted(law.items(),key=lambda x:repr(x[0])):
        s=score(S,t,keep);r=score(R,t,keep)
        gain+=prob*(r-s)
        rows.append({'gene':repr(t),'p':str(prob),'true_score':s,'rival_score':r})
    assert gain==F(1,3)
    diff=sum(quartet_calls(S)[q]!=quartet_calls(R)[q] for q in quartet_calls(S))
    assert diff==4
    # Each random-edge expectation is linear in its size-dependent marginal;
    # every differing quartet has exactly one defining internal gene split.
    for t in law:
        for q in quartet_calls(S):
            if quartet_calls(S)[q]==quartet_calls(R)[q]:continue
            Q=sum(1<<x for x in q)
            assert sum((Q&s).bit_count()==2 for s in splits(t))==1
    report[name]={'gain':str(gain),'differing_quartets':diff,'rooted_gene_count':len(law),'rows':rows}
for m,M in [(F(0),F(1)),(F(1,4),F(3,4)),(F(9,10),F(1)),(F(0),F(1,100))]:
    u=(M+5*m)/(2*(M+2*m));delta=M-m;eps=delta/1000
    gain=4*((M+2*m)*u/3-m)
    assert gain==2*delta/3
    bound=(1-eps)**2*gain-4*(2*eps-eps**2)
    assert 0<u<1 and bound>delta/2
Path(__file__).with_name('independent_report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:{s:v[s] for s in ['gain','differing_quartets','rooted_gene_count']} for k,v in report.items()},indent=2))
