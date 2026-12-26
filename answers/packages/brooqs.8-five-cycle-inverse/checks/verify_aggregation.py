#!/usr/bin/env python3
"""Finite independent four-quartet cancellation-case verification."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import json

def quartet_probability(q,a,b,rank,edge):
    order=sorted(q,key=rank.__getitem__)
    t=Q(1)
    for k in range(rank[order[1]],rank[order[2]]):t*=edge[k]
    major={frozenset(order[:2]),frozenset(order[2:])}
    return 1-2*t/3 if frozenset((a,b)) in major else t/3

def check(d,edges,which):
    order=list(range(d)) if which=="left" else list(range(1,d))+[0]
    rank={leaf:k for k,leaf in enumerate(order)}
    edge=[Q(1)]+list(edges) if which=="left" else list(edges)+[Q(1)]
    total=0
    for i in range(1,d-3):
        for j in range(i+2,d-1):
            focal={i,i+1,j,j+1}
            P=Q(1)
            for k in range(rank[i+1],rank[j]):P*=edge[k]
            zi=edge[rank[i]];zj=edge[rank[j]]
            expected=P*(1-zi)*(1-zj)/3
            groups={}
            for quartet in combinations(range(d),4):
                delta=Q(0)
                for a,b,sign in ((i,j+1,1),(i+1,j,1),(i,j,-1),(i+1,j+1,-1)):
                    if a in quartet and b in quartet:
                        delta+=sign*quartet_probability(quartet,a,b,rank,edge)
                extra=tuple(k for k in quartet if k not in focal)
                groups[extra]=groups.get(extra,Q(0))+delta
            for extra,value in groups.items():
                straddle=len(extra)==2 and any(
                    rank[a]<rank[i] and rank[b]>rank[j+1]
                    for a,b in ((extra[0],extra[1]),(extra[1],extra[0]))
                )
                assert value == (expected if straddle else 0),(d,which,i,j,extra)
                total+=1
            left=sum(rank[k]<rank[i] for k in range(d))
            right=sum(rank[k]>rank[j+1] for k in range(d))
            assert sum(groups.values(),Q(0))==left*right*expected
    for b in range(1,d-2):
        focal = {order[i] for i in (0,b,b+1,d-1)}
        groups = {}
        for quartet in combinations(range(d),4):
            delta = Q(0)
            for i,j,sign in ((0,b,1),(b+1,d-1,1),(0,b+1,-1),(b,d-1,-1)):
                if order[i] in quartet and order[j] in quartet:
                    delta += sign*quartet_probability(quartet,order[i],order[j],rank,edge)
            extra = tuple(sorted(rank[k] for k in quartet if k not in focal))
            if len(extra) <= 2:
                groups[extra] = groups.get(extra,Q(0))+delta
        def V(t):
            pr = Q(1)
            for z in (edge[t:b] if t < b else edge[b+1:t]):
                pr *= z
            return pr
        for extra,value in groups.items():
            if len(extra) == 2:
                x,y = extra
                factor = (2*V(y) if y<b else 2*V(x) if b+1<x else V(x)+V(y))/3
            elif extra:
                factor = 1+V(extra[0])
            else:
                factor = 2
            assert value == (1-edge[b])*factor,(d,which,b,extra)
            total += 1
        assert sum(groups.values(),Q(0)) >= 2*(1-edge[b])
    return total

rng=Random(317);count=0
for d in range(5,13):
    for z in range(4):
        edges=[rng.choice((Q(1,3),Q(1,2),Q(3,5),Q(3,4))) for _ in range(d-2)]
        for parent in ("left","right"):
            count+=check(d,edges,parent)
print(json.dumps({"status":"PASS","quartet_partition_groups":count,
  "checked_models":"both displayed parents, interior and wrapping contrasts"},indent=2))
