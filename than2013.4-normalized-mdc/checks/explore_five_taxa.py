#!/usr/bin/env python3
"""Exact exploratory five-taxon obstruction; this file is not a Lean certificate.

Run from any directory with Python 3. Only the standard library is required.
The neighboring verify.py supplies independently enumerated tree/cost routines.
"""
import importlib.util
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations, product
from functools import lru_cache
import json
from pathlib import Path
spec=importlib.util.spec_from_file_location('mdc_verify', Path(__file__).with_name('verify.py'))
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
T=m.topologies(tuple(range(5)))
D={g:max(m.dc(g,s) for s in T) for g in T}
M={s:Q(sum(m.dc(g,s) for g in T),len(T)) for s in T}

def statecanon(state): return tuple(sorted(state,key=str))
def branch_coefficient(k,j,r):
    rates=[Q((k-i)*(k-i-1),2) for i in range(j+1)]
    result=Q(0)
    for i,lam in enumerate(rates):
        denominator=Q(1)
        for h,other in enumerate(rates):
            if h!=i: denominator*=other-lam
        result += r**int(lam)/denominator
    return result

@lru_cache(None)
def branch(state,r):
    k=len(state); paths={statecanon(state):1}; out=defaultdict(Q)
    for j in range(k):
        coefficient=branch_coefficient(k,j,r)
        assert coefficient>=0
        for s,multiplicity in paths.items(): out[s]+=coefficient*multiplicity
        nxt=defaultdict(int)
        for s,multiplicity in paths.items():
            for i,h in combinations(range(len(s)),2):
                q=statecanon(tuple(v for n,v in enumerate(s) if n not in (i,h))+(m.node(s[i],s[h]),))
                nxt[q]+=multiplicity
        paths=nxt
    assert sum(out.values())==1
    return dict(out)

@lru_cache(None)
def below(t,r):
    if isinstance(t,int): return {(t,):Q(1)}
    out=defaultdict(Q)
    for (left,p),(right,q) in product(below(t[0],r).items(),below(t[1],r).items()):
        for state,w in branch(statecanon(left+right),r).items(): out[state]+=p*q*w
    return dict(out)

@lru_cache(None)
def species_law(t,r):
    out=defaultdict(Q)
    for (left,p),(right,q) in product(below(t[0],r).items(),below(t[1],r).items()):
        for gene,w in m.root_law(statecanon(left+right)).items(): out[gene]+=p*q*w
    assert set(out)==set(T) and sum(out.values())==1 and min(out.values())>0
    return dict(out)

def score(law,s): return sum(p*Q(m.dc(g,s),D[g])/M[s] for g,p in law.items())

if __name__=='__main__':
    truth=m.node(m.node(m.node(3,4),2),m.node(0,1))
    result={'criterion':'dc(g,s)/(gene_diameter(g)*uniform_gene_mean_cost(s))','truth':truth,'experiments':[]}
    for r in (Q(9,10),Q(99,100),Q(999,1000),Q(9999,10000)):
        law=species_law(truth,r)
        scores={s:score(law,s) for s in T}
        best=min(T,key=scores.get)
        row={'branch_survival':str(r),'true_score':str(scores[truth]),'best_candidate':best,'best_score':str(scores[best]),'true_minus_best':str(scores[truth]-scores[best])}
        result['experiments'].append(row)
        if r == Q(99,100):
            assert scores[truth]-scores[best] == Q(10609699577,8000000000000)
    star = m.root_law(tuple(range(5)))
    star_groups = defaultdict(list)
    for candidate in T:
        star_groups[score(star, candidate)].append(candidate)
    result['star_shape_scores'] = [
        {'expected_score': str(value), 'topology_count': len(candidates),
         'representative': candidates[0], 'candidate_uniform_mean': str(M[candidates[0]])}
        for value, candidates in sorted(star_groups.items())]
    assert set(star_groups) == {Q(161,900), Q(637,3540), Q(521,2880)}
    assert sum(d == 6 for d in D.values()) == 60
    assert sum(d == 5 for d in D.values()) == 45
    result['status'] = 'exact rational computation passed; five-taxon MSC bridge and inequality are not Lean-verified'
    print(json.dumps(result,indent=2))
