#!/usr/bin/env python3
"""Independent exact checks; no Lean invocation and no floating-point assertions."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import json
import random

ROOT = Path(__file__).resolve().parents[1]
RNG = random.Random(20261129)

def osc(v):
    return max(v.values()) - min(v.values())

def edge(a,b):
    assert a != b
    return tuple(sorted((a,b)))

def distance(v,u):
    return osc({e:v[e]-u[e] for e in v})

def comb(n,t):
    r,a,b=t
    h={x:Q(2) if x==r else Q(1) if x in (a,b) else 1+Q(x+1,n+1) for x in range(n)}
    u={e:max(h[e[0]],h[e[1]]) for e in combinations(range(n),2)}
    assert h[r]==2 and h[a]==h[b]==1
    interior=[h[x] for x in range(n) if x not in t]
    assert len(set(interior))==len(interior) and all(1<x<2 for x in interior)
    for x,y,z in combinations(range(n),3):
        values=sorted([u[edge(x,y)],u[edge(x,z)],u[edge(y,z)]])
        assert values[1]==values[2]
    assert min(u.values())==1 and max(u.values())==2
    assert u[edge(a,b)]==1 and all(u[edge(r,x)]==2 for x in range(n) if x!=r)
    return u

def support_checks(n,v,triples):
    m={r:min(v[edge(r,x)] for x in range(n) if x!=r) for r in range(n)}
    terms={t:v[edge(t[1],t[2])]-m[t[0]] for t in triples}
    D=sum(terms.values(),Q())
    S=Q()
    cyclic=Q()
    for r,a,b in triples:
        vals=[v[edge(r,a)],v[edge(r,b)],v[edge(a,b)]]
        ran=max(vals)-min(vals)
        bracket=sum(vals)-m[r]-m[a]-m[b]
        assert 0<=ran<=bracket
        S+=ran
        cyclic+=bracket
    assert cyclic==3*D and osc(v)<=2*S and osc(v)/6<=D
    assert all(abs(s)<=osc(v) for s in terms.values())
    return terms

def actual_gap(n,v,triples,U,w):
    s=support_checks(n,v,triples)
    R={t:osc(U[t]) for t in triples}
    E=sum((abs(2*w[t]*R[t]-2) for t in triples),Q())
    F0=sum((w[t]*R[t]**2 for t in triples),Q())
    F=Q()
    for t in triples:
        r,a,b=t
        u=U[t]
        lo=min(u.values()); hi=max(u.values())
        assert u[edge(a,b)]==lo and all(u[edge(r,x)]==hi for x in range(n) if x!=r)
        d=distance(v,u)
        assert d>=R[t]+s[t]
        assert w[t]*(d*d-R[t]*R[t])>=2*w[t]*R[t]*s[t]
        F+=w[t]*d*d
    margin=Q(1,3)-E
    assert F>=F0+margin*osc(v)
    if margin>0:
        assert F>=F0 and (osc(v)==0 or F>F0)
        assert osc(v)<=(F-F0)/margin
    return E

def main():
    report={"status":"passed","arithmetic":"exact rational","construction_trees":0,
            "exhaustive_arrays":0,"random_arrays":0,"perturbed_families":0,
            "actual_objectives":0,"negative_controls":[],"lean_compiled":False}
    examples=[]
    for n in range(3,8):
        triples=list(permutations(range(n),3))
        edges=list(combinations(range(n),2))
        U={t:comb(n,t) for t in triples}
        report["construction_trees"]+=len(U)
        w={t:Q(1) for t in triples}
        if n<=4:
            vectors=({e:Q(x) for e,x in zip(edges,vals)} for vals in product((-1,0,1),repeat=len(edges)))
            for v in vectors:
                assert actual_gap(n,v,triples,U,w)==0
                report["exhaustive_arrays"]+=1
                report["actual_objectives"]+=1
        for _ in range(35):
            v={e:Q(RNG.randint(-20,20),RNG.randint(1,7)) for e in edges}
            actual_gap(n,v,triples,U,w)
            report["random_arrays"]+=1
            report["actual_objectives"]+=1
        # Independent range/translation/weight changes and interior-height variation.
        # The ranges and weights are close enough to make the explicit margin positive.
        for rep in range(8):
            den=10000*len(triples)
            wp={t:1+Q(RNG.randint(-4,4),den) for t in triples}
            Up={}
            for t in triples:
                r,a,b=t
                scale=1+Q(RNG.randint(-4,4),den)
                shift=Q(RNG.randint(-4,4),den)
                heights={x:Q(2) if x==r else Q(1) if x in (a,b)
                         else 1+Q(x+1,n+1)+Q(RNG.randint(-2,2),den) for x in range(n)}
                Up[t]={e:scale*max(heights[e[0]],heights[e[1]])+shift for e in edges}
            v={e:Q(RNG.randint(-20,20),RNG.randint(1,7)) for e in edges}
            E=actual_gap(n,v,triples,Up,wp)
            assert E<Q(1,3)
            report["perturbed_families"]+=1
            report["actual_objectives"]+=1
            if rep==0:
                examples.append({"taxa":n,"observations":len(triples),"coefficient_error":str(E),
                                 "certified_margin":str(Q(1,3)-E)})
    # Only one supported observation cannot force the star, even with the same extrema.
    n=3; t=(0,1,2); u=comb(n,t); zero={e:Q() for e in u}
    assert distance(u,u)**2<distance(zero,u)**2
    report["negative_controls"].append("Dropping the full ordered-triple design can destroy star optimality.")
    # Allowing a large coefficient error is outside the sufficient certificate.
    triples=list(permutations(range(3),3)); U={t:comb(3,t) for t in triples}
    w={t:Q(100) if t==(0,1,2) else Q(1) for t in triples}
    F=lambda v:sum(w[t]*distance(v,U[t])**2 for t in triples)
    assert F(U[(0,1,2)])<F(zero)
    report["negative_controls"].append("A strongly overweighted sample moves the mean; E<1/3 is substantive.")
    report["perturbation_examples"]=examples
    report["scope"]="Finite checks of the stated inequalities; not a universal or novelty proof."
    (ROOT/'checks/results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
