#!/usr/bin/env python3
"""Independent exact combinatorial/probability checks plus direct SVD checks.

No Lean tool is called. Exhaustive checks use rational arithmetic except the
separately labeled NumPy SVD cross-check of actual flattening matrices.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import numpy as np

from diagnose import diagnose

ROOT = Path(__file__).resolve().parents[1]


def jc(t, a, b):
    return (1 + 3*t)/4 if a == b else (1-t)/4


def matrix(patterns, weights, side):
    side = set(side)
    other = [j for j in range(len(patterns[0])) if j not in side]
    side = sorted(side)
    rows = [tuple(p[j] for j in side) for p in patterns]
    cols = [tuple(p[j] for j in other) for p in patterns]
    rmap = {r:i for i,r in enumerate(sorted(set(rows)))}
    cmap = {c:i for i,c in enumerate(sorted(set(cols)))}
    mat = [[F(0) for _ in cmap] for _ in rmap]
    for r,c,w in zip(rows,cols,weights):
        mat[rmap[r]][cmap[c]] += w
    return mat, rows, cols


def gram_entries(mat):
    return [[sum((a*b for a,b in zip(x,y)),F()) for y in mat] for x in mat]


def gf4mul(a,b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return z


def code_example():
    ans = []
    for a,b in product(range(4),repeat=2):
        ans.append(''.join('ACGT'[v] for v in [a,b,a^b,a^gf4mul(2,b),a^gf4mul(3,b),0]))
    return ans


def run():
    counters = Counter()
    # The characterization of the collision certificate is checked in both
    # directions, against all restrictions of each specified cardinality.
    for n in range(2,5):
        words = list(product(range(2),repeat=n))
        for r in range(1,min(4,len(words))+1):
            for ix in combinations(range(len(words)),r):
                data = [words[i] for i in ix]
                max_agree = max((sum(a==b for a,b in zip(x,y))
                                 for x,y in combinations(data,2)),default=-1)
                for b in range(1,n//2+1):
                    sides = list(combinations(range(n),b))
                    all_injective = all(len({tuple(p[j] for j in s) for p in data})==r
                                         for s in sides)
                    assert all_injective == (max_agree < b)
                    counters['exhaustive_certificate_equivalences'] += 1
                    if max_agree < b:
                        weights = [F(i+1, r+1) for i in range(r)]
                        for size in range(b,n-b+1):
                            for s in combinations(range(n),size):
                                mat, rows, cols = matrix(data,weights,s)
                                assert len(set(rows))==r and len(set(cols))==r
                                G = gram_entries(mat)
                                assert all(G[i][j]==0 for i in range(r) for j in range(r) if i!=j)
                                assert sorted(G[i][i] for i in range(r))==sorted(w*w for w in weights)
                                counters['exact_empirical_gram_checks'] += 1
    # A nontrivial rank-four example: 16 columns, 6 taxa, 10 balanced splits.
    words = code_example()
    for weights in ([F(1)]*16, [F(i+1) for i in range(16)],
                    [F((i*7)%5) for i in range(16)]):
        expected = 1-sum(sorted((w*w for w in weights),reverse=True)[:4])/sum(w*w for w in weights)
        for s in combinations(range(6),3):
            mat,_,_ = matrix(words,weights,s)
            singular = np.linalg.svd(np.asarray(mat,dtype=float),compute_uv=False)
            actual = 1-float(np.dot(singular[:4],singular[:4])/np.dot(singular,singular))
            assert abs(actual-float(expected)) < 1e-12
            counters['direct_nontrivial_svd_checks'] += 1
    assert diagnose(words)['common_squared_score']=='3/4'
    # All actual JC transition rows, compositions and collision moments.
    values = [F(0),F(1,5),F(1,3),F(1,2),F(1)]
    for t in values:
        for a in range(4):
            assert all(jc(t,a,x)>=0 for x in range(4))
            assert sum(jc(t,a,x) for x in range(4))==1
            for b in range(4):
                collision = sum(jc(t,a,x)*jc(t,b,x) for x in range(4))
                assert collision==((1+3*t*t)/4 if a==b else (1-t*t)/4)
                for z in [F(1),F(3,2),F(2),F(5)]:
                    raw=sum(jc(t,a,x)*jc(t,b,y)*(z if x==y else 1)
                            for x,y in product(range(4),repeat=2))
                    assert raw==1+(z-1)*collision
                    assert raw<=1+(z-1)*(1+3*t*t)/4
                    counters['exact_jc_leaf_moments']+=1
                for u in values:
                    assert sum(jc(t,a,x)*jc(u,x,b) for x in range(4))==jc(t*u,a,b)
                    counters['exact_jc_compositions']+=1
    # Direct enumeration of two-site tip states, conditional on real DNA
    # ancestor states. This is independent of the moment-product calculation.
    for n in range(1,4):
        t=F(1,3)
        for equalities in product([False,True],repeat=n):
            parents=[(0,0 if e else 1) for e in equalities]
            moment=F(); total=F(); tail=[F() for _ in range(n+1)]
            for out in product(list(product(range(4),repeat=2)),repeat=n):
                mass=F(1)
                agree=0
                for (a,b),(x,y) in zip(parents,out):
                    mass*=jc(t,a,x)*jc(t,b,y)
                    agree+=x==y
                total+=mass
                moment+=mass*2**agree
                for b in range(n+1):
                    if agree>=b:
                        tail[b]+=mass
                counters['exact_conditional_tip_outcomes']+=1
            assert total==1
            cap=F(4,3)**n
            assert moment<=cap
            for b in range(n+1):
                assert tail[b]<=moment/(2**b)<=cap/(2**b)
                counters['exact_conditional_tail_checks']+=1
    # Actual stationary JC quartet distribution, summing its two internal DNA
    # states. Confirm finite pair tails from its independent site law directly.
    t,e=F(1,3),F(1,2)
    states=list(product(range(4),repeat=4))
    law=[]
    for x in states:
        law.append(sum(F(1,4)*jc(e,a,b)*jc(t,a,x[0])*jc(t,a,x[1])
                       *jc(t,b,x[2])*jc(t,b,x[3])
                       for a,b in product(range(4),repeat=2)))
    assert sum(law)==1 and all(v>0 for v in law)
    mgf=F(); tail=F()
    for x,px in zip(states,law):
        for y,py in zip(states,law):
            a=sum(s==t for s,t in zip(x,y))
            mgf+=px*py*2**a
            if a>=2:tail+=px*py
            counters['actual_tree_site_pair_checks']+=1
    assert mgf<=F(4,3)**4 and tail<=mgf/4<=F(8,9)**2
    # Positive binary-family path constants for every admissible length.
    for n in range(4,65):
        r=1-F(1,8*n)
        assert 0<r<1
        for k in range(n+1):
            assert r**k>=F(7,8)
            within=(1+3*F(1,9)*r**k)/4
            cross=(1+3*F(1,9)*F(1,2)*r**k)/4
            assert within>=F(31,96) and cross<=F(7,24)
            counters['exact_positive_binary_path_checks']+=1
    # Common-component decision bound including model-dependent extra mass
    # on the common output; brute force all small rational binary encoders.
    grid=[F(i,8) for i in range(9)]
    for d in grid:
        for a in grid:
            for g0 in grid:
                for g1 in grid:
                    if g0>=1-d and g1>=1-d:
                        best=(g0*a+(1-g0)+g1*(1-a)+(1-g1))/2
                        assert best<=d+(1-d)/2
                        counters['exact_decision_bound_checks']+=1
    result={
        'status':'passed',
        'lean_compilation':'not performed',
        'exact_checks':dict(counters),
        'actual_JC_quartet':{
            'two_site_moment_z2':str(mgf),
            'agreement_at_least_two_probability':str(tail),
            'bound':str(F(8,9)**2),
        },
        'code_example':diagnose(words),
        'caveat':'Numerical SVD checks supplement exact Gram certificates; no Lean kernel verification is claimed.',
    }
    (ROOT/'checks'/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
    (ROOT/'checks'/'example.json').write_text(json.dumps({'patterns':words,'minimum_side_size':3,'rank':4},indent=2)+'\n')
    (ROOT/'checks'/'example-result.json').write_text(json.dumps(diagnose(words),indent=2)+'\n')
    print(json.dumps({'status':'passed','checks':dict(counters)},indent=2))


if __name__=='__main__':
    run()
