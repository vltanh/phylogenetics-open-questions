#!/usr/bin/env python3
"""Independent exact checks; these do not replace the analytic proof."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json
from pathlib import Path
import random
from classify import analyze, cubic, objective, sqrt_bounds


def transition(f,x,y):
    return (1+f*x*y)/2


def pruning(edges,pattern):
    a,b,c,d,e=edges
    x1,x2,x3,x4=pattern
    return sum(F(1,2)*transition(a,h,x1)*transition(b,h,x2)*
               transition(e,h,k)*transition(c,k,x3)*transition(d,k,x4)
               for h,k in product((-1,1),repeat=2))


def moments(edges):
    a,b,c,d,e=edges
    return (a*b,c*d,a*c*e,b*d*e,a*d*e,b*c*e,a*b*c*d)


def fourier(q,pattern):
    a,b,c,d=pattern
    chars=(a*b,c*d,a*c,b*d,a*d,b*c,a*b*c*d)
    return (1+sum(x*y for x,y in zip(q,chars)))/16


def loss(x,y,z,D,edges):
    target=(x,x,y,y,z,z,D)
    return sum((a-b)**2 for a,b in zip(moments(edges),target))


def verify():
    counts={}
    patterns=list(product((-1,1),repeat=4))
    fixtures=[
        (F(1,4),F(1,3),F(1,2)),
        (F(1,2),F(1,2),F(1,3)),
        (F(4,5),F(2,5),F(1,2)),
        (F(3,4),F(1,2),F(3,4)),
        (F(4,5),F(2,5),F(4,5)),  # exact topology tie
        (F(4,5),F(2,5),F(124587,128000)),
    ]
    nlaw=nparseval=0
    for r,s,u in fixtures:
        A,B,C=r*s,u*(r*r+s*s)/2,u*r*s
        q=(A,A,B,B,C,C,A*A)
        probabilities=[]
        for pat in patterns:
            direct=(pruning((r,s,r,s,u),pat)+pruning((s,r,s,r,u),pat))/2
            assert direct==fourier(q,pat)
            assert direct>0
            probabilities.append(direct)
            nlaw+=1
        assert sum(probabilities)==1
        for edges in [(F(1,3),F(1,2),F(2,3),F(3,4),F(1,5)),
                      (F(0),F(1),F(1,2),F(1,3),F(1)),(F(1),)*5]:
            Lsite=sum((pruning(edges,pat)-p)**2 for pat,p in zip(patterns,probabilities))
            assert 16*Lsite==loss(A,B,C,A*A,edges)
            nparseval+=1
    counts["literal_hidden_state_pattern_equalities"]=nlaw
    counts["exact_parseval_checks"]=nparseval

    # Full asymmetric candidate trees, including zero and unit fidelities.
    grid=(F(0),F(1,3),F(2,3),F(1))
    candidates=list(product(grid,repeat=5))
    global_checks=0
    for r,s,u in fixtures:
        A,B,C=r*s,u*(r*r+s*s)/2,u*r*s
        if B<=A:
            x,y,z,v,w=A,B,C,A,(B+C)/2
        else:
            x,y,z,v,w=B,A,C,F(3,8),(A+C)/2
            assert cubic(A*A,v)==B
        W=objective(x,y,z,A*A,v,w)
        assert W<C*C/2
        for edges in candidates:
            assert loss(x,y,z,A*A,edges)>=W
            if x>y:
                assert loss(y,x,z,A*A,edges)>W
            assert loss(z,x,y,A*A,edges)>W
            global_checks+=3
    counts["exact_full_candidate_comparisons"]=global_checks

    # Algebraic square identities and actual simultaneous symmetrization.
    rng=random.Random(200702)
    pair_checks=identity_checks=gap_checks=0
    for _ in range(1000):
        p,q,w,x=(F(rng.randrange(1,30),30) for _ in range(4))
        # Choose p and q as rational squares so sqrt(pq) is exact.
        p0,q0,ww=p*p,q*q,p*q
        L=(p0-x)**2+(q0-x)**2
        assert L-2*(ww-x)**2==(p0+q0-2*ww)*(p0+q0+2*ww-2*x)
        if L<x*x/2:
            assert x<2*ww and 2*(ww-x)**2<=L
        pair_checks+=1
        D,v,a,b,y,z=(F(rng.randrange(0,20),20) for _ in range(6))
        x=cubic(D,v); w=(y+z)/2
        lhs=objective(x,y,z,D,a,b)-objective(x,y,z,D,v,w)
        rhs=(a-v)**2*(a*a+2*a*v+3*v*v+2-2*D)+4*(b-w)**2
        assert lhs==rhs
        identity_checks+=1
        if a>=b and v>w and x>y:
            k=2*(1-D)
            g=min(2*(x-y)*(v-w),k*(v-w)**2/(k+4))
            assert objective(y,x,z,D,a,b)>=objective(x,y,z,D,v,w)+g
            gap_checks+=1
    counts["pair_symmetrization_checks"]=pair_checks
    counts["completed_square_identities"]=identity_checks
    counts["positive_uniform_gap_checks"]=gap_checks

    # Exact witness and robustness against every asymmetric grid candidate.
    r,s,u,v=F(4,5),F(2,5),F(124587,128000),F(3,8)
    A,B,C=r*s,u*(r*r+s*s)/2,u*r*s
    D,w=A*A,(A+C)/2
    W=objective(B,A,C,D,v,w)
    assert W==F(2489475577,1280000000000)
    k=2*(1-D)
    g=min(2*(B-A)*(v-w),k*(v-w)**2/(k+4))
    assert g==F(1261123831209,1159040000000000)
    bound=min(C*C/2,W+g)
    for edges in candidates:
        assert loss(A,B,C,D,edges)>=bound
        assert loss(C,B,A,D,edges)>=bound
    assert W<F(9,200)**2 and bound>F(11,200)**2
    # Full site distance bounds 9/800 and 11/800 leave radius 1/1000.
    assert F(9,800)+2*F(1,1000)<F(11,800)
    counts["global_robustness_candidate_checks"]=2*len(candidates)

    # Independent rational arithmetic checks of the user-facing classifier.
    cli_checks=0
    for r,s,u in fixtures+[(F(4,5),F(1,5),F(1,3)),(F(9,10),F(1,20),F(9,10))]:
        ans=analyze(r,s,u,64)
        A,B,C=r*s,u*(r*r+s*s)/2,u*r*s
        lo,hi=map(F,ans["within_moment_bracket"])
        target=max(A,B)
        assert cubic(A*A,lo)<=target<=cubic(A*A,hi)
        if r*r+s*s<3*r*s:
            assert ans["status"]=="certified"
        if ans["status"]=="certified":
            assert ans["nearest_topologies"]==(
                ["12|34"] if A>B else ["13|24"] if B>A else ["12|34","13|24"])
            wl,wh=map(F,ans["minimum_squared_site_distance_bracket"])
            assert 0<=wl<=wh<C*C/32
        cli_checks+=1
    example=analyze(F(4,5),F(2,5),F(124587,128000),80)
    assert F(example["strict_site_euclidean_noise_radius"])>F(1,1000)
    counts["classifier_and_root_bracket_checks"]=cli_checks
    counts["exact_example_noise_radius_lower_bound"]="1/1000"
    return counts


if __name__=="__main__":
    result=verify()
    print(json.dumps(result,indent=2))
