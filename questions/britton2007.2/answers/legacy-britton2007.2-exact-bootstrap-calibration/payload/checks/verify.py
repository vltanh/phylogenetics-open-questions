#!/usr/bin/env python3
"""Independent exact checks; no Lean compiler is invoked."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import comb
import json
from calibrate import parameters, profiles, selector, uniform_max, exact_bootstrap, direct_bootstrap


def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for first in range(n+1):
            for tail in compositions(n-first,k-1):
                yield (first,)+tail


def raw(x,y,states):
    def ker(v,a,b):
        return (1+v)/2 if a==b else (1-v)/2
    a,b,c,d=states
    return sum(F(1,2)*ker(x,u,a)*ker(x,u,b)*ker(y,u,v)*ker(x,v,c)*ker(x,v,d)
               for u,v in product((0,1),repeat=2))


def recursive_bootstrap(counts):
    n=sum(counts)
    p=tuple(F(c,n) for c in counts)
    @lru_cache(None)
    def rec(remaining,i,j,k):
        if remaining==0:
            return uniform_max((i,j,k))[0]
        return p[0]*rec(remaining-1,i+1,j,k)+p[1]*rec(remaining-1,i,j+1,k)+p[2]*rec(remaining-1,i,j,k+1)
    return rec(n,0,0,0)


def run():
    counts={"raw_pattern_checks":0,"profile_selector_checks":0,
            "full_bootstrap_crosschecks":0,"informative_recursion_checks":0,
            "discrepancy_family_checks":0}
    models=[(F(1,3),F(2,3)),(F(1,2),F(1,2)),(F(9,10),F(1,2))]
    for x,y in models:
        a,b,h,s=parameters(x,y)
        probs=[raw(x,y,t) for t in product((0,1),repeat=4)]
        assert sum(probs)==1 and min(probs)>0
        for state,expected in [((0,0,0,0),a-h),((0,0,1,1),b+h),
                               ((0,1,0,1),b),((0,1,1,0),b),((0,0,0,1),s)]:
            complement=tuple(1-v for v in state)
            assert raw(x,y,state)+raw(x,y,complement)==expected
            counts["raw_pattern_checks"]+=1
        for n in range(1,8):
            for data in compositions(n,5):
                scores,shifts=profiles(data,x,y)
                assert uniform_max(scores)==selector(data,a,b)
                for t,z in enumerate(shifts):
                    c=data[0]; k=data[1+t]
                    D=a*k-b*c-(c+k)*z
                    assert 0<=z<=h
                    assert (z==0 and D<=0) or (z==h and D>=0) or D==0
                counts["profile_selector_checks"]+=1
        for n in range(1,5):
            for data in compositions(n,5):
                assert exact_bootstrap(data,x,y)==direct_bootstrap(data,x,y)
                counts["full_bootstrap_crosschecks"]+=1
    for n in range(1,9):
        for data in compositions(n,3):
            full=(0,)+data+(0,)
            expected=recursive_bootstrap(data)
            for x,y in models:
                assert exact_bootstrap(full,x,y)[0]==expected
            counts["informative_recursion_checks"]+=1
    for n in range(1,31):
        for K in [F(2),F(5),F(10),F(100)]:
            r=1+1/(K*n)
            x=F(1,2); y=1-F(9,16)/(K*n)
            a,b,h,s=parameters(x,y)
            assert 1+h/b==r
            profile=r**n/(r**n+2)
            assert 2*(K-1)/(3*K-2)<=1-profile<F(2,3)
            counts["discrepancy_family_checks"]+=1
    for m in range(1,21):
        N=3*m
        bs=sum(F(comb(N,j))*F(2,3)**j*F(1,3)**(N-j)*uniform_max((j,N-j,0))[0]
               for j in range(N+1))
        r=F(16561,361)
        profile=r**(2*m)/(r**(2*m)+r**m+1)
        assert (r/27)**m*(1-profile)<=2*(1-bs)
        counts["discrepancy_family_checks"]+=1
    # Stronger tie event and the submitted same-bootstrap deficit theorem.
    for m in range(1,21):
        N=6*m
        fail=sum(F(comb(N,j))*F(2,3)**j*F(1,3)**(N-j)*(1-uniform_max((j,N-j,0))[0])
                 for j in range(N+1))
        event=F(1,2)*comb(6*m,3*m)*F(2,9)**(3*m)
        bound=F(8,9)**(3*m)/(2*(6*m+1))
        assert bound<=event<=fail
        for r in [F(6,5),F(2),F(16561,361)]:
            profile=r**(4*m)/(r**(4*m)+r**(2*m)+1)
            assert (r*r*F(8,9)**3)**m*(1-profile)<=4*(6*m+1)*fail
        counts["discrepancy_family_checks"]+=1
    print(json.dumps({"status":"passed","checks":counts},indent=2))


if __name__=="__main__":
    run()
