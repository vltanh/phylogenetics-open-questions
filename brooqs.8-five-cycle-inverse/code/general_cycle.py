#!/usr/bin/env python3
"""Exact BROOQS compressed-F inverse, known positive d-cycle orientation, d>=7.

Rational for d>=8; one exact quadratic-algebraic root for d=7.
Independent direct F check enumerates all unordered four-component quartets.
Only the stochastic parameters visible to distinct-component quartets are returned.
"""
from __future__ import annotations
from itertools import combinations
from math import comb, isqrt
from fractions import Fraction as Q
import json, sys

def prod(xs):
    z=Q(1)
    for x in xs: z*=x
    return z

def forward(g,e):
    d=len(e)+2
    F=[[Q(0) for _ in range(d)] for _ in range(d)]
    for weight,pos in ((g,[1]+list(range(1,d))),
                       (1-g,[d-1]+list(range(1,d)))):
        for quartet in combinations(range(d),4):
            ordered=sorted(quartet,key=lambda i:(pos[i],i))
            middle=prod(e[pos[ordered[1]]-1:pos[ordered[2]]-1])
            major={frozenset(ordered[:2]),frozenset(ordered[2:])}
            for i,j in combinations(quartet,2):
                value=weight*((1-2*middle/3) if frozenset((i,j)) in major
                              else middle/3)
                F[i][j]+=value
                F[j][i]+=value
    return F

def delta(F,i,j):
    d=len(F)
    return F[i][(j+1)%d]+F[(i+1)%d][j]-F[i][j]-F[(i+1)%d][(j+1)%d]

def positive(v):
    if isinstance(v,Q):return v>0
    import sympy as sp
    v=sp.simplify(v)
    if v.is_positive is None:
        raise ValueError("Could not certify algebraic sign of "+str(v))
    return bool(v.is_positive)

def equal(a,b):
    if a==b:return True
    import sympy as sp
    return sp.simplify(a-b)==0

def sqroot(v):
    if isinstance(v,Q):
        if v<0:return None
        a,b=isqrt(v.numerator),isqrt(v.denominator)
        if a*a==v.numerator and b*b==v.denominator:return Q(a,b)
        import sympy as sp
        return sp.sqrt(sp.Rational(v.numerator,v.denominator))
    import sympy as sp
    if not (v.is_nonnegative):return None
    return sp.sqrt(v)

def middle_sums(e):
    d=len(e)+2
    SL=sum(((d-k-1)*prod(e[r-1] for r in range(2,k))
             for k in range(2,d-1)),Q(0))
    SR=sum((prod(e[r-1] for r in range(k,min(l,d-2)))
             for k in range(2,d-1) for l in range(k+1,d)),Q(0))
    SE=sum((prod(e[r-1] for r in range(k,d-2))
             for k in range(2,d-1)),Q(0))
    return SL,SR,SE

def inverse(F):
    """Return unique exact positive parameters or None; no noisy-data projection."""
    d=len(F)
    if d<7:raise ValueError("Use companion FiveCycle/SixCycle inverse for d=5,6")
    if any(len(row)!=d for row in F):return None
    if any(F[i][i]!=0 or any(not equal(F[i][j],F[j][i]) for j in range(d))
           for i in range(d)):return None
    if any(not equal(sum(row),comb(d-1,3)) for row in F):return None
    L={j:delta(F,1,j) for j in range(3,d-2)}
    R={i:delta(F,i,d-2) for i in range(2,d-3)}
    if any(not positive(z) for z in [*L.values(),*R.values()]):return None
    e=[Q(0) for _ in range(d-2)]
    if d==7:
        M=delta(F,2,4)
        if not positive(M):return None
        p=2*L[4]/L[3]
        q=2*R[2]/R[3]
        K=3*M/(2*p*q)
        disc=sqroot(K*K+4*K)
        if disc is None:return None
        e[2]=(2+K-disc)/2
        if not positive(e[2]) or not positive(1-e[2]):return None
        e[1]=1-q*(1-e[2])/e[2]
        e[3]=1-p*(1-e[2])/e[2]
    else:
        p=Q(d-5,d-6)*L[4]/L[3]
        q=Q(3,2)*R[3]/R[4]
        e[2]=p*(1+q)/(1+p)
        e[3]=q*(1+p)/(1+q)
        e[1]=1-2*(R[2]/R[3])*(1-e[2])/e[2]
        for j in range(4,d-3):
            e[j]=1-Q(d-j-2,d-j-3)*(L[j+1]/L[j])*(1-e[j-1])/e[j-1]
    if any(not positive(z) or not positive(1-z) for z in e[1:-1]):
        return None
    a=3*L[3]/((d-5)*e[1]*(1-e[2]))
    b=3*R[d-4]/((d-5)*e[d-4]*(1-e[d-5]))
    SL,SR,SE=middle_sums(e)
    C=Q(comb(d-2,2))-Q(2,3)*SL-Q(1,3)*SR
    if not positive(C):return None
    g=(F[0][1]-SR/3-Q(2,3)*a*SL+Q(1,3)*b*SE)/C
    if not positive(g) or not positive(1-g):return None
    e[0]=1-a/g
    e[-1]=1-b/(1-g)
    if any(not positive(z) or not positive(1-z) for z in e):return None
    reconstructed=forward(g,e)
    if any(not equal(F[i][j],reconstructed[i][j])
           for i in range(d) for j in range(d)):return None
    return (g,e)

def main():
    if len(sys.argv)>1:data=json.load(open(sys.argv[1]))
    else:data=json.load(sys.stdin)
    if 'F' in data:
        F=[[Q(str(v)) for v in row] for row in data['F']]
    else:
        params=[Q(str(v)) for v in data['parameters']]
        F=forward(params[0],params[1:])
    answer=inverse(F)
    print(json.dumps({
        "status":"exact_positive_cycle" if answer else "outside_positive_exact_image",
        "parameters":[str(answer[0])]+[str(z) for z in answer[1]] if answer else None,
        "arithmetic":"rational plus exact quadratic algebraic when required",
        "orientation":"known order 0,...,d-1; hybrid 0",
        "Lean_compiled":False
    },indent=2))

if __name__=="__main__":main()
