#!/usr/bin/env python3
"""Exact canonical-history certificate; no random sampling and no Lean invocation."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import json
import sympy as sp

SCORE = [[12,0,0,0,0,0,0], [0,60,84,72,84,60,12],
         [0,0,88,188,300,284,220], [0,0,0,44,176,236,324],
         [0,0,0,0,12,48,120], [0,0,0,0,0,0,12], [0,0,0,0,0,0,0]]
MASS = [[1,0,0,0,0,0,0], [0,6,15,20,15,6,1], [0,0,15,60,105,90,31],
        [0,0,0,20,90,150,90], [0,0,0,0,15,60,65], [0,0,0,0,0,6,15],
        [0,0,0,0,0,0,1]]
EDGES = ((0,1),(0,2),(1,3),(1,4),(2,5),(2,6))

def fitch(a,b):
    return a & b or a | b

def root_set(w):
    return fitch(fitch({w[3]},{w[4]}),fitch({w[5]},{w[6]}))

def changes(w):
    return sum(w[u] != w[v] for u,v in EDGES)

def patterns():
    words = [(0,)]
    for _ in range(6):
        words = [w+(a,) for w in words for a in range(max(w)+2)]
    return words

def canonical(w):
    names={}
    return tuple(names.setdefault(a,len(names)) for a in w)

def multiplicity(r,k):
    return prod(max(r-j-1,0) for j in range(k))

def cubic(r,x):
    return -2*(r-2)**2*x**3+6*(r-1)*(r-2)*x*x-r*(r-5)*x+5*r-4

def formula(r,x):
    leaf=(1+(r-1)*x*x)/r
    return leaf+(r-1)*x*x*(1-x)*cubic(r,x)/(3*r**3)

def canonical_accuracy(r,x):
    q=(1+(r-1)*x)/r;p=(1-x)/r
    num=Q(0);mass=Q(0)
    for w in patterns():
        out=root_set(w);d=changes(w)
        probability=multiplicity(r,max(w))*q**(6-d)*p**d
        mass+=probability
        if 0 in out:num+=probability/len(out)
    assert mass == 1
    return num

def main():
    words=patterns()
    assert len(words)==877 and len(set(words))==877
    s=[[0]*7 for _ in range(7)];m=[[0]*7 for _ in range(7)]
    for w in words:
        assert canonical(w)==w
        k,d=max(w),changes(w);out=root_set(w)
        m[k][d]+=1
        if 0 in out:s[k][d]+=12//len(out)
    assert s==SCORE and m==MASS
    coloured=0
    for r in range(2,7):
        counts={w:0 for w in words}
        for tail in product(range(r),repeat=6):
            w=(0,)+tail
            counts[canonical(w)]+=1
            coloured+=1
        assert all(counts[w]==multiplicity(r,max(w)) for w in words)
    rational_cases=0
    for r in (2,3,4,5,6,7,8,20,122,123,124,150,1000):
        for x in (Q(0),Q(1,12),Q(1,10),Q(1,2),Q(9,10),Q(1)):
            assert canonical_accuracy(r,x)==formula(r,x)
            rational_cases+=1
    r,x,q,p=sp.symbols('r x q p')
    falling=[sp.prod(r-j for j in range(1,k+1)) for k in range(7)]
    a=sp.expand(sum(SCORE[k][d]*falling[k]*q**(6-d)*p**d
                    for k in range(7) for d in range(7))/12)
    total=sum(MASS[k][d]*falling[k]*q**(6-d)*p**d
              for k in range(7) for d in range(7))
    assert sp.expand(total-(q+(r-1)*p)**6)==0
    aa=a.subs({q:(1+(r-1)*x)/r,p:(1-x)/r})
    assert sp.factor(aa-formula(r,x))==0
    assert sp.expand(cubic(122,x)-(84240*(x-sp.Rational(793,9360))**2
       +sp.Rational(107,80)+28800*x*x*(sp.Rational(1,10)-x)))==0
    z=sp.symbols('z')
    assert sp.expand(cubic(122,z+sp.Rational(1,10))-
       (21+2286*z+(78480-28800*z)*z*z))==0
    t=r-2;f=-2*x**3+6*x*x-x;g=6*x*x+x+5;h=6*x+6
    assert sp.expand(cubic(r,x)-(t*t*f+t*g+h))==0
    assert sp.expand(120*cubic(r,x)-((120-t)*cubic(2,x)+t*cubic(122,x)
       -120*t*(120-t)*f))==0
    assert sp.factor(cubic(r,sp.Rational(1,12))+
       (37*r*r-4576*r+3388)/864)==0
    assert sp.expand((37*r*r-4576*r+3388)-
       (37*(r-123)**2+4526*(r-123)+313))==0
    deficit=11*(r-1)*(37*r*r-4576*r+3388)/(4478976*r**3)
    assert sp.factor(sp.Rational(407,4478976)-deficit-
       11*(4613*r*r-7964*r+3388)/(4478976*r**3))==0
    assert canonical_accuracy(123,Q(1,12))==Q(62585921305,4167389316096)
    assert Q(133,8856)-canonical_accuracy(123,Q(1,12))==Q(210023,4167389316096)
    result={"status":"passed","canonical_histories":877,"histogram_cells":98,
            "labelled_histories_for_multiplicity_check":coloured,
            "exact_probability_cases":rational_cases,"symbolic_formulas":"passed",
            "sharp_cutoff_certificates":"passed","independent_review":"run separately",
            "Lean_compiled":False}
    print(json.dumps(result,indent=2))
    Path(__file__).with_name('verification-results.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__': main()
