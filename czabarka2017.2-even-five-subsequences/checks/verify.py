#!/usr/bin/env python3
"""Exact diagnostics, not a proof of the universal claims or a Lean run."""
from fractions import Fraction
from functools import lru_cache
from math import comb
import json
import sys
sys.setrecursionlimit(20000)

@lru_cache(None)
def shapes(n):
    if n==1: return ((1,),)
    out=[]
    for a in range(1,n//2+1):
        b=n-a
        for x in shapes(a):
            for y in shapes(b):
                if a<b or repr(x)<=repr(y):out.append((x,y))
    return tuple(out)

@lru_cache(None)
def size(t):return 1 if t==(1,) else size(t[0])+size(t[1])

@lru_cache(None)
def q5(t):
    if t==(1,):return 0
    l,r=t;a,b=size(l),size(r)
    return q5(l)+q5(r)+comb(a,2)*comb(b,3)+comb(a,3)*comb(b,2)

def P(n):return Fraction(n*(n-1)*(n-2)*(n-4)*(7*n-11),1260)
def G(a,b):return Fraction(a*b*(a-b)**2*(7*(a+b)-27),252)

@lru_cache(None)
def energy(t):
    if t==(1,):return Fraction(0)
    l,r=t
    return energy(l)+energy(r)+G(size(l),size(r))

@lru_cache(None)
def optimal(n):
    if n==1:return 0
    return max(optimal(a)+optimal(n-a)+comb(a,2)*comb(n-a,3)+comb(a,3)*comb(n-a,2)
               for a in range(1,n//2+1))

@lru_cache(None)
def balanced_count(n):
    if n<=1:return 0
    a=n//2; b=n-a
    return balanced_count(a)+balanced_count(b)+comb(a,2)*comb(b,3)+comb(a,3)*comb(b,2)


def count_best(n):
    if n==1:return 1
    total=0
    for a in range(1,n//2+1):
        b=n-a
        score=optimal(a)+optimal(b)+comb(a,2)*comb(b,3)+comb(a,3)*comb(b,2)
        if score==optimal(n):
            x,y=count_best(a),count_best(b)
            total+=x*y if a!=b else x*(x+1)//2
    return total

def verify():
    for n in range(1,19):
        ss=shapes(n); mx=max(map(q5,ss))
        assert mx==optimal(n)
        assert sum(q5(s)==mx for s in ss)==count_best(n)
        for s in ss:
            assert P(n)-q5(s)==energy(s)
            assert q5(s)<=P(n)+Fraction(n,63)
    for n in range(1,2001):
        assert optimal(n)==balanced_count(n)
        if n>=5:
            winners=[a for a in range(1,n//2+1)
              if optimal(a)+optimal(n-a)+comb(a,2)*comb(n-a,3)+comb(a,3)*comb(n-a,2)==optimal(n)]
            assert winners==[n//2], (n,winners)
        assert optimal(n)<=P(n)+Fraction(n,63)
    for h in range(2,9):
        n=2**h
        if n<=500:assert optimal(n)==P(n)
    for h in range(8):
        n=3*2**h
        if n<=500:
            assert optimal(n)==P(n)+Fraction(n,63)
            assert count_best(n)==1
    assert count_best(8)==3 and count_best(16)==6
    print(json.dumps({'exhaustive_shapes_up_to':18,'shapes_at_18':len(shapes(18)),
                      'dynamic_program_up_to':2000,
                      'power_of_two_maximizers_at_8':3,
                      'power_of_two_maximizers_at_16':6,
                      'status':'all-n k=5 checks passed; Lean not run'},indent=2))

if __name__=='__main__':verify()
