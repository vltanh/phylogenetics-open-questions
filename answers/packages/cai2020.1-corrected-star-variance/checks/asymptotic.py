#!/usr/bin/env python3
"""Certified rational enclosures of the corrected Gaussian-limit constants.
The analytic Laguerre/Parseval bridge is stated in the paper and is not a Lean claim.
"""
from fractions import Fraction as F
from math import comb,factorial
from finite_loci import log_bounds
import json

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    v=[a*b for a in x for b in y];return min(v),max(v)
def scale(c,x):return mul((c,c),x)
def square(x):
    lo,hi=x
    return (F() if lo<=0<=hi else min(lo*lo,hi*hi),max(lo*lo,hi*hi))
def diff_laguerre(n,z):
    val=(F(),F())
    for k in range(n,0,-1):
        coeff=F((-1)**k*comb(n-1,k-1),factorial(k))
        val=mul(add(val,(coeff,coeff)),z)
    return val

def covariance(alpha,r,rank,terms=24):
    z=log_bounds(1/alpha,50)
    ans=(F(),F())
    for k in range(1,terms+1):
        b=square(scale(alpha,diff_laguerre(k,z)))
        c=F(comb(2*k,k),4**k) if rank==1 else F(1)
        ans=add(ans,scale(c*r**(2*k),b))
    # Sum b_k^2 = alpha(1-alpha); c_k <= 1.
    rem=alpha*(1-alpha)*r**(2*(terms+1))
    return ans[0],ans[1]+rem

def star_variance(n,alpha,v2,v3):
    b=add(scale(F(3*(n-4)*(n-5)),v2),scale(F(4*(n-4)),v3))
    return add((F(1),F(1)),scale(1/(alpha*(1-alpha)),b))

def format_interval(x):
    # Outward rounding keeps the exact certificate short and independently readable.
    D=10**18
    lo=F((x[0].numerator*D)//x[0].denominator,D)
    hi=F(-((-x[1].numerator*D)//x[1].denominator),D)
    assert lo<=x[0]<=x[1]<=hi
    return {'lower':str(lo),'upper':str(hi),'lower_decimal':float(lo),
            'upper_decimal':float(hi),'width_upper':float(hi-lo)}

def certificates():
    alpha=F(1,20)
    v2=covariance(alpha,F(6,25),1);v3=covariance(alpha,F(2,5),2)
    old2=covariance(alpha,F(2,11),1);old3=covariance(alpha,F(11,35),2)
    assert old2[1]<v2[0] and old3[1]<v3[0]
    return {'alpha':str(alpha),'terms':24,'log_terms':50,
        'corrected_overlap2':format_interval(v2),'corrected_overlap3':format_interval(v3),
        'source_overlap2':format_interval(old2),'source_overlap3':format_interval(old3),
        'corrected_n23':format_interval(star_variance(23,alpha,v2,v3)),
        'source_n23':format_interval(star_variance(23,alpha,old2,old3))}

if __name__=='__main__':print(json.dumps(certificates(),indent=2))
