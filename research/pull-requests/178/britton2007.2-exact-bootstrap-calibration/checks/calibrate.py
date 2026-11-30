#!/usr/bin/env python3
"""Exact support for equal-known-pendant CFN quartets.

Counts are [constant-complement-pair, split12|34, split13|24, split14|23,
all four singleton-complement-pairs combined].  Uses only the Python standard
library.  Fractions are exact; the reported decimal is for readability.
"""
from fractions import Fraction as F
from math import factorial, comb
import argparse
import json


def parameters(x, ymin):
    x, ymin = F(x), F(ymin)
    if not 0 < x < 1 or not 0 < ymin < 1:
        raise ValueError("Require 0 < pendant fidelity x, minimum internal fidelity ymin < 1")
    a = (1 + 6*x*x + x**4)/8
    b = (1-x*x)**2/8
    h = x*x*(1-ymin)/2
    s = (1-x**4)/8
    assert a > h > 0 and b > 0 and s > 0
    assert a + 3*b + 4*s == 1
    return a, b, h, s


def profile_point(c, k, a, b, h):
    if c+k == 0:
        return F(0)
    return min(h, max(F(0), (a*k-b*c)/(c+k)))


def profiles(counts, x, ymin):
    c, i, j, k, single = counts
    a, b, h, s = parameters(x, ymin)
    ks = (i, j, k)
    result, shifts = [], []
    for count in ks:
        z = profile_point(c, count, a, b, h)
        # The four singleton classes have the same probability s. Aggregating
        # them changes no likelihood ratio or bootstrap decision.
        result.append((a-z)**c * (b+z)**count * b**(sum(ks)-count) * s**single)
        shifts.append(z)
    return result, shifts


def uniform_max(values):
    mx = max(values)
    winners = [v == mx for v in values]
    return tuple(F(int(w), sum(winners)) for w in winners)


def selector(counts, a, b):
    c, i, j, k, single = counts
    top = max(i, j, k)
    if a*top <= b*c:
        return (F(1,3),)*3
    return uniform_max((i,j,k))


def multinomial(counts, probabilities):
    n = sum(counts)
    coefficient = factorial(n)
    for c in counts:
        coefficient //= factorial(c)
    out = F(coefficient)
    for c,p in zip(counts, probabilities):
        out *= p**c
    return out


def binomial_tails(n, p):
    """T[L][t] = P(Bin(L,p)>=t), t=0,...,L+1. O(n^2) entries."""
    tails = []
    for length in range(n+1):
        pmf = [F(comb(length,c))*p**c*(1-p)**(length-c) for c in range(length+1)]
        tail = [F(0)]*(length+2)
        for c in range(length,-1,-1):
            tail[c] = tail[c+1]+pmf[c]
        assert tail[0] == 1
        tails.append(tail)
    return tails


def exact_bootstrap(counts, x=F(1,2), ymin=F(1,2)):
    if len(counts) != 5 or any(type(c) is not int or c < 0 for c in counts):
        raise ValueError("Supply five nonnegative integer counts")
    n = sum(counts)
    if n == 0:
        raise ValueError("An alignment must contain at least one site")
    a, b, h, s = parameters(x, ymin)
    c0, *rest = counts
    k0,k1,k2,s0 = rest
    uninformative = c0+s0
    p = [F(k0,n),F(k1,n),F(k2,n),F(uninformative,n)]
    q = F(c0,uninformative) if uninformative else F(0)
    tails = binomial_tails(n,q)
    support = [F(0)]*3
    total = F(0)
    for i in range(n+1):
        for j in range(n-i+1):
            for k in range(n-i-j+1):
                leftover = n-i-j-k
                mass = multinomial((i,j,k,leftover),p)
                if not mass:
                    continue
                total += mass
                threshold = a*max(i,j,k)/b
                threshold = -(-threshold.numerator//threshold.denominator)
                star = tails[leftover][threshold] if threshold <= leftover else F(0)
                plurality = uniform_max((i,j,k))
                for t in range(3):
                    support[t] += mass*(star/3+(1-star)*plurality[t])
    assert total == 1 and sum(support) == 1
    return tuple(support)


def direct_bootstrap(counts,x,ymin):
    """Independent five-category sum, with actual rational profile comparisons."""
    n=sum(counts)
    p=[F(c,n) for c in counts]
    out=[F(0)]*3
    for c in range(n+1):
        for i in range(n-c+1):
            for j in range(n-c-i+1):
                for k in range(n-c-i-j+1):
                    test=(c,i,j,k,n-c-i-j-k)
                    mass=multinomial(test,p)
                    if mass:
                        scores,_=profiles(test,x,ymin)
                        for t,w in enumerate(uniform_max(scores)):
                            out[t]+=mass*w
    return tuple(out)


def encoded(v):
    return {"exact":str(v), "decimal":float(v)}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("counts",nargs=5,type=int,metavar="COUNT")
    ap.add_argument("--x",type=F,default=F(1,2),help="Known common pendant fidelity")
    ap.add_argument("--ymin",type=F,default=F(1,2),help="Internal fidelity range [ymin,1]")
    args=ap.parse_args()
    scores,shifts=profiles(args.counts,args.x,args.ymin)
    if sum(args.counts)==0:
        ap.error("need at least one site")
    out={"model":"equal-known-pendant CFN quartet",
         "counts":args.counts,"x":str(args.x),"ymin":str(args.ymin),
         "topologies":["12|34","13|24","14|23"],
         "profile_shift":[encoded(z) for z in shifts],
         "relative_profile":[encoded(v/sum(scores)) for v in scores],
         "bootstrap_support":[encoded(v) for v in exact_bootstrap(args.counts,args.x,args.ymin)]}
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
