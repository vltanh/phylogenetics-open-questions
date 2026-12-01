"""Exact moments of split tolls. A toll oracle receives only unordered unequal sizes."""
from fractions import Fraction as Q
from functools import cache
from math import comb, prod


@cache
def cat(n):
    return comb(2*n,n)//(n+1)


def split(model, n, i):
    if model == "Yule":
        return Q(1,n-1)
    if model == "PDA":
        return Q(cat(i-1)*cat(n-i-1),cat(n-1))
    raise ValueError(model)


@cache
def phi(n):
    return prod(range(1,2*n-2,2))


def expected_clades(model, n, m):
    if n == m:
        return Q(1)
    if model == "Yule":
        return Q(2*n,m*(m+1))
    if model == "PDA":
        return Q(comb(n,m)*phi(m)*phi(n-m+1),phi(n))
    raise ValueError(model)


def simultaneous(models, N, toll):
    results = {model: tuple([Q(0)]*(N+1) for _ in range(4)) for model in models}
    for n in range(2,N+1):
        tolls = [(i,n-i,0 if 2*i==n else toll(i,n-i)) for i in range(1,n//2+1)]
        for model, (mean,variance,root_mean,root_variance) in results.items():
            rows = []
            for i,j,t in tolls:
                p = split(model,n,i)*(1 if i==j else 2)
                rows.append((p,t,mean[i]+mean[j]+t,variance[i]+variance[j]))
            root_mean[n] = sum(p*t for p,t,_,_ in rows)
            mean[n] = sum(p*y for p,_,y,_ in rows)
            root_variance[n] = sum(p*(y-mean[n])**2 for p,_,y,_ in rows)
            variance[n] = root_variance[n]+sum(p*v for p,_,_,v in rows)
    return results


def moments(model, N, toll):
    return simultaneous((model,),N,toll)[model]


def kernel(model, n, local):
    return sum(expected_clades(model,n,m)*local[m] for m in range(2,n+1))
