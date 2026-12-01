"""Check finite split formulas against the exact distribution of scored plane histories."""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod
from collections import Counter


def cat(k):
    return comb(2*k, k)//(k+1)


def phi(k):
    return prod(range(1, 2*k-2, 2))


def toll(i, j):
    return Q(abs(i-j), i+j-2) if i+j>2 else Q(0)


@cache
def distribution(n, model):
    if n == 1:
        return {Q(0): 1}
    result = Counter()
    for i in range(1, n):
        j = n-i
        wt = comb(n-2, i-1) if model == 'Yule' else 1
        for a, x in distribution(i, model).items():
            for b, y in distribution(j, model).items():
                result[a+b+toll(i,j)] += wt*x*y
    return result


def run(model, N=50):
    m, v, b, r = ([Q(0)]*(N+1) for _ in range(4))
    for n in range(2, N+1):
        splits = range(1, n)
        p = {i: Q(1,n-1) if model == 'Yule' else Q(cat(i-1)*cat(n-i-1),cat(n-1)) for i in splits}
        z = {i:toll(i,n-i)+m[i]+m[n-i] for i in splits}
        assert sum(p.values()) == 1
        m[n] = sum(p[i]*z[i] for i in splits)
        b[n] = sum(p[i]*toll(i,n-i) for i in splits)
        r[n] = sum(p[i]*(z[i]-m[n])**2 for i in splits)
        v[n] = r[n]+sum(p[i]*(v[i]+v[n-i]) for i in splits)
        A = {k: (Q(2*n,k*(k+1)) if k<n else 1) if model == 'Yule' else
             Q(comb(n,k)*phi(k)*phi(n-k+1),phi(n)) for k in range(2,n+1)}
        assert m[n] == sum(A[k]*b[k] for k in A)
        assert v[n] == sum(A[k]*r[k] for k in A)
        if n>=4:
            assert v[n] >= n*(Q(4,45) if model == 'Yule' else Q(1,20))
        if model == 'Yule' and n>=3:
            assert b[n] == Q(n//2,2*(n//2)-1)
        if n<=12:
            d=distribution(n, model)
            mass=sum(d.values())
            assert mass == (factorial(n-1) if model == 'Yule' else cat(n-1))
            assert m[n] == sum(a*x for a,x in d.items())/mass
            assert v[n] == sum((a-m[n])**2*x for a,x in d.items())/mass
    print(model, 'clade sums, recurrence and lower bounds through',N,'and score distribution through 12')


for model in ['Yule','PDA']:
    run(model)
