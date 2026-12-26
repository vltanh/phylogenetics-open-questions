"""Exact split grammar for equal-weights Colless minimizers using a common integer unit."""
from fractions import Fraction
from math import lcm


def minimize(N):
    if N<1:raise ValueError(N)
    unit=lcm(*range(1,max(2,N-1)))
    costs=[0]*(N+1)
    counts=[0]*(N+1);counts[1]=1
    splits=[[] for _ in range(N+1)]
    for n in range(2,N+1):
        per=unit//(n-2) if n>2 else 0
        best=None
        for i in range(1,n//2+1):
            j=n-i
            price=costs[i]+costs[j]+per*(j-i)
            if best is None or price<best:
                best=price;counts[n]=0;splits[n]=[]
            if price==best:
                splits[n].append(i)
                counts[n]+=counts[i]*counts[j] if i<j else counts[i]*(counts[i]+1)//2
        costs[n]=best
    raw=[Fraction(u,unit) for u in costs]
    return raw,counts,splits


def canonical(left,right):
    return tuple(sorted((left,right)))


def generate(n,splits):
    if n==1:
        yield ()
        return
    for i in splits[n]:
        j=n-i
        for a in generate(i,splits):
            for b in generate(j,splits):
                if i<j or a<=b:
                    yield canonical(a,b)
