"""Exact first two moments of J for every size through N under Yule or PDA."""
from fractions import Fraction as Q
from math import comb


def karatsuba(a, b):
    """Multiply equal power-of-two length vectors, with trailing zero padding."""
    n=len(a)
    if n<=16:
        out=[0]*(2*n)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] += x*y
        return out
    m=n//2
    lo=karatsuba(a[:m],b[:m])
    hi=karatsuba(a[m:],b[m:])
    mid=karatsuba([a[i]+a[i+m] for i in range(m)],
                  [b[i]+b[i+m] for i in range(m)])
    out=lo+hi
    for i in range(n):
        out[m+i] += mid[i]-lo[i]-hi[i]
    return out


def product(a,b):
    n=len(a)
    p=1<<(n-1).bit_length()
    return karatsuba(a+[0]*(p-n),b+[0]*(p-n))[:n]


def tables(N, model):
    """Return (mean, variance) as rationals indexed by leaf count n=1,...,N."""
    if N<1:
        return {}
    z=[0]*(N+1)
    if model=='PDA':
        cat=[0]+[comb(2*i-2,i-1)//i for i in range(1,N+1)]
        L=[comb(2*i,i) for i in range(N+1)]
        for i in range(1,N//2+1):
            z[2*i]=cat[i]**2
        g=product(L,z)
        z=[2*x for x in product(g,g)]
        for i in range(1,N//2+1):
            z[2*i]+=4*cat[i]*g[i]
        h=product(L,z)
        gs={n:Q(g[n],cat[n]) for n in range(1,N+1)}
        hs={n:Q(h[n],cat[n]) for n in range(1,N+1)}
    elif model=='Yule':
        L=[i+1 for i in range(N+1)]
        u=[0]+[Q(2*(-1)**(i+1),i) for i in range(1,N+1)]
        u[1]-=1
        g=product(L,u)
        z=[2*x for x in product(g,g)]
        for i in range(N//2+1):
            z[2*i]+=4*g[i]
        p=[z[i]-(2*z[i-1] if i>=1 else 0)+(z[i-2] if i>=2 else 0) for i in range(N+1)]
        h=product(L,[0]+[Q(p[i-1],i) for i in range(1,N+1)])
        gs={n:g[n-1] for n in range(1,N+1)}
        hs={n:h[n-1] for n in range(1,N+1)}
    else:
        raise ValueError(model)
    return {n:(n-1-g,hs[n]+g-g*g) for n,g in gs.items()}
