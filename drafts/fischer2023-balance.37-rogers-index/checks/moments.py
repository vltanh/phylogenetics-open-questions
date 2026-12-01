"""Exact first two moments of J for every size through N under Yule or PDA."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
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


@cache
def dist(n,model):
    if n==1:
        return {0:1}
    result=Counter()
    for i in range(1,n):
        wt=1 if model=='PDA' else comb(n-2,i-1)
        for x,a in dist(i,model).items():
            for y,b in dist(n-i,model).items():
                result[x+y+(2*i!=n)] += a*b*wt
    return result


def check(model):
    N=128
    actual=tables(N,model)
    raw=[(0,0)]*(N+1)
    for n in range(2,N+1):
        a=b=0
        for i in range(1,n):
            j=n-i
            p=Q(1,n-1) if model=='Yule' else Q(comb(2*i-2,i-1)*comb(2*j-2,j-1)*n,
                                                 i*j*comb(2*n-2,n-1))
            x,y=raw[i]
            s,t=raw[j]
            w=int(i!=j)
            a+=p*(x+s+w)
            b+=p*(y+t+w+2*(x*s+w*(x+s)))
        raw[n]=a,b
        assert actual[n]==(a,b-a*a)
        if n>=4:
            assert (b-a*a)/n >= (Q(4,45) if model=='Yule' else Q(1,20))
        if n<=32:
            d=dist(n,model)
            mass=sum(d.values())
            assert sum(x*v for x,v in d.items())==mass*a
            assert sum(x*x*v for x,v in d.items())==mass*b
    assert actual[1]==(0,0)
    print(model, 'series and recursions through 128, full distributions through 32')


if __name__=='__main__':
    for model in ['Yule','PDA']:
        check(model)
