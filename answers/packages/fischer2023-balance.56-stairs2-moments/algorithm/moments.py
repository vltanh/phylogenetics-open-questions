"""Fast exact rational moments for split tolls separable on the lower triangle."""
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


def weighted_product(X,Y,factors):
    """Group by i+j using the first dyadic interval separating unequal indices."""
    N=len(X)-1
    size=1<<N.bit_length()
    X=X+[0]*(size-N-1)
    Y=Y+[0]*(size-N-1)
    ans=[0]*(N+1)
    for a,b in factors:
        xl=[a[i]*X[i] if i<=N else 0 for i in range(size)]
        yl=[a[i]*Y[i] if i<=N else 0 for i in range(size)]
        xr=[b[i]*X[i] if i<=N else 0 for i in range(size)]
        yr=[b[i]*Y[i] if i<=N else 0 for i in range(size)]
        for i in range(1,N//2+1):
            ans[2*i]+=xl[i]*yr[i]
        half=1
        while half<size:
            for start in range(0,size,2*half):
                mid=start+half
                offset=start+mid
                if offset>N:
                    break
                end=mid+half
                xy=karatsuba(xl[start:mid],yr[mid:end])
                yx=karatsuba(yl[start:mid],xr[mid:end])
                for j in range(min(N-offset+1,len(xy))):
                    ans[offset+j]+=xy[j]+yx[j]
            half*=2
    return ans


def tables(N,model,factors):
    """Return exact raw means and variances through N for a symmetric toll.

    Each factor is a pair of coefficient tables indexed from 0 through N.
    Positive daughter sizes use indices 1 through N.
    """
    factors = tuple(factors)
    if model=='PDA':
        T=[0]+[comb(2*i-2,i-1)//i for i in range(1,N+1)]
        L=[comb(2*i,i) for i in range(N+1)]
        def K(q):
            return product(L,q)
    elif model=='Yule':
        T=[0]+[1]*N
        L=list(range(1,N+2))
        def K(q):
            # q has no terms below degree two. Shift twice, integrate, and multiply by z.
            u=[0]*(N+1)
            for i in range(2,N+1):
                u[i]=Q(q[i]-2*q[i-1]+q[i-2],i-1)
            return product(L,u)
    else:
        raise ValueError(model)
    G=K(weighted_product(T,T,factors))
    squared=[([x*y for x,y in zip(a,c)],[x*y for x,y in zip(b,d)])
             for a,b in factors for c,d in factors]
    cross=weighted_product(G,T,factors)
    second=weighted_product(T,T,squared)
    H=K([2*x+4*y+z for x,y,z in zip(product(G,G),cross,second)])
    return {n:(Q(G[n],T[n]),Q(H[n],T[n])-Q(G[n],T[n])**2) for n in range(1,N+1)}


def stairs2(N,model):
    terms=[(list(range(N+1)),[0]+[Q(1,i) for i in range(1,N+1)])]
    return {n:(u/(n-1),v/(n-1)**2) if n>1 else (0,0)
            for n,(u,v) in tables(N,model,terms).items()}
