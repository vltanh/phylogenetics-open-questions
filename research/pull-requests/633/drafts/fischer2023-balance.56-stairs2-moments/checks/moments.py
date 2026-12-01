"""Fast exact rational moments for split tolls separable on the lower triangle."""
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


def direct(N,model,w):
    raw=[(0,0)]*(N+1)
    for n in range(2,N+1):
        a=b=0
        for i in range(1,n):
            j=n-i
            p=Q(1,n-1) if model=='Yule' else Q(comb(2*i-2,i-1)*comb(2*j-2,j-1)*n,
                                                 i*j*comb(2*n-2,n-1))
            x,y=raw[i]
            s,t=raw[j]
            u=w(min(i,j),max(i,j))
            a+=p*(x+s+u)
            b+=p*(y+t+u*u+2*(x*s+u*(x+s)))
        raw[n]=a,b
    return {n:(a,b-a*a) for n,(a,b) in enumerate(raw) if n}


@cache
def dist(n,model):
    if n==1:
        return {0:1}
    result=Counter()
    for i in range(1,n):
        j=n-i
        wt=1 if model=='PDA' else comb(n-2,i-1)
        for x,a in dist(i,model).items():
            for y,b in dist(j,model).items():
                result[x+y+Q(min(i,j),max(i,j))]+=a*b*wt
    return result


def check(model):
    N=80
    indices=list(range(N+1))
    first=(indices,[0]+[Q(1,i) for i in range(1,N+1)])
    next_term=([i-3 for i in indices],[(i+1)**2 for i in indices])
    for factors in [[first],[first,next_term]]:
        expected=direct(N,model,lambda i,j:sum(a[i]*b[j] for a,b in factors))
        assert tables(N,model,factors)==expected
    st=stairs2(N,model)
    for n in range(4,N+1):
        assert st[n][1]*(n-1)**2/n >= (Q(49,1620) if model=='Yule' else Q(49,2880))
    for n in range(2,13):
        d=dist(n,model)
        mass=sum(d.values())
        mu=sum(Q(x*y,mass) for x,y in d.items())
        v=sum(Q((x-mu)**2*y,mass) for x,y in d.items())
        assert st[n]==(mu/(n-1),v/(n-1)**2)
    print(model,'two toll families through 80 and stairs2 full distributions through 12')


if __name__=='__main__':
    for model in ['PDA','Yule']:
        check(model)
