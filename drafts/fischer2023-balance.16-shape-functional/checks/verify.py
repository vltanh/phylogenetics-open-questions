"""Exact model weights, all formal log coefficients, cherry marginals and test risks."""
from functools import cache
from fractions import Fraction as F
from math import comb,factorial
from collections import Counter


@cache
def cat(k):return comb(2*k,k)//(k+1)


@cache
def trees(n):
    if n==1:return [((),1,0)]
    return [(((n-1,)+a+b),u*v*comb(n-2,i-1),ca+cb+(n==2))
            for i in range(1,n) for a,u,ca in trees(i) for b,v,cb in trees(n-i)]


def p(yule,n,i):
    return F(1,n-1) if yule else F(cat(i-1)*cat(n-i-1),cat(n-1))
def phi(n):
    result=1
    for k in range(3,2*n-2,2):result*=k
    return result


def clades(yule,n,k):
    if n==k:return F(1)
    return F(2*n,k*(k+1)) if yule else F(comb(n,k)*phi(k)*phi(n-k+1),phi(n))


def moments(N,yule,toll):
    m=[F(0)]*(N+1);r=m.copy();v=m.copy()
    for n in range(2,N+1):
        m[n]=sum(clades(yule,n,s)*toll[s-1] for s in range(2,n+1))
        r[n]=sum(p(yule,n,i)*(m[i]+m[n-i]+toll[n-1]-m[n])**2 for i in range(1,n))
        v[n]=sum(clades(yule,n,s)*r[s] for s in range(2,n+1))
    return m,v


def exponent(n,p):
    a=0
    while n and n%p==0:a+=1;n//=p
    return a


def cherries(n,c):
    return cat(c-1)*comb(n-2,2*c-2)*2**(n-2*c) if 1<=c<=n//2 else 0


def verify():
    N=11
    primes=[2,3,5,7]
    for yule in (False,True):
        for a in range(len(primes)):
            for b in range(a,len(primes)):
                toll=[exponent(k,primes[a])+(exponent(k,primes[b]) if a!=b else 0) for k in range(N)]
                mean,var=moments(N,yule,toll)
                for n in range(1,N+1):
                    z=factorial(n-1) if yule else cat(n-1)
                    vals=[(sum(toll[k] for k in fs),w if yule else 1) for fs,w,_ in trees(n)]
                    obs=sum(F(x*w,z) for x,w in vals)
                    assert mean[n]==obs and var[n]==sum(F(w,z)*(x-obs)**2 for x,w in vals)
    for n in range(2,N+1):
        hist=Counter(c for _,_,c in trees(n))
        assert hist=={c:cherries(n,c) for c in range(1,n//2+1)}
        optimal=F(0);cherry=F(0)
        for facts,w,c in trees(n):
            product=1
            for k in facts:product*=k
            y=F(w,factorial(n-1));u=F(1,cat(n-1))
            assert y==F(1,product)
            optimal+=min(y,u);cherry+=(u if 24*c>=7*n else y)
        assert optimal<=cherry
    for n in range(2,257):
        assert sum(cherries(n,c) for c in range(1,1+n//2))==cat(n-1)
    print("All formal linear/quadratic prime-log coefficients and likelihood identities through eleven leaves; cherry normalizers through 256.")
if __name__=="__main__":verify()
