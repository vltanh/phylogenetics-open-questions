#!/usr/bin/env python3
"""Exact rational checks of transported-kernel ordering; no third-party packages."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def transpose(a): return list(map(list, zip(*a)))
def matmul(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(c,a): return [[c*x for x in row] for row in a]
def sub(a,b): return add(a,scale(-1,b))
def diagonal(v): return [[x if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def vecmat(v,a): return matmul([v],a)[0]
def matvec(a,v): return [sum(x*y for x,y in zip(row,v)) for row in a]
def gram(pi,p): return matmul(matmul(transpose(p),diagonal(pi)),p)
def energy(pi,f): return sum(p*x*x for p,x in zip(pi,f))

def det(a):
    a=[row[:] for row in a]
    d=F(1)
    for i in range(len(a)):
        pivot=next((j for j in range(i,len(a)) if a[j][i]),None)
        if pivot is None: return F(0)
        if i!=pivot: a[i],a[pivot]=a[pivot],a[i]; d=-d
        q=a[i][i]; d*=q
        for j in range(i+1,len(a)):
            ratio=a[j][i]/q
            for k in range(i+1,len(a)): a[j][k]-=ratio*a[i][k]
    return d

def positive_semidefinite(a):
    n=len(a)
    assert a==transpose(a)
    for k in range(1,n+1):
        for inds in combinations(range(n),k):
            assert det([[a[i][j] for j in inds] for i in inds])>=0

def check(pi,k,p,f):
    rho=pi
    younger=vecmat(rho,k)
    kf=matvec(k,f)
    lhs=energy(younger,f)-energy(rho,kf)
    rhs=sum(rho[i]*sum(k[i][j]*(f[j]-kf[i])**2 for j in range(len(pi))) for i in range(len(pi)))
    assert lhs==rhs>0
    near=gram(younger,p)
    far=gram(rho,matmul(k,p))
    positive_semidefinite(sub(near,far))
    assert 0<det(far)<det(near)
    assert vecmat(younger,p)==vecmat(rho,matmul(k,p))
    return near,far

def stochastic(rng,n):
    a=[]
    for i in range(n):
        row=[rng.randint(1,5) for _ in range(n)]
        row[i]+=8*n
        a.append([F(x,sum(row)) for x in row])
    assert det(a)!=0
    return a

def main():
    k=[[F(1,2),F(1,3),F(1,6)], [F(1,6),F(1,2),F(1,3)], [F(1,3),F(1,6),F(1,2)]]
    p=[[F(5,6) if i==j else F(1,12) for j in range(3)] for i in range(3)]
    rho=[F(1,2),F(1,3),F(1,6)]
    a,b=check(rho,k,p,[F(0),F(1),F(-1)])
    assert vecmat(rho,k)!=rho  # genuinely nonstationary transport
    assert k[0][1]!=k[1][0]   # uniform stationary law violates detailed balance
    print('Explicit nonreversible, nonstationary example:')
    print('  older law =',rho)
    print('  younger law =',vecmat(rho,k))
    print('  det(near) =',det(a),'det(far) =',det(b))
    rng=Random(2019)
    checked=0
    for n in range(2,6):
        for _ in range(8):
            laws=[]
            for _ in range(3):
                raw=[rng.randint(1,5) for _ in range(n)]
                rho=[F(x,sum(raw)) for x in raw]
                laws.append(check(rho,stochastic(rng,n),stochastic(rng,n),[F(i) for i in range(n)]))
                checked+=1
            weights=[F(1,7),F(2,7),F(4,7)]
            near=[[sum(w*a[i][j] for w,(a,b) in zip(weights,laws)) for j in range(n)] for i in range(n)]
            far=[[sum(w*b[i][j] for w,(a,b) in zip(weights,laws)) for j in range(n)] for i in range(n)]
            positive_semidefinite(sub(near,far))
            assert 0<det(far)<det(near)
    print(f'PASS: {checked} exact transport cases and 32 mixtures, alphabet sizes 2–5.')

if __name__=='__main__': main()
