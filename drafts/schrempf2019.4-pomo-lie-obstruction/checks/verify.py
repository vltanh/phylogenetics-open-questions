#!/usr/bin/env python3
"""Exact independent checks of the full PoMo matrices and forbidden coordinates."""
from fractions import Fraction as F
from itertools import combinations

def model(k,n,mu,d,profile=None):
    pairs=list(combinations(range(k),2))
    states=[('f',a) for a in range(k)]+[('p',a,b,i) for a,b in pairs for i in range(1,n)]
    idx={s:i for i,s in enumerate(states)}
    q=[[F(0) for _ in states] for _ in states]
    for a in range(k):
        for b in range(k):
            if a==b:continue
            target=('p',a,b,1) if a<b else ('p',b,a,n-1)
            q[idx[('f',a)]][idx[target]]=mu[a][b]
    for a,b in pairs:
        for i in range(1,n):
            source=idx[('p',a,b,i)]
            lo=('f',a) if i==1 else ('p',a,b,i-1)
            hi=('f',b) if i==n-1 else ('p',a,b,i+1)
            for target in (lo,hi):q[source][idx[target]]=d*(profile[i-1] if profile is not None else F(i*(n-i),n))
    for i,row in enumerate(q):row[i]=-sum(row)
    return states,idx,q

def entry_product(q,r,i,j):return sum(q[i][t]*r[t][j] for t in range(len(q)))

def main():
    checks=0
    for k in range(2,7):
        mu=[[F(2+a+3*b,11) for b in range(k)] for a in range(k)]
        nu=[[F(5+2*a+b,13) for b in range(k)] for a in range(k)]
        for n in range(2,11):
            states,idx,q=model(k,n,mu,F(2,3))
            _,_,r=model(k,n,nu,F(5,7))
            assert all(sum(row)==0 for row in q+r)
            for a in range(k):
                for b in range(k):
                    if a==b:continue
                    target=('f',b) if n==2 else (('p',a,b,2) if a<b else ('p',b,a,n-2))
                    i,j=idx[('f',a)],idx[target]
                    assert q[i][j]==r[i][j]==0
                    bracket=entry_product(q,r,i,j)-entry_product(r,q,i,j)
                    expected=(F(5,7)*mu[a][b]-F(2,3)*nu[a][b])*F(n-1,n)
                    assert bracket==expected,(k,n,a,b,bracket,expected)
                    checks+=1
    print(f'PASS: {checks} exact commutator coordinates; all matrices have row sums zero.')


def mm(a,b):
    n=len(a)
    return [[sum(a[i][h]*b[h][j] for h in range(n)) for j in range(n)] for i in range(n)]

def add(a,b):return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(c,a):return [[c*x for x in row] for row in a]
def sub(a,b):return add(a,scale(-1,b))
def bracket(a,b):return sub(mm(a,b),mm(b,a))
def mv(a,v):return [sum(x*y for x,y in zip(row,v)) for row in a]

def reduce_vector(v,basis):
    v=list(v)
    for p,row in sorted(basis.items()):
        if v[p]:
            c=v[p]
            v=[x-c*y for x,y in zip(v,row)]
    return v

def insert_vector(v,basis):
    v=reduce_vector(v,basis)
    p=next((i for i,x in enumerate(v) if x),None)
    if p is None:return None
    c=v[p]
    v=[x/c for x in v]
    basis[p]=v
    return v

def reachable_basis(d,k):
    n=len(d)
    basis={}
    queue=[]
    for a in range(k):
        v=insert_vector([F(i==a) for i in range(n)],basis)
        if v is not None:queue.append(v)
    while queue:
        v=insert_vector(mv(d,queue.pop()),basis)
        if v is not None:queue.append(v)
    assert all(not any(reduce_vector(mv(d,v),basis)) for v in basis.values())
    return basis

def all_columns_in(a,basis):
    return all(not any(reduce_vector(col,basis)) for col in zip(*a))

def envelope_checks():
    cases=0
    for k in range(2,5):
        zero=[[F(0) for _ in range(k)] for _ in range(k)]
        mu=[[F(2+a+3*b,7) for b in range(k)] for a in range(k)]
        for n in range(2,5):
            profiles=[None,[F((-1)**i*(i+1)) for i in range(n-1)],
                      [F(0 if i%2==0 else i+1) for i in range(n-1)]]
            for profile in profiles:
                states,idx,d=model(k,n,zero,F(1),profile)
                _,_,m=model(k,n,mu,F(0),profile)
                basis=reachable_basis(d,k)
                assert all_columns_in(m,basis)
                vectors=list(basis.values())
                size=len(d)
                # Arbitrary image-ideal elements, without imposing zero row sums.
                x=[[F(j+1)*vectors[j%len(vectors)][i] for j in range(size)]
                   for i in range(size)]
                y=[[F(2-j)*vectors[(j+1)%len(vectors)][i] for j in range(size)]
                   for i in range(size)]
                a=add(scale(F(2),d),x)
                b=add(scale(F(-3),d),y)
                c=bracket(a,b)
                assert all_columns_in(c,basis)
                assert all_columns_in(bracket(a,c),basis)
                # Rank-one extraction on a full concrete matrix.
                u,v=idx[('f',0)],idx[('p',0,1,1)]
                e=[[F(0) for _ in range(size)] for _ in range(size)]
                e[u][v],e[u][u]=F(1),F(-1)
                coeff=a[v][u]-a[u][u]
                assert mm(e,e)==scale(F(-1),e)
                assert mm(mm(e,a),e)==scale(coeff,e)
                c1=bracket(e,a)
                c2=bracket(e,c1)
                assert mm(e,a)==sub(scale(F(1,2),sub(c1,c2)),scale(coeff,e))
                cases+=1
    print(f'PASS: {cases} exact Krylov-envelope and rank-one cases, including signed and zero drift profiles.')

if __name__=='__main__':
    main()
    envelope_checks()
