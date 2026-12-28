#!/usr/bin/env python3
"""Exact rational checks using full vertex-state enumeration (no pruning formula).
Checks comb contractions, positive commuting finite differences, and exact
interpolation from nonsingular tree laws. No Lean compilation is performed.
"""
from fractions import Fraction as F
from itertools import product
import json
C = dict(tree_likelihoods=0, vertex_assignments=0, tensor_coordinates=0,
         positive_commuting_families=0, finite_difference_expansions=0,
         nonsingular_interpolations=0)
def prod(xs):
    v=F(1)
    for x in xs: v*=x
    return v

def basis(w):
    pi=[x*x for x in w]; assert sum(pi)==1
    a=max(range(len(w)),key=lambda i:w[i])
    pole=[1/w[a] if i==a else 1/(1+w[a]) for i in range(len(w))]
    f=[[F(i==j)/w[j]-w[j]*pole[i] for i in range(len(w))] for j in range(len(w)) if j!=a]
    return pi,f

def graph(n):
    e=[]
    for i in range(n-2): e.extend([(i,n-1+i,i),(i,i+1,None)])
    return e+[(n-2,2*n-3,n-2),(n-2,2*n-2,n-1)]

def raw_law(pi,n,matrices):
    k=len(pi); edges=graph(n)
    out={x:F(0) for x in product(range(k),repeat=n)}
    for z in product(range(k),repeat=2*n-1):
        v=pi[z[0]]
        for (a,b,_),m in zip(edges,matrices): v*=m[z[a]][z[b]]
        out[z[n-1:]]+=v
    C['tree_likelihoods']+=1; C['vertex_assignments']+=k**(2*n-1)
    return out

def fv(f,m,a): return F(1) if m is None else f[m][a]
def mode_matrix(pi,f,m):
    return [[pi[b]*fv(f,m,a)*fv(f,m,b) for b in range(len(pi))] for a in range(len(pi))]
def refresh(pi): return [list(pi) for _ in pi]
def add(a,b,t): return [[x+t*y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def matmul(a,b):
    return [[sum(a[i][r]*b[r][j] for r in range(len(a))) for j in range(len(a))] for i in range(len(a))]
def good(pi,ms):
    k=len(pi)
    for m in ms:
        assert all(x>0 for row in m for x in row) and all(sum(row)==1 for row in m)
        assert all(sum(pi[a]*m[a][b] for a in range(k))==pi[b] for b in range(k))
        assert all(pi[a]*m[a][b]==pi[b]*m[b][a] for a,b in product(range(k),repeat=2))
    assert all(matmul(a,b)==matmul(b,a) for a,b in product(ms,repeat=2))
    C['positive_commuting_families']+=1

def det(m):
    a=[list(r) for r in m]; d=F(1)
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None: return F(0)
        if j!=i: a[i],a[j]=a[j],a[i]; d=-d
        p=a[i][i]; d*=p
        for j in range(i+1,len(a)):
            q=a[j][i]/p
            for r in range(i,len(a)): a[j][r]-=q*a[i][r]
    return d

def edge_modes(ms): return [0 if i is None else ms[i] for _,_,i in graph(len(ms))]
def comb_check(pi,f,ms,pair=False):
    n=len(ms); k=len(pi)
    actual=raw_law(pi,n,[mode_matrix(pi,f,m) for m in edge_modes(ms)])
    q=sum(pi[a]*f[0][a]**2 for a in range(k)); coeff=q
    for m in ms[1:-2]: coeff*=sum(pi[a]*f[0][a]**2*fv(f,m,a) for a in range(k))
    if n>=3: coeff*=sum(pi[a]*f[0][a]*fv(f,ms[-2],a)*fv(f,ms[-1],a) for a in range(k))
    if pair: assert coeff==q**(n-1) and q!=1
    else: assert coeff!=0
    for x,v in actual.items():
        assert v==coeff*prod(pi[a]*fv(f,m,a) for m,a in zip(ms,x))
        C['tensor_coordinates']+=1

def difference_check(pi,f,ms):
    n=len(ms); modes=edge_modes(ms); active=[e for e,m in enumerate(modes) if m is not None]
    radius={m:F(1)/(2*(1+sum(abs(x) for x in f[m]))**2) for m in modes if m is not None}
    pure=raw_law(pi,n,[mode_matrix(pi,f,m) for m in modes]); out={x:F(0) for x in pure}
    for bs in product([False,True],repeat=len(active)):
        matrices=[refresh(pi) for _ in modes]; coeff=F(1)
        for e,b in zip(active,bs):
            m=modes[e]; eps=radius[m]; coeff*=1/eps if b else -1/eps
            if b: matrices[e]=add(refresh(pi),mode_matrix(pi,f,m),eps)
        good(pi,matrices); law=raw_law(pi,n,matrices); assert sum(law.values())==1
        for x in out: out[x]+=coeff*law[x]
    assert out==pure
    C['finite_difference_expansions']+=1; C['tensor_coordinates']+=len(pure)

def regularization_check(pi,f):
    n=3; matrices=[]
    for e,m in enumerate(edge_modes([0,0,1])):
        eps=F(1)/(2*(1+sum(abs(x) for x in f[m]))**2)
        matrices.append(add(refresh(pi),mode_matrix(pi,f,m),eps if e%2 else 0))
    good(pi,matrices); assert any(det(m)==0 for m in matrices)
    old=raw_law(pi,n,matrices); out={x:F(0) for x in old}; degree=len(matrices)
    ts=[F(i+1,degree+2) for i in range(degree+1)]
    for t in ts:
        ms=[[[ (1-t)*m[a][b]+t*F(a==b) for b in range(len(pi))]
             for a in range(len(pi))] for m in matrices]
        good(pi,ms); assert all(det(m)!=0 for m in ms)
        law=raw_law(pi,n,ms); coeff=prod(-s/(t-s) for s in ts if s!=t)
        for x in out: out[x]+=coeff*law[x]
    assert out==old
    C['nonsingular_interpolations']+=1; C['tensor_coordinates']+=len(out)

def main():
    families=[[F(1,3),F(2,3),F(2,3)],[F(1,2)]*4,[F(1,5),F(2,5),F(2,5),F(4,5)]]
    for w in families:
        pi,f=basis(w)
        for ms in ([0,0,1],[0,None,1,0],[0,1,0,1]): comb_check(pi,f,ms)
        if len(pi)==3:
            for ms in ([0,None,1,0,1],[0,1,None,1,0]): comb_check(pi,f,ms)
        contrast=[1/pi[0],-1/pi[1]]+[F(0)]*(len(pi)-2)
        for n in (2,3,4): comb_check(pi,[contrast],[0]+[None]*(n-2)+[0],pair=True)
        difference_check(pi,f,[0,0,1]); regularization_check(pi,f)
    pi,f=basis(families[0]); difference_check(pi,f,[0,None,1,0])
    print(json.dumps(dict(status='passed',arithmetic='exact rational',
        engine='full vertex-state enumeration',**C,lean_compilation='not run'),indent=2))
if __name__=='__main__': main()
