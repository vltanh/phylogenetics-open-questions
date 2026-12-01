#!/usr/bin/env python3
"""Exact continuous-endpoint Fisher LDA on rational carriers and finite metric trees.

No grid or floating-point optimization is used. Each clipping cell is reduced to
one of two 3-variable convex quadratic programs. KKT active sets are exhausted;
linear systems and remaining feasibility are solved over fractions.Fraction.
Classical convex-QP attainment/KKT sufficiency justify completeness; this
reference implementation is not a formally verified compiler refinement.
"""
from __future__ import annotations
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
import json


def dot(a, b):
    return sum((x*y for x,y in zip(a,b)), F(0))


def gaussian(equations, n):
    """Return particular point and nullspace basis, or None (inconsistent)."""
    a = [[F(x) for x in row] + [F(rhs)] for row,rhs in equations]
    pivots=[]; k=0
    for j in range(n):
        r=next((r for r in range(k,len(a)) if a[r][j]), None)
        if r is None: continue
        a[k],a[r]=a[r],a[k]
        z=a[k][j]; a[k]=[v/z for v in a[k]]
        for r in range(len(a)):
            if r!=k and a[r][j]:
                z=a[r][j]; a[r]=[u-z*v for u,v in zip(a[r],a[k])]
        pivots.append(j); k+=1
        if k==len(a): break
    if any(not any(row[:n]) and row[n] for row in a): return None
    free=[j for j in range(n) if j not in pivots]
    p=[F(0)]*n
    for r,j in enumerate(pivots): p[j]=a[r][n]
    basis=[]
    for j in free:
        b=[F(0)]*n; b[j]=F(1)
        for r,i in enumerate(pivots): b[i]=-a[r][j]
        basis.append(b)
    return p,basis


def simplify(ineqs):
    """Remove positive rescalings, retain strongest parallel inequality."""
    found={}
    for a,b in ineqs:
        if not any(a):
            if b>0: return None
            continue
        den=lcm(*(v.denominator for v in a))
        aa=[int(v*den) for v in a]
        g=gcd(*aa); aa=tuple(v//g for v in aa)
        bb=b*den/g
        if aa not in found or bb>found[aa]: found[aa]=bb
    return [(tuple(F(x) for x in a),b) for a,b in found.items()]


def feasible(ineqs, n):
    """Exact Fourier--Motzkin feasibility, with rational witness recovery."""
    rows=simplify(ineqs)
    if rows is None: return None
    if n==0: return []
    def cost(j):
        return sum(a[j]>0 for a,b in rows)*sum(a[j]<0 for a,b in rows)
    j=min(range(n), key=cost)
    pos=[(a,b) for a,b in rows if a[j]>0]
    neg=[(a,b) for a,b in rows if a[j]<0]
    nxt=[(a[:j]+a[j+1:],b) for a,b in rows if a[j]==0]
    for a,b in pos:
        for c,d in neg:
            e=tuple(a[k]/a[j]-c[k]/c[j] for k in range(n) if k!=j)
            nxt.append((e,b/a[j]-d/c[j]))
    v=feasible(nxt,n-1)
    if v is None: return None
    def rem(a): return dot(a[:j]+a[j+1:],v)
    lo=max(((b-rem(a))/a[j] for a,b in pos), default=None)
    hi=min(((b-rem(a))/a[j] for a,b in neg), default=None)
    x=F(0)
    if lo is not None and x<lo: x=lo
    if hi is not None and x>hi: x=hi
    if lo is not None and hi is not None and lo>hi: raise AssertionError('FM witness')
    out=v[:j]+[x]+v[j:]
    assert all(dot(a,out)>=b for a,b in rows)
    return out


def qp_certificate(Q, ell, G, sign):
    """Minimize w'Qw, Gw>=0, ell.w=sign; return rational KKT or None."""
    for k in range(len(G)+1):
        for active in combinations(range(len(G)),k):
            n=4+k
            eq=[]
            for j in range(3):
                eq.append(([2*Q[j][h] for h in range(3)]
                           +[-G[h][j] for h in active]+[-ell[j]], F(0)))
            eq.append((list(ell)+[F(0)]*(k+1),F(sign)))
            for i in active: eq.append((list(G[i])+[F(0)]*(k+1),F(0)))
            sol=gaussian(eq,n)
            if sol is None: continue
            p,basis=sol
            inequalities=[(list(g)+[F(0)]*(k+1),F(0)) for g in G]
            for i in range(k):
                row=[F(0)]*n; row[3+i]=F(1); inequalities.append((row,F(0)))
            reduced=[([dot(a,b) for b in basis],rhs-dot(a,p)) for a,rhs in inequalities]
            pars=feasible(reduced,len(basis))
            if pars is None: continue
            x=[p[i]+sum((t*b[i] for t,b in zip(pars,basis)),F(0)) for i in range(n)]
            w=x[:3]; mu=x[3:3+k]; lam=x[-1]
            cert={'w':w,'active':active,'mu':mu,'lambda':lam,'sign':sign}
            assert verify_kkt(Q,ell,G,cert)
            return cert
    return None


def verify_kkt(Q, ell, G, cert):
    w=cert['w']; active=cert['active']; mu=cert['mu']; lam=cert['lambda']
    return (len(active)==len(mu) and all(0<=i<len(G) for i in active)
        and dot(ell,w)==cert['sign'] and all(dot(g,w)>=0 for g in G)
        and all(v>=0 for v in mu)
        and all(dot(G[i],w)==0 for i in active)
        and all(2*dot(Q[j],w)==sum((u*G[i][j] for i,u in zip(active,mu)),F(0))+lam*ell[j]
                for j in range(3)))


class Moments:
    def __init__(self, values):
        self.x=sorted(F(x) for x in values)
        if not self.x: raise ValueError('both classes must be nonempty')
        self.s=[F(0)]; self.s2=[F(0)]
        for x in self.x: self.s.append(self.s[-1]+x); self.s2.append(self.s2[-1]+x*x)
    def cell(self, al, bh):
        left=bisect_right(self.x,al); right=bisect_left(self.x,bh)
        sums=[F(left),F(len(self.x)-right),self.s[right]-self.s[left]]
        diag=[F(left),F(len(self.x)-right),self.s2[right]-self.s2[left]]
        n=F(len(self.x)); means=[v/n for v in sums]
        Q=[[ (diag[i] if i==j else F(0))-sums[i]*sums[j]/n for j in range(3)] for i in range(3)]
        return means,Q


def fisher(A,B):
    A=[F(x) for x in A]; B=[F(x) for x in B]
    ma=sum(A,F(0))/len(A); mb=sum(B,F(0))/len(B)
    numerator=(ma-mb)**2
    denominator=sum(((x-ma)**2 for x in A),F(0))+sum(((x-mb)**2 for x in B),F(0))
    return numerator,denominator


def clipped(values,a,b): return [min(max(F(x),a),b) for x in values]


def optimize_carrier(A,B):
    """Return maximum over every subsegment of the sample's coordinate span.

    score='infinity' is a zero-scatter positive-contrast certificate. If contrast
    is identically zero, score=0 and endpoints=None; caller separately checks
    whether the strict positive-denominator domain is empty.
    """
    A=[F(x) for x in A]; B=[F(x) for x in B]
    am,bm=Moments(A),Moments(B)
    cuts=sorted(set(A+B)); best=None; cells=0; qps=0
    for i in range(len(cuts)-1):
        for j in range(i,len(cuts)-1):
            al,ah=cuts[i:i+2]; bl,bh=cuts[j:j+2]
            ma,qa=am.cell(al,bh); mb,qb=bm.cell(al,bh)
            ell=[x-y for x,y in zip(ma,mb)]
            Q=[[qa[r][c]+qb[r][c] for c in range(3)] for r in range(3)]
            G=[[1,0,-al],[-1,0,ah],[0,1,-bl],[0,-1,bh],[-1,1,0],[0,0,1]]
            G=[[F(x) for x in g] for g in G]
            cells+=1
            if not any(ell): continue
            for sign in [1,-1]:
                qps+=1
                cert=qp_certificate(Q,ell,G,sign)
                if cert is None: continue
                w=cert['w']; assert w[2]>0
                a,b=w[0]/w[2],w[1]/w[2]
                assert a<b
                value=sum((w[r]*Q[r][c]*w[c] for r in range(3) for c in range(3)),F(0))
                N,D=fisher(clipped(A,a,b),clipped(B,a,b))
                assert N>0 and value==D/N
                result={'score':'infinity' if value==0 else 1/value,
                    'endpoints':[a,b],'cell':[al,ah,bl,bh], 'certificate':cert,
                    'Q':Q,'ell':ell,'G':G,'N':N,'D':D}
                if value==0:
                    result.update(cells=cells,qps=qps); return result
                if best is None or result['score']>best['score']: best=result
    if best is None:
        N,D=fisher(A,B)
        best={'score':F(0),'endpoints':[cuts[0],cuts[-1]] if D else None,'N':N,'D':D}
    best.update(cells=cells,qps=qps)
    return best


def validate_tree_metric(dist):
    n=len(dist)
    if any(len(row)!=n for row in dist): raise ValueError('distance matrix must be square')
    for i in range(n):
        if dist[i][i]!=0: raise ValueError('diagonal')
        for j in range(n):
            if dist[i][j]<0 or dist[i][j]!=dist[j][i]: raise ValueError('symmetry/nonnegativity')
            for k in range(n):
                if dist[i][j]>dist[i][k]+dist[k][j]: raise ValueError('triangle inequality')
    for i,j,k,h in combinations(range(n),4):
        s=sorted([dist[i][j]+dist[k][h],dist[i][k]+dist[j][h],dist[i][h]+dist[j][k]])
        if s[1]!=s[2]: raise ValueError('four-point condition')


def optimize_tree(dist,labels):
    """Global endpoint optimization on the finite sample's entire real-tree hull.

    Input can be a tree pseudometric: repeated observations may have distance 0.
    labels are booleans; True is class A. Output includes an observed-point
    carrier and coordinates of both (possibly non-observed) optimal endpoints.
    """
    d=[[F(x) for x in row] for row in dist]; n=len(d)
    if len(labels)!=n or not any(labels) or all(labels): raise ValueError('two nonempty classes required')
    validate_tree_metric(d)
    best=None; seen=set(); cells=qps=carriers=0
    for u,v in combinations(range(n),2):
        if d[u][v]==0: continue
        t=tuple((d[u][i]+d[u][v]-d[v][i])/2 for i in range(n))
        assert all(0<=x<=d[u][v] for x in t)
        if t in seen: continue
        seen.add(t); carriers+=1
        out=optimize_carrier([t[i] for i in range(n) if labels[i]],
                             [t[i] for i in range(n) if not labels[i]])
        cells+=out.pop('cells'); qps+=out.pop('qps')
        out['carrier']=[u,v]
        if out['score']=='infinity': best=out; break
        if best is None or out['score']>best['score']: best=out
    if best is None: best={'score':F(0),'endpoints':None,'carrier':None}
    strict_domain=any(d[i][j]>0 and labels[i]==labels[j] for i,j in combinations(range(n),2))
    if strict_domain and best['score']==0 and best.get('endpoints') is None:
        u,v=next((i,j) for i,j in combinations(range(n),2) if labels[i]==labels[j] and d[i][j]>0)
        t=[(d[u][i]+d[u][v]-d[v][i])/2 for i in range(n)]
        N,D=fisher([t[i] for i in range(n) if labels[i]],[t[i] for i in range(n) if not labels[i]])
        assert N==0 and D>0
        best.update(carrier=[u,v],endpoints=[F(0),d[u][v]],N=N,D=D)
    best['strict_domain_nonempty']=strict_domain
    best['strict_status']=('undefined' if not strict_domain else
                           'unbounded' if best['score']=='infinity' else 'attained')
    best.update(carriers=carriers,cells=cells,qps=qps)
    return best


def encode(x):
    if isinstance(x,F): return str(x)
    if isinstance(x,dict): return {k:encode(v) for k,v in x.items()}
    if isinstance(x,(tuple,list)): return [encode(v) for v in x]
    return x


if __name__=='__main__':
    # A strict-overlap fixture with a non-observed optimal endpoint.
    A=[F(4),F(8),F(9)]; B=[F(2),F(5),F(8)]
    print(json.dumps(encode(optimize_carrier(A,B)),indent=2))
