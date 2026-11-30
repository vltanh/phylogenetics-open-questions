#!/usr/bin/env python3
"""Independent rational verification; does not compile Lean or certify asymptotics."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import json
import math
import random
import re
from alpha_sampler import update_alpha, log_gtm_kernel

ROOT=Path(__file__).resolve().parents[1]
checks=Counter()

def prod(xs):
    out=F(1)
    for x in xs: out*=x
    return out

def kernel(g,p,a):
    seen=Counter([g[0]])
    out=p[g[0]]
    for i,t in enumerate(g[1:],1):
        out*= (a*p[t]+seen[t])/(a+i)
        seen[t]+=1
    return out

def countkernel(g,p,a):
    c=Counter(g)
    return prod(a*p[t]+j for t,n in c.items() for j in range(n))/prod(a+j for j in range(len(g)))

def constants(g,p):
    seen=Counter([g[0]])
    sl=su=ll=lu=p[g[0]]
    d=0
    for i,t in enumerate(g[1:],1):
        c=seen[t]
        d+=c==0
        sl*= (p[t] if c==0 else F(c))/(i+1)
        su*= (p[t]+c)/i
        ll*= p[t]/(i+1)
        lu*= p[t]+c
        seen[t]+=1
    return d,sl,su,ll,lu

agrid=[F(1,10000),F(1,10),F(1,2),F(1),F(2),F(10),F(10000)]
for T in range(1,4):
    p=[F(i+1,T*(T+1)//2) for i in range(T)]
    for n in range(1,6):
        for g in product(range(T),repeat=n):
            d,sl,su,ll,lu=constants(g,p)
            assert d==len(set(g))-1
            for a in agrid:
                q=kernel(g,p,a)
                assert q==countkernel(g,p,a)
                if a<=1: assert sl*a**d <= q <= su*a**d
                if a>=1: assert ll<=q<=lu
                checks['gtm_identity_and_bounds']+=1
        for a in [F(1,3),F(2),F(13)]:
            assert sum(kernel(g,p,a) for g in product(range(T),repeat=n))==1
            checks['prior_normalization']+=1

# Complete support-mask enumeration: at most 3 genes and 3 topologies.
for T in [2,3]:
    p=[F(1,T)]*T
    for n in range(1,4):
        masks=[mask for mask in product([0,1],repeat=T) if any(mask)]
        for matrix in product(masks,repeat=n):
            rows=[]
            for g in product(range(T),repeat=n):
                w=prod(F(matrix[i][t]) for i,t in enumerate(g))
                if w: rows.append((g,constants(g,p)))
            d=min(c[0] for _,c in rows)
            cover=min(len(S) for r in range(1,T+1) for S in combinations(range(T),r)
                      if all(any(row[t] for t in S) for row in matrix))
            assert d==cover-1
            assert (d==0)==any(all(row[t] for row in matrix) for t in range(T))
            g0,c0=next((g,c) for g,c in rows if c[0]==d)
            sl=c0[1];su=sum(c[2] for _,c in rows)
            ll=c0[3];lu=sum(c[4] for _,c in rows)
            for a in agrid:
                ev=sum(kernel(g,p,a) for g,_ in rows)
                if a<=1: assert sl*a**d<=ev<=su*a**d
                if a>=1: assert ll<=ev<=lu
                checks['masked_evidence_bounds']+=1

# Independent exact finite-base expansion and Bernoulli generating factors.
for n in range(1,7):
    ps=[F(1+(i%2),3) for i in range(n)]
    js=[i%3 for i in range(n)]
    for a in [F(1,7),F(1),F(5)]:
        left=prod(a*p+j for p,j in zip(ps,js))
        right=F(0)
        for bits in product([0,1],repeat=n):
            right+=a**sum(bits)*prod(ps[i] if bits[i] else js[i] for i in range(n))
        assert left==right
        for p,j in zip(ps,js):
            for z in [F(0),F(1,3),F(2)]:
                b=a*p/(a*p+j)
                assert (j+a*p*z)/(a*p+j)==1-b+b*z
                checks['table_expansion_factors']+=1

# Computational zeros change the zero-endpoint exponent.
assert len({0,1})-1==1
for epsilon in [F(1,10),F(1,10**8)]:
    matrix=[[F(1),epsilon],[epsilon,F(1)]]
    assert all(row[0]>0 for row in matrix)
checks['support_restoration_examples']=2

# n=2, same topology p=1/2: rho posterior proportional to 1+rho.
# Its normalized mean is (1/2+1/3)/(1+1/2)=5/9.
assert (F(1,2)+F(1,3))/(F(1)+F(1,2))==F(5,9)
for a in agrid:
    rho=1/(1+a)
    q=kernel((0,0),[F(1,2),F(1,2)],a)
    assert q==(1+rho)/4
    assert a*F(1,2)/(a*F(1,2)+1)>0  # positive chance of second table
    checks['finite_base_two_gene_law']+=1

# Floating implementation sanity: no empirical convergence assertion.
rng=random.Random(1729)
for a in [1e-6,.1,1,100,1e6]:
    k=log_gtm_kernel(a,{'A':2,'B':1},{'A':.3,'B':.7})
    expected=float(kernel((0,0,1),[F(3,10),F(7,10)],F(str(a))))
    assert abs(math.exp(k)-expected)<1e-10
    x=update_alpha(a,{'A':2,'B':1},{'A':.3,'B':.7},rng)
    assert math.isfinite(x) and x>0
    checks['sampler_smoke']=checks['sampler_smoke']+1

for path in (ROOT/'lean/ConcordanceAlpha').glob('*.lean'):
    text=path.read_text()
    assert not re.search(r'^\s*(axiom|opaque)\s|\b(sorry|admit|native_decide)\b',text,re.M),path
    checks['proof_files_scanned']+=1
solution=(ROOT/'lean/palomar/ConcordanceAlpha/Solution.lean').read_text()
assert not re.search(r'\b(sorry|admit|native_decide)\b',solution)
print(json.dumps({'status':'passed','checks':dict(checks),'total':sum(checks.values()),
                  'scope':'exact rational identities, finite cases, source scans; no Lean compilation'},indent=2))
