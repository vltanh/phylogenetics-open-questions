#!/usr/bin/env python3
"""Independent finite checks; these computations are not substitutes for the proof.

All probabilities, empirical-type events, latent mixtures, determinants and risk
comparisons in the Bernoulli boundary test use exact rational arithmetic.
Only Hellinger affinities use 70-digit decimal square roots.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, comb
from pathlib import Path
import json
import random

COUNTS = Counter()

def require(value, category):
    assert value, category
    COUNTS[category] += 1

def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)

def aff(p, q):
    return sum((dec(x*y).sqrt() for x,y in zip(p,q)), Decimal(0))

def law_l1(p,q):
    return sum((abs(x-y) for x,y in zip(p,q)), F(0))

def block(weights, kernels, length):
    return {x: sum(w * prod(kernel[a] for a in x)
                   for w,kernel in zip(weights,kernels))
            for x in product(range(len(kernels[0])),repeat=length)}

def prod(xs):
    ans=F(1)
    for x in xs:
        ans*=x
    return ans

def finite_experiments():
    kernels=[(F(1),F(0)),(F(1,3),F(2,3)),(F(0),F(1))]
    truths=[(F(3,4),F(1,4),F(0)),(F(1,2),F(1,4),F(1,4)),(F(1),F(0),F(0))]
    alternatives=[(F(0),F(1,4),F(3,4)),(F(0),F(0),F(1)),(F(1,8),F(1,8),F(3,4))]
    for w in truths:
        for counts in [(1,1),(2,1),(1,2),(2,2)]:
            lengths=[1,2]
            laws=[block(w,kernels,l) for l in lengths]
            qlaws=[[block(v,kernels,l) for l in lengths] for v in alternatives]
            site=list(block(w,kernels,1).values())
            qsites=[list(block(v,kernels,1).values()) for v in alternatives]
            delta=min(law_l1(site,qsite) for qsite in qsites)
            require(delta>0,'positive_marginal_gaps')
            all_groups=[list(product(law,repeat=c)) for law,c in zip(laws,counts)]
            fibres={}
            risks={F(1):F(0),F(1,2):F(0)}
            all_mass=F(0)
            for x in product(*all_groups):
                p=prod(law[z] for law,xj in zip(laws,x) for z in xj)
                qs=[prod(law[z] for law,xj in zip(qs,x) for z in xj) for qs in qlaws]
                all_mass+=p
                code=tuple(tuple(sorted(Counter(xj).items())) for xj in x)
                current=(p,tuple(qs))
                require(code not in fibres or fibres[code]==current,'type_likelihood_invariance')
                fibres[code]=current
                for a in risks:
                    if any(a*a*p<=q for q in qs):
                        risks[a]+=p
            require(all_mass==1,'product_law_normalization')
            T=prod(F(c+1)**len(law) for c,law in zip(counts,laws))
            require(len(fibres)<=T,'empirical_type_count')
            N=sum(counts)
            rho=max(prod_decimal([aff(list(p.values()),list(q.values()))**c
                                  for p,q,c in zip(laws,qs,counts)]) for qs in qlaws)
            for a,risk in risks.items():
                require(dec(risk)<=dec(T/a)*rho+Decimal('1e-60'),'heterogeneous_affinity_risk')
                require(risk<=T*(1-delta*delta/8)**N/a,'marginal_risk_bound')
            for p,qs in zip(laws,zip(*qlaws)):
                for q in qs:
                    z=list(p.values());v=list(q.values())
                    require(dec(law_l1(z,v)**2)<=8*(1-aff(z,v))+Decimal('1e-60'),'hellinger_l1')

def prod_decimal(xs):
    ans=Decimal(1)
    for x in xs: ans*=x
    return ans

def open_parameter_boundary():
    # Candidate Bernoulli success probability theta ranges over (0,1/4).
    # The true parameter is 3/4. The candidate supremum may not be attained.
    # Optimization for each type is exact: theta=min(k/N,1/4), with endpoint exclusion.
    for n in [1,2,3,4,5,10,20,40,80,120,200]:
        for a in [F(1),F(1,2),F(1,4)]:
            risk=F(0)
            for k in range(n+1):
                p=F(3,4)**k*F(1,4)**(n-k)
                theta=min(F(k,n),F(1,4))
                q=theta**k*(1-theta)**(n-k)
                attained=0<theta<F(1,4)
                event=q>a*a*p or (q==a*a*p and attained)
                if event: risk+=comb(n,k)*p
            bound=F((n+1)**2)*(F(7,8)**n)/a
            require(risk<=bound,'open_parameter_nonattainment')

def integrated_loci():
    # Exact continuous mixing density alpha*u^(alpha-1), 0<=u<=1.
    for alpha in range(1,5):
        for length in range(1,9):
            law={x:F(alpha*factorial(alpha+sum(x)-1)*factorial(length-sum(x)),
                     factorial(alpha+length)) for x in product([0,1],repeat=length)}
            require(sum(law.values())==1,'continuous_latent_total')
            require(sum(v for x,v in law.items() if x[0]==1)==F(alpha,alpha+1),
                    'continuous_latent_first_marginal')
            require(sum(v for x,v in law.items() if x[0]==0)==F(1,alpha+1),
                    'continuous_latent_first_marginal')

def determinant(M):
    a=[list(row) for row in M];d=F(1)
    for j in range(len(a)):
        pivot=next((i for i in range(j,len(a)) if a[i][j]),None)
        if pivot is None:return F(0)
        if pivot!=j:a[j],a[pivot]=a[pivot],a[j];d=-d
        v=a[j][j];d*=v
        for i in range(j+1,len(a)):
            f=a[i][j]/v
            for k in range(j+1,len(a)):a[i][k]-=f*a[j][k]
    return d

def certificates():
    rng=random.Random(20261129)
    for dim in [2,3,4]:
        for _ in range(80):
            x=[rng.randrange(0,16) for _ in range(dim*dim)]
            y=[rng.randrange(0,16) for _ in range(dim*dim)]
            p=[F(a,sum(x)) for a in x];q=[F(a,sum(y)) for a in y]
            P=[p[i*dim:(i+1)*dim] for i in range(dim)]
            Q=[q[i*dim:(i+1)*dim] for i in range(dim)]
            require(abs(determinant(P)-determinant(Q))<=dim*factorial(dim)*law_l1(p,q),
                    'determinant_lipschitz')
    # All disjoint/overlapping event pairs on a three-point alphabet.
    for den in range(2,9):
        for a in range(den+1):
            for b in range(den-a+1):
                p=[F(a,den),F(b,den),F(den-a-b,den)]
                q=[F(1,3)]*3
                subsets=[{i for i in range(3) if mask>>i&1} for mask in range(8)]
                for s,t in product(subsets,repeat=2):
                    if sum(q[i] for i in s)==sum(q[i] for i in t):
                        require(abs(sum(p[i] for i in s)-sum(p[i] for i in t))<=law_l1(p,q),
                                'sharp_symmetry_separation')
    # Explicit ultrametric JC four-taxon law; this is a noncoalescent limit witness,
    # not a numerical proof of generic MSC rank.
    for states in [2,4]:
        def transition(a,b,diag):return diag if a==b else (1-diag)/(states-1)
        p={x:sum(F(1,states)*transition(u,v,F(1,2))*
                 transition(u,x[0],F(3,4))*transition(u,x[1],F(3,4))*
                 transition(v,x[2],F(3,4))*transition(v,x[3],F(3,4))
                 for u in range(states) for v in range(states))
           for x in product(range(states),repeat=4)}
        require(sum(p.values())==1,'JC_limit_normalization')
        pairs=list(product(range(states),repeat=2))
        flats=[]
        for order in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
            mat=[]
            for left in pairs:
                row=[]
                for right in pairs:
                    z=[0]*4
                    for i,a in zip(order,left+right):z[i]=a
                    row.append(p[tuple(z)])
                mat.append(row)
            flats.append(determinant(mat))
        require(flats[0]==0 and flats[1]!=0 and flats[2]!=0,'JC_limit_split_certificates')

def main():
    with localcontext() as ctx:
        ctx.prec=70
        finite_experiments();open_parameter_boundary();integrated_loci();certificates()
    report={'checks':dict(sorted(COUNTS.items())),'total':sum(COUNTS.values()),
            'arithmetic':'exact rational, with 70-digit affinity checks',
            'lean_compiled':False}
    print(json.dumps(report,indent=2))
    (Path(__file__).parent/'results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
