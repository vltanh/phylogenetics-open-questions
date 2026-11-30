#!/usr/bin/env python3
"""Independent exact checks; this is supplementary evidence, not a Lean build."""
from fractions import Fraction as F
from itertools import product
from math import comb
import json
import random
import sympy as sp
from sequential import Evidence, admissible, projected_factors, quartet_scores

checks = {}


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks[name] = checks.get(name, 0) + 1


def null_law(s, t, u):
    p = ((1 - s*t)**2 - u*(s-t)**2) / 8
    m = ((1 + s*t)**2 - u*(s+t)**2) / 8
    return p, m, 1-p-m


def independent_edges(params, split):
    result = {}
    left, right = ((0, 1), (2, 3)) if split == 0 else (
        ((0, 2), (1, 3)) if split == 1 else ((0, 3), (1, 2)))
    for bits in product((0, 1), repeat=5):
        weight = F(1)
        for theta, flip in zip(params, bits):
            weight *= (1-theta)/2 if flip else (1+theta)/2
        leaves = list(bits[:4])
        for i in right:
            leaves[i] ^= bits[4]
        key = tuple(leaves)
        result[key] = result.get(key, F(0)) + weight
    return result


def latent_contrast_law(params, split):
    dist = independent_edges(params, split)
    law = {1: F(0), -1: F(0), 0: F(0)}
    for x, px in dist.items():
        for y, py in dist.items():
            scores = quartet_scores(x, y)
            num = scores[0] - scores[1]
            check('ternary latent outcomes', num in (-4, 0, 4))
            law[num//4] += px * py
    return law[1], law[-1], law[0]


# Symbolic law from all 64 pairs of complement-normalized patterns.
symbols = sp.symbols('q12 q13 q14 q23 q24 q34 q4')
q12,q13,q14,q23,q24,q34,q4 = symbols
patterns = list(product((-1,1), repeat=3))
def mass(x):
    a,b,c=x
    return (1+q12*a+q13*b+q14*c+q23*a*b+q24*a*c+q34*b*c+q4*a*b*c)/8
obs = {-1: 0, 0: 0, 1: 0}
for x in patterns:
    for y in patterns:
        z = (y[2]-x[2])*(x[0]*y[1]-x[1]*y[0])//4
        obs[z] += mass(x)*mass(y)
rho=(1+q4*q4-q14*q14-q23*q23)/4
delta=(q12*q34-q13*q24)/2
for z,wanted in ((1,(rho+delta)/2),(-1,(rho-delta)/2),(0,1-rho)):
    check('symbolic paired law', sp.expand(obs[z]-wanted)==0)

s,t,u=sp.symbols('s t u')
p,m,z=null_law(s,t,u)
for expr in (
    8*p-((1-s*s)*(1-t*t)+(1-u)*(s-t)**2),
    8*m-((1-s*s)*(1-t*t)+(1-u)*(s+t)**2),
    m-p-s*t*(1-u)/2,
    F(1,2)-3*p-m-(s*t*(1-s*t)+u*(s*s+t*t-s*t))/2,
):
    check('symbolic triangle identities',sp.expand(expr)==0)

grid=[F(0),F(1,4),F(1,2),F(3,4),F(1)]
for s,t,u in product(grid,repeat=3):
    p,m,z=null_law(s,t,u)
    check('null triangle grid', min(p,m,z)>=0 and p<=m and 3*p+m<=F(1,2))
    w0,wb,wn=1-6*p-2*m,8*p,2*(m-p)
    check('exact convex coefficients', min(w0,wb,wn)>=0 and w0+wb+wn==1
          and wb/8==p and wb/8+wn/2==m and w0+3*wb/4+wn/2==z)

params_cases=[(F(1,3),F(1,2),F(2,3),F(3,4),F(4,5)),
              (F(1),F(1),F(1),F(1),F(0)),
              (F(1),F(1),F(1),F(1),F(1)),
              (F(0),F(1),F(0),F(1),F(1,2))]
random.seed(7878)
for _ in range(12):
    params_cases.append(tuple(F(random.randrange(1,8),8) for _ in range(5)))
for a,b,c,d,e in params_cases:
    reduced=null_law(a*d,b*c,e*e)
    for split in range(3):
        actual=latent_contrast_law((a,b,c,d,e),split)
        expected=(reduced[1],reduced[0],reduced[2]) if split==0 else (
            reduced if split==1 else null_law(a*d,b*c,F(1)))
        check('actual edge to reduced law',actual==expected)

vertices=[(F(0),F(0),F(1)),(F(1,8),F(1,8),F(3,4)),(F(0),F(1,2),F(1,2))]
factor_vertices=[(0,0,0),(0,0,1),(0,1,1),(0,2,0),(1,1,1),(2,0,1),(6,2,0),(8,0,0)]
for e in factor_vertices:
    check('factor vertices',admissible(e) and all(sum(a*b for a,b in zip(v,e))<=1 for v in vertices))

for n in range(21):
    for P in range(n+1):
        for M in range(n-P+1):
            Z=n-P-M
            e=projected_factors(P,M,Z)
            check('projected factors admissible',admissible(e))
            for v in vertices:
                check('one-step exact supermartingale',sum(a*b for a,b in zip(v,e))<=1)

for n in range(15):
    for P in range(n+1):
        M=n-P
        value=F(sum(comb(n+1,j) for j in range(P+1)),(n+1)*comb(n,P))
        integrated=sum((F(comb(P,i)*comb(M,j)*(-1)**j,i+j+1)
                       for i in range(P+1) for j in range(M+1)),F(0))
        check('mixture formula vs polynomial integral',value==integrated)
        stream=Evidence()
        events=[1]*P+[-1]*M+[0]*3
        random.shuffle(events)
        for event in events:
            stream.update(event)
        check('stream exact mixture recurrence',stream.sign_mixture==value)

# An exact stopping audit over every score history through depth 7.
def hit_probability(p, threshold, horizon, mode='combined'):
    def rec(stream, depth):
        w=stream.value if mode=='combined' else stream.adaptive
        if w>=threshold:
            return F(1)
        if not depth:
            return F(0)
        out=F(0)
        for event,prob in zip((1,-1,0),p):
            if not prob:
                continue
            copy=Evidence(**stream.__dict__)
            copy.update(event)
            out+=prob*rec(copy,depth-1)
        return out
    return rec(Evidence(),horizon)

for law in vertices+[null_law(F(1,3),F(2,3),F(1,2))]:
    for threshold in (F(3,2),F(2),F(4)):
        for mode in ('adaptive','combined'):
            risk=hit_probability(law,threshold,7,mode)
            check('finite horizon exact risk',risk<=1/threshold)

if __name__=='__main__':
    print(json.dumps({'status':'passed','checks':checks,'total':sum(checks.values()),
                      'lean_compilation':'not run'},indent=2))
