#!/usr/bin/env python3
"""Independent exact checks. These do not replace Lean compilation."""
from fractions import Fraction as F
from itertools import product
from math import comb,prod
from pathlib import Path
import json
import sympy as s
from exact_test import REPS,fit_correlations,statistic_from_splits,exact_test

checked=0
for r in product((F(1,4),F(1,2),F(3,4)),repeat=3):
    p={}; m={}; cells={}
    for j,rep in enumerate(REPS):
        for o in (-1,1):
            x=tuple(o*z for z in rep)
            latent={h:F(1,2)*prod((1+ri*h*xi)/2 for ri,xi in zip(r,x)) for h in (-1,1)}
            p[j,o]=sum(latent.values())
            m[j,o]=sum(h*w for h,w in latent.items())/p[j,o]
            for i in range(3):
                for a,b in product((-1,1),repeat=2):
                    cells[j,o,i,a,b]=latent[a]/p[j,o] if x[i]==b else F(0)
    assert sum(p.values())==1
    for j in range(4):assert p[j,1]==p[j,-1]
    q=[2*p[j,1] for j in range(4)]
    d=[q[j]*F((j%3)-1,3) for j in range(4)]
    freq={(j,o):(q[j]+o*d[j])/2 for j in range(4) for o in (-1,1)}
    M=sum(freq[j,o]*m[j,o] for j in range(4) for o in (-1,1))
    B=[sum(freq[j,o]*o*REPS[j][i] for j in range(4) for o in (-1,1)) for i in range(3)]
    Q=F(0)
    for i in range(3):
        for a,b in product((-1,1),repeat=2):
            obs=sum(freq[j,o]*cells[j,o,i,a,b] for j in range(4) for o in (-1,1))
            expected=(1+a*b*r[i])/4
            assert obs==(1+a*M+b*B[i]+a*b*r[i])/4
            Q+=(obs-expected)**2/expected
    reduced=sum((M*M+bi*bi-2*ri*M*bi)/(1-ri*ri) for ri,bi in zip(r,B))
    assert Q==reduced
    coeff=sum(m[j,1]*REPS[j][1]*REPS[j][2] for j in range(4))/4
    D=[4*qj for qj in q]
    expected=-2*prod(r)*prod(1-ri*ri for ri in r)/prod(D)
    assert coeff==expected and coeff<0
    checked+=1

a,b,c=s.symbols('a b c',positive=True)
D=[1+a*b*x+ a*c*y+b*c*x*y for _,x,y in REPS]
ms=[(a+b*x+c*y+a*b*c*x*y)/dd for (_,x,y),dd in zip(REPS,D)]
coef=(ms[0]-ms[1]-ms[2]+ms[3])/4
assert s.factor(coef+2*a*b*c*(1-a*a)*(1-b*b)*(1-c*c)/prod(D))==0

A=s.Matrix([[s.Rational(67,49),s.Rational(5,147),s.Rational(5,147),-s.Rational(16,147)],
 [s.Rational(5,147),s.Rational(67,49),s.Rational(5,147),-s.Rational(16,147)],
 [s.Rational(5,147),s.Rational(5,147),s.Rational(67,49),-s.Rational(16,147)],
 [-s.Rational(16,147),-s.Rational(16,147),-s.Rational(16,147),s.Rational(4,49)]])
C=s.eye(4)*s.Rational(3,4)+s.ones(4)*s.Rational(1,4)
x=s.symbols('lambda')
assert s.factor((A*C).charpoly(x).as_expr()-(x-1)**2*(28*x*x-58*x+3)/28)==0
assert s.trace(A*C)==s.Rational(57,14)
assert 2*s.trace(A*C*A*C)==s.Rational(1191,98)
H=s.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
assert H.T*C.inv()*H==s.diag(s.Rational(16,7),s.Rational(16,3),s.Rational(16,3),s.Rational(16,3))

totals=(7,3,3,3); corr=fit_correlations(totals)
scores={}
for split in product(*(range(t+1) for t in totals)):
    score=statistic_from_splits(totals,split,corr)
    mass=prod(comb(t,k) for t,k in zip(totals,split))
    scores[score]=scores.get(score,0)+mass
assert sum(scores.values())==2**sum(totals)
tail=0; pvalues=[]
for score,mass in sorted(scores.items(),reverse=True):
    tail+=mass
    pvalues.append((F(tail,2**sum(totals)),mass))
for alpha in (F(1,100),F(1,20),F(1,10),F(1,2)):
    rejection=F(sum(m for p,m in pvalues if p<=alpha),2**sum(totals))
    assert rejection<=alpha

out={'exact_positive_rate_models':checked,
     'symbolic_cubic_coefficient':'passed',
     'spectral_factor':'(lambda-1)^2*(28*lambda^2-58*lambda+3)/28',
     'gaussian_mean':'57/14','gaussian_variance':'1191/98',
     'conditional_stratum_splits':512,'conditional_mass':'1',
     'conditional_size_checks':'passed (1%,5%,10%,50%)',
     'example':exact_test([6,1,2,1,1,2,0,3]),
     'lean_compiled':False}
Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
