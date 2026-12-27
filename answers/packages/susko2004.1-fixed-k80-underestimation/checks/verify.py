#!/usr/bin/env python3
"""Independent exact-rational checks, not a replacement for the Lean proof."""
from fractions import Fraction as F
import json

def kernel(b,c):
    a=(1+b+2*c)/4; d=(1+b-2*c)/4; v=(1-b)/4
    return [[a,d,v,v],[d,a,v,v],[v,v,a,d],[v,v,d,a]]

def score(m,b,c,B,C):
    return ((1+B+2*C)*(-b-2*m*c)/(1+b+2*c)+(1+B-2*C)*(-b+2*m*c)/(1+b-2*c)+2*(1-B)*b/(1-b))/4

def coeffs(m,b,c):
    den=(1+b)**2-4*c*c
    return (2*c*c*(m*(1-b)+b)-b*(1+b))/((1-b)*den),2*c*(b-m*(1+b))/den

mixtures=[[(F(1),F(1))],[(F(1,2),F(0)),(F(1,2),F(2))],
          [(F(1,4),F(0)),(F(1,3),F(1,2)),(F(5,12),F(2))]]
count=0
for M in mixtures:
    assert sum(w for w,r in M)==1 and sum(w*r for w,r in M)==1
    for x in [F(1,3),F(2,3),F(9,10)]:
      for m in [F(1,2),F(1),F(3,2),F(4)]:
        B=sum(w*x**int(4*r) for w,r in M)
        C=sum(w*x**int(4*m*r) for w,r in M)
        for ratio in [1,2,3]:
          b=x**(4*ratio); c=x**int(4*m*ratio)
          A,D=coeffs(m,b,c);S=score(m,b,c,B,C)
          assert A<=0 and D<0
          assert S==A*(B-b)+D*(C-c)
          assert S<=0
          if ratio>1 or len(M)>1: assert S<0
          K=kernel(b,c)
          assert all(sum(row)==1 and min(row)>0 for row in K)
          K2=[[sum(K[i][h]*K[h][j] for h in range(4)) for j in range(4)] for i in range(4)]
          assert K2==kernel(b*b,c*c)
          count+=1
print(json.dumps({'arithmetic':'fractions.Fraction','exact_cases':count,
 'identities':['score decomposition','coefficient signs','strict score beyond truth',
 'row stochasticity','semigroup'],'status':'passed'},indent=2))

# Exercise the unequal-frequency extension in the same independent-check entry point.
from pathlib import Path
import runpy
runpy.run_path(str(Path(__file__).with_name('verify_tn93.py')), run_name='__main__')
