#!/usr/bin/env python3
"""Exact conditional tests and a consistent topology estimator for (2,1,1)."""
from fractions import Fraction as F
from math import comb, log, sqrt
import argparse, json

def law_ab(x,y):
    u=y*(2-x); v=x*y**3
    return (1-u/3-5*v/18,u/6+2*v/9,u/6+v/18)

def law_bc(x,y):
    w=6*y+x*y*y
    return (w/18,w/18,1-w/9)

def coord(q):return 8*q[2]-2*q[1],6*(q[1]-q[2])
def swap(q):return q[1],q[0],q[2]
def near_star(q):
    if not all(v>0 for v in q) or sum(q)!=1:return False
    return all(u>0 and v>0 and v<u**3 for u,v in (coord(q),coord(swap(q))))

def exact_pvalues(a,b):
    m=a+b; den=2**m
    left=F(sum(comb(m,j) for j in range(a+1)),den)
    right=F(sum(comb(m,j) for j in range(a,m+1)),den)
    two=min(F(1),2*min(left,right))
    return left,right,two

def infer(a,b,c,alpha=F(1,20)):
    if min(a,b,c)<0 or a+b+c==0:raise ValueError('Counts must be nonnegative with positive total.')
    if not 0<alpha<1:raise ValueError('alpha must lie strictly between zero and one.')
    n=a+b+c; q=tuple(F(v,n) for v in (a,b,c)); d=F(a-b,n)
    tau=sqrt(2*log(2*n*n)/n)
    estimate='AB' if d>tau else 'AC' if d< -tau else 'BC'
    left,right,two=exact_pvalues(a,b)
    confidence=[t for t,pv in [('AB',left),('AC',right),('BC',two)] if pv>alpha]
    return {'counts':{'AB':a,'AC':b,'BC':c},'loci':n,
      'estimate':estimate,'contrast':str(d),'threshold_float':tau,
      'conditional_pvalues':{'reject_AB':str(left),'reject_AC':str(right),'reject_BC':str(two)},
      'confidence_set':confidence,'confidence_level':str(1-alpha),
      'wrong_outgroup_ml_certificate':near_star(q) and a!=b,
      'saturated_wrong_topology':('AB' if a>b else 'AC') if near_star(q) and a!=b else None,
      'assumptions':'Exact first interspecific coalescence; iid loci; fixed (A,B,C) sampling (2,1,1); finite positive lengths; common pair coalescence rate.'}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ab',type=int);ap.add_argument('ac',type=int);ap.add_argument('bc',type=int)
    ap.add_argument('--alpha',type=F,default=F(1,20))
    a=ap.parse_args();print(json.dumps(infer(a.ab,a.ac,a.bc,a.alpha),indent=2))
