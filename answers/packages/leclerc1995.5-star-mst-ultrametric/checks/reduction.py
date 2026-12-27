#!/usr/bin/env python3
"""Exact rational star-MST reduction; no optimizer or NP-hardness proof is implemented."""
from fractions import Fraction as F
import argparse,json

def matrix(n,values):
    out=[[F(0) for _ in range(n)] for _ in range(n)]
    it=iter(values)
    for i in range(n):
        for j in range(i+1,n):out[i][j]=out[j][i]=F(next(it))
    return out

def validate(d):
    n=len(d)
    assert all(len(r)==n for r in d)
    assert all(d[i][i]==0 for i in range(n))
    assert all(d[i][j]==d[j][i] and d[i][j]>=0 for i in range(n) for j in range(n))

def ultra(u):
    n=len(u)
    return all(u[i][j] <= max(u[i][k],u[k][j]) for i in range(n) for j in range(n) for k in range(n))

def fourpoint(t):
    n=len(t)
    return all(t[i][j]+t[k][l] <= max(t[i][k]+t[j][l],t[i][l]+t[j][k])
               for i in range(n) for j in range(n) for k in range(n) for l in range(n))

def triangle(t):
    n=len(t)
    return all(t[i][j]<=t[i][k]+t[k][j] for i in range(n) for j in range(n) for k in range(n))

def extend(u,r=F(3)):
    n=len(u)
    return [[F(0)]+[F(r)]*n]+[[F(r)]+list(row) for row in u]

def normalize(d,B=None):
    validate(d)
    if B is None:B=max([F(1)]+[x for row in d for x in row])
    B=F(B);assert B>0 and all(x<=B for row in d for x in row)
    v=[[F(0) if i==j else F(4)+d[i][j]/B for j in range(len(d))] for i in range(len(d))]
    return extend(v),B

def recover(t,B):
    B=F(B);n=len(t)-1
    return [[F(0) if i==j else B*(max(F(4),min(F(5),t[i+1][j+1]))-4)
             for j in range(n)] for i in range(n)]

def cost(d,u,w=None):
    n=len(d)
    return sum((F(1) if w is None else w[i][j])*(u[i][j]-d[i][j])**2
               for i in range(n) for j in range(n))

def star_feasible(t):
    n=len(t)
    return (all(t[0][i]==3 for i in range(1,n)) and
            all(t[i][j]>=3 for i in range(1,n) for j in range(i+1,n)) and
            triangle(t) and fourpoint(t))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',help='JSON symmetric nonnegative matrix with zero diagonal; entries may be rational strings')
    p.add_argument('--recover',action='store_true',help='Input is a feasible extended matrix; also give --bound')
    p.add_argument('--bound',type=F)
    a=p.parse_args()
    with open(a.input) as f:d=[[F(x) for x in row] for row in json.load(f)]
    if a.recover:
        assert a.bound and a.bound>0,'--bound must be positive'
        validate(d);assert star_feasible(d),'Input fails exact feasibility check'
        print(json.dumps({'recovered':[[str(x) for x in r] for r in recover(d,a.bound)]},indent=2))
    else:
        t,B=normalize(d,a.bound)
        print(json.dumps({'bound':str(B),'squared_loss_scale':str(1/B**2),
                          'matrix':[[str(x) for x in r] for r in t]},indent=2))
if __name__=='__main__':main()
