#!/usr/bin/env python3
"""Exact O(k) two-coordinate compression of a supplied <=3-lineage chain.
Input JSON is a list of {"g":"1/2","x":"1/2","y":"1/2"} cycle records
or {"edge":"1/2"} ordinary-population records, in backward-time order.
Numbers should be rational strings. Output describes a transition kernel;
it does not reconstruct an unknown species network.
"""
from fractions import Fraction as Q
import argparse,json

def coordinates(g,x,y):
    h=1-g
    return g*g*x+h*h*y+2*g*h, g**3*x**3+h**3*y**3+3*g*g*h*x+3*g*h*h*y

def kernel(a,b):
    K=[[Q(0) for _ in range(7)] for _ in range(7)]
    K[0][0]=b
    for i in range(1,4):
        K[0][i]=(a-b)/2;K[0][i+3]=(2-3*a+b)/6
        K[i][i]=a;K[i][i+3]=1-a;K[i+3][i+3]=Q(1)
    return K

def compress(records):
    a=b=Q(1)
    for record in records:
        if set(record)=={'edge'}:
            x=Q(str(record['edge']))
            if not 0<x<1:raise ValueError('Edge survival must lie strictly between 0 and 1')
            c,d=x,x**3
        elif set(record)=={'g','x','y'}:
            g,x,y=(Q(str(record[z])) for z in ['g','x','y'])
            if not all(0<v<1 for v in [g,x,y]):raise ValueError('Cycle parameters must lie strictly between 0 and 1')
            c,d=coordinates(g,x,y)
        else:raise ValueError('Expected exactly edge, or g/x/y')
        a*=c;b*=d
    S=4*a-2;D=32*b-S**3-12*S
    feasible=0<S<2 and 0<=D<3*S**3 and D<3*S*(2-S)**2
    inverse={'g':'1/2','S':str(S),'D':str(D),'radicand':str(D/(3*S)),
             'x':'(S+sqrt(radicand))/2','y':'(S-sqrt(radicand))/2'} if feasible else None
    return {'A':str(a),'B':str(b),'half_inheritance_cycle_certificate':inverse,
            'edge_equivalent':b==a**3,
            'edge_survival':str(a) if b==a**3 else None,
            'kernel':[[str(v) for v in row] for row in kernel(a,b)]}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('input')
    args=p.parse_args()
    with open(args.input) as f:records=json.load(f)
    print(json.dumps(compress(records),indent=2))
