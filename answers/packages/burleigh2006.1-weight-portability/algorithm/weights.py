#!/usr/bin/env python3
"""Exact reference inference for a quartet MSC plus symmetric gene-error channel."""
from __future__ import annotations
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
import argparse, json

def msc(u, t, g): return (1-u)/3 + (u if g==t else 0)
def channel(r, g, j): return (1-r)/3 + (r if g==j else 0)
def observed(r, u, t, j): return sum((msc(u,t,g)*channel(r,g,j) for g in range(3)),Q(0))
def formula(r, u, t, j): return (1+2*u*r if j==t else 1-u*r)/3

def likelihoods(reliabilities, calls, u):
    out=[]
    for t in range(3):
        p=Q(1)
        for r,j in zip(reliabilities,calls): p*=observed(r,u,t,j)
        out.append(p)
    return out

def latent_likelihoods(reliabilities,calls,u):
    out=[Q(0)]*3
    for t in range(3):
        for latent in product(range(3),repeat=len(calls)):
            p=Q(1)
            for r,g,j in zip(reliabilities,latent,calls):
                p*=msc(u,t,g)*channel(r,g,j)
            out[t]+=p
    return out

def winners(xs): return [i for i,x in enumerate(xs) if x==max(xs)]
def posterior(likes):
    s=sum(likes)
    return [x/s for x in likes]

def log_weight(r,u,precision=80):
    with localcontext() as ctx:
        ctx.prec=precision
        hi=1+2*u*r; lo=1-u*r
        return (Decimal(hi.numerator)/Decimal(hi.denominator)).ln()-(Decimal(lo.numerator)/Decimal(lo.denominator)).ln()

def portable_condition(reliabilities,weights):
    if any(w<0 for w in weights): return False
    if any((r==0)!=(w==0) for r,w in zip(reliabilities,weights)): return False
    informative=[(r,w) for r,w in zip(reliabilities,weights) if r>0]
    return not informative or len(set(informative))==1

def local_reversal(a,b,left,right,max_repeats=10000):
    """Decimal only proposes a rational separator; exact powers certify the output."""
    ratio0=log_weight(a,left)/log_weight(b,left)
    ratio1=log_weight(a,right)/log_weight(b,right)
    low,high=min(ratio0,ratio1),max(ratio0,ratio1)
    for m in range(1,max_repeats+1):
        n=int(low*m)+1
        if Decimal(n)/Decimal(m) >= high: continue
        comparisons=[]
        for u in (left,right):
            A=((1+2*u*a)/(1-u*a))**m
            B=((1+2*u*b)/(1-u*b))**n
            comparisons.append((A>B)-(A<B))
        if comparisons[0]*comparisons[1]==-1:
            return {'a':str(a),'b':str(b),'signals':[str(left),str(right)],
                    'class_a_votes_for_topology_0':m,'class_b_votes_for_topology_1':n,
                    'likelihood_comparison_signs':comparisons,'certificate':'exact rational powers'}
    raise ValueError('No exact certificate found within the requested search limit')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--reliabilities',default='3/4,2/5,2/5')
    p.add_argument('--calls',default='0,1,1')
    p.add_argument('--signal',default='1/2')
    p.add_argument('--repeat',type=int,default=1)
    args=p.parse_args()
    r=[Q(x) for x in args.reliabilities.split(',')]
    calls=[int(x) for x in args.calls.split(',')];u=Q(args.signal)
    if len(r)!=len(calls) or any(not 0<=x<=1 for x in r) or any(j not in range(3) for j in calls) or not 0<u<1 or args.repeat<0:
        p.error('Supply matching lists, fidelities in [0,1], calls 0/1/2, signal in (0,1), and nonnegative repeat count.')
    likes=[x**args.repeat for x in likelihoods(r,calls,u)]
    print(json.dumps({'likelihoods':[str(x) for x in likes],
      'posterior':[str(x) for x in posterior(likes)],'winning_topologies':winners(likes),
      'model_weights':[str(log_weight(x,u)) for x in r],
      'model':'independent quartet MSC plus known symmetric gene-error channel'},indent=2))
if __name__=='__main__': main()
