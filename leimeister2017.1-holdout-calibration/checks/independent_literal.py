#!/usr/bin/env python3
"""Enumerate literal finite three-site records, then recover from observed moments."""
from fractions import Fraction as F
from itertools import product
import json

def word_law(p, z, x, y):
    return p[z]*p[x]*p[y]

def recover(p,q,pi,keep):
    n=len(p)
    observed=[[F(0) for _ in range(n)] for _ in range(n)]
    accepted=F(0)
    accepted_h=F(0)
    for z,x,y in product(range(n),repeat=3):
        h=pi*word_law(p,z,x,y)*keep[z]
        mass=h+(1-pi)*word_law(q,z,x,y)*keep[z]
        observed[x][y]+=mass
        accepted+=mass
        accepted_h+=h
    if not accepted:
        return 0
    J=[[c/accepted for c in row] for row in observed]
    m=[sum(row) for row in J]
    informative=[a for a in range(n) if m[a]!=q[a]]
    assert bool(informative)==bool(accepted_h and p!=q)
    for a in informative:
        delta=m[a]-q[a]
        inferred=[(J[x][a]-q[a]*m[x])/delta for x in range(n)]
        weight=delta**2/(J[a][a]-2*q[a]*m[a]+q[a]**2)
        assert inferred==p,(p,q,pi,keep,a,inferred)
        assert weight==accepted_h/accepted
    return len(informative)*n

def main():
    recovered=0
    experiments=0
    def norm(xs):
        s=sum(xs)
        return [F(x,s) for x in xs]
    laws=[(norm([1,2,4]),norm([3,2,1])),(norm([0,2,3]),norm([4,1,0])),
          (norm([2,2,2]),norm([1,1,1]))]
    dna=[(a,b) for a in range(4) for b in range(4)]
    laws.extend([([F(3,16) if a==b else F(1,48) for a,b in dna],[F(1,16)]*16),
                 (norm([1+i for i in range(16)]),norm([(a+1)*(b+1) for a,b in dna]))])
    for p,q in laws:
        selectors=[[F(1)]*len(p),[F(i%2) for i in range(len(p))],
                   [F((3*i+2)%5,4) for i in range(len(p))]]
        for pi in [F(0),F(1,7),F(2,3),F(1)]:
            for keep in selectors:
                recovered+=recover(p,q,pi,keep)
                experiments+=1
    # A literal leaked selector on independent Bernoulli(1/2) probes.
    kept=[(x,y,F(1,4)) for x,y in product([0,1],repeat=2) if x==y]
    mass=sum(v for x,y,v in kept)
    m=sum(x*v for x,y,v in kept)/mass
    c=sum(x*y*v for x,y,v in kept)/mass
    q=F(1,4)
    assert (c-q*m)/(m-q)==F(3,2)
    print(json.dumps({'literal_selected_law_experiments':experiments,'recovered_cell_anchor_pairs':recovered,'leaked_selector_value':'3/2'},indent=2))

if __name__=='__main__':
    main()
