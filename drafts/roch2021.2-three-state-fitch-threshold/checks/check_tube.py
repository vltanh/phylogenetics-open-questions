#!/usr/bin/env python3
"""Verify the finite parameter-tube certificate using only exact fractions.

No numerical eigensolver, floating-point acceptance test, Lean execution, or
external proof oracle is used. Decimal report entries are only displays.
"""
from fractions import Fraction as Q
from collections import defaultdict
from pathlib import Path
from math import prod
import json

N=5;Z=(0,)*N;DEN=10**14

def add(*ps):
 d=defaultdict(Q)
 for p in ps:
  for a,c in p.items():d[a]+=c
 return {a:c for a,c in d.items() if c}
def scale(p,s):return {a:c*s for a,c in p.items() if c*s}
def mul(p,q):
 d=defaultdict(Q)
 for a,c in p.items():
  for b,e in q.items():d[tuple(x+y for x,y in zip(a,b))]+=c*e
 return {a:c for a,c in d.items() if c}
def con(a):return {Z:Q(a)} if a else {}
def var(i):return {tuple(int(j==i) for j in range(N)):Q(1)}
def near(x):return Q(round(x*DEN),DEN)
def ceilq(x):return Q(-((-x.numerator*DEN)//x.denominator),DEN)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def matvec(P,a):return [dot(row,a) for row in P]
def pF(t,m):
 x,y,d,e=m;z=add(con(1),scale(x,-3),scale(y,-3));tt=mul(t,t)
 return [add(mul(x,x),scale(mul(x,y),4),scale(mul(x,z),2),scale(mul(y,y),2),scale(mul(tt,add(mul(d,d),scale(mul(d,e),2),scale(mul(e,e),-1))),Q(2,9))),add(scale(mul(x,x),2),mul(y,y),scale(mul(y,z),2),scale(mul(tt,add(mul(e,e),scale(mul(d,d),-1))),Q(2,9))),add(scale(mul(t,add(mul(add(x,scale(y,2),z),d),mul(add(x,y),e))),2),scale(mul(tt,add(mul(d,d),scale(mul(d,e),2),scale(mul(e,e),2))),Q(1,3))),add(scale(mul(t,add(mul(x,d),mul(add(y,z),e))),2),scale(mul(tt,add(scale(mul(d,d),2),mul(e,e))),Q(-1,3)))]
def polys(t,h,c,a,P,Pi,cn=None,an=None):
 s=var(0);tp=add(con(t),scale(s,h));mp=[add(con(c[i]),scale(s,a[i]),*[scale(var(j+1),P[i][j]) for j in range(4)]) for i in range(4)]
 fp=pF(tp,mp)
 if cn is None:cn=[near(p.get(Z,Q(0))) for p in fp]
 if an is None:an=[near(p.get((1,0,0,0,0),Q(0))) for p in fp]
 centered=[add(fp[i],con(-cn[i]),scale(s,-an[i])) for i in range(4)]
 gs=[add(*[scale(centered[i],Pi[j][i]) for i in range(4)]) for j in range(4)]
 return gs,cn,an

def bound(p,r):
 return sum((abs(c)*prod(r[j]**ex[j+1] for j in range(4)) for ex,c in p.items()),Q(0))
def bounds(gs,r):return [bound(g,r) for g in gs]
def accuracy(c,a,P,r):
 return Q(1,3)+(2*c[2]+c[3]-abs(2*a[2]+a[3])-dot([abs(2*P[2][j]+P[3][j]) for j in range(4)],r))/3

ROOT=Path(__file__).resolve().parents[1]

def load_vector(xs):return [Q(x) for x in xs]
def load_frame(f):return tuple(load_vector(f[k]) for k in ('center','slope','radius'))

def main():
    data=json.loads((ROOT/'checks/tube_certificate.json').read_text())
    t=Q(data['theta_center']);h=Q(data['theta_halfwidth'])
    P=[load_vector(row) for row in data['basis']]
    Pi=[load_vector(row) for row in data['inverse_basis']]
    frames=[load_frame(f) for f in data['records']]
    assert len(frames)==117 and data['entry_height']==116
    assert t-h==Q(19,25) and t+h==Q(61,80)
    for i in range(4):
        for k in range(4):
            assert dot(Pi[i],[P[j][k] for j in range(4)])==int(i==k)
            assert dot(P[i],[Pi[j][k] for j in range(4)])==int(i==k)
    c,a,r=frames[0]
    assert c==[Q(1,3),Q(0),Q(1),Q(0)] and a==r==[Q(0)]*4
    assert frames[116]==load_frame(data['invariant'])
    maxratio=Q(0); minaccuracy=Q(1); maxterms=0
    for i,(c,a,r) in enumerate(frames):
        assert all(v>=0 for v in r)
        cn,an,rn=frames[min(i+1,116)]
        gs,_,_=polys(t,h,c,a,P,Pi,cn,an)
        maxterms=max(maxterms,max(map(len,gs)))
        b=bounds(gs,r)
        assert all(x<=y for x,y in zip(b,rn)), ('transition',i)
        if i==116:
            maxratio=max(x/y for x,y in zip(b,rn))
            assert maxratio<1
        lower=accuracy(c,a,P,r)
        assert lower>Q(9,20), ('accuracy',i)
        minaccuracy=min(minaccuracy,lower)
    assert maxterms<=51
    assert maxratio<Q(997719,1000000)
    assert minaccuracy>Q(45636748,100000000)
    report={
        'status':'passed',
        'parameter_interval':['19/25','61/80'],
        'frames':117,
        'maximum_nonzero_terms_per_coordinate':maxterms,
        'coordinate_transition_bounds':468,
        'matrix_inverse_identities':32,
        'accuracy_bounds':117,
        'entry_height':116,
        'certified_accuracy':'9/20',
        'minimum_frame_accuracy_exact':str(minaccuracy),
        'minimum_frame_accuracy_display':float(minaccuracy),
        'invariant_max_ratio_exact':str(maxratio),
        'invariant_max_ratio_display':float(maxratio),
        'lean_compiled':False,
        'scope':'Exact rational verification of all coefficients and inequalities in the finite certificate.'}
    (ROOT/'checks/tube_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(f'PASS:117 frames,468 coordinate transitions,32 inverse identities,117 accuracy bounds.')
    print(f'Every height and every theta in [19/25,61/80]: RA>=9/20. Entry height116.')
    print(f'Display only: minimum frame bound={float(minaccuracy):.15f}; maximum invariant ratio={float(maxratio):.15f}.')
    print('Lean remains uncompiled.')

if __name__=='__main__':main()
