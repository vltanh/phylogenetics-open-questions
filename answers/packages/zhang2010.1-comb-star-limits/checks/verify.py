#!/usr/bin/env python3
"""Exact independent checks. No Lean execution and no floating-point tests."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

Y,N,T=1,2,3

def fitch(a,b):
    return a & b if a & b else a | b

def leaf_prob(x, bit):
    return (1+x)/2 if bit==0 else (1-x)/2

def accuracy_from_mass(p):
    return p[Y]+p[T]/2

def collapsed_enum(x,n):
    mass={Y:F(0),N:F(0),T:F(0)}
    for bits in product((0,1),repeat=n):
        p=F(1)
        for b in bits: p*=leaf_prob(x,b)
        s=Y if bits[0]==0 else N
        for b in bits[1:]: s=fitch(s,Y if b==0 else N)
        mass[s]+=p
    assert sum(mass.values())==1
    return mass

def gain(xs):
    g=F(1)
    for x in reversed(xs): g=1+(1-x*x)*g/4
    return g

def energy(xs):
    return sum((x*x/F(4)**j for j,x in enumerate(xs)),F(0))

def selected(a):
    pp=[F(1)]
    for x in a: pp.append(pp[-1]*x)
    return pp[-1], [pp[j] for j in range(len(a)-1,0,-2)]

def make_comb(a):
    # Tree tuples store correlation and child at each edge. Every root-to-tip
    # product equals prod(a). Internal states are enumerated, not marginalized
    # by the gain recurrence.
    tree=None
    path=F(1)
    for x in a:
        path*=x
        tree=((x,tree),(path,None))
    return tree

def full_history_enum(tree):
    edges=[]; children={}; leaves=[]
    def add(t,parent=None,corr=None):
        idx=len(children); children[idx]=[]
        if parent is not None:
            edges.append((parent,idx,corr)); children[parent].append(idx)
        if t is None: leaves.append(idx)
        else:
            for a,sub in t: add(sub,idx,a)
        return idx
    add(tree)
    vertices=len(children)
    out={Y:F(0),N:F(0),T:F(0)}
    for rest in product((0,1),repeat=vertices-1):
        bits=(0,)+rest; p=F(1)
        for par,ch,a in edges: p*=leaf_prob(a,bits[par]^bits[ch])
        sets={j:Y if bits[j]==0 else N for j in leaves}
        for j in reversed(range(vertices)):
            if children[j]:
                l,r=children[j]; sets[j]=fitch(sets[l],sets[r])
        out[sets[0]]+=p
    assert sum(out.values())==1
    return out

def run():
    report={"arithmetic":"fractions.Fraction", "script_invokes_lean":False}
    count=0
    for n in range(1,11):
        for x in map(F,['0','1/10','1/3','1/2','7/8','1']):
            mass=collapsed_enum(x,n); k=(n+1)//2; q=(1-x*x)/4
            formula=F(1,2)+2*x/(3+x*x)*(1-q**k)
            assert accuracy_from_mass(mass)==formula
            err=F(1,2)+2*x/3-formula
            assert err==2*x*(x*x+3*q**k)/(3*(3+x*x))
            assert 0<=err<=2*x**3/9+2*x/3/F(4)**k
            count+=1
    report['collapsed_leaf_enumerations']=count
    count=0
    for n in range(1,5):
        for a in product(map(F,['0','1/3','2/3','1']),repeat=n):
            mass=full_history_enum(make_comb(a)); x,xs=selected(a)
            assert mass[Y]-mass[N]==x*gain(xs)
            assert accuracy_from_mass(mass)==(1+x*gain(xs))/2
            assert len(xs)==n//2
            count+=1
    report['general_comb_full_history_enumerations']=count
    count=0; extrema=0
    vals=list(map(F,['0','1/5','1/2','3/4','1']))
    for r in range(6):
        for xs in product(vals,repeat=r):
            g=gain(xs); d=F(4,3)-g; e=energy(xs)
            assert 1<=g<=F(4,3)
            assert F(1,3)/F(4)**r+e/4<=d<=F(1,3)/F(4)**r+e/3
            for j in range(r+3):
                u=xs[j] if j<r else F(1)
                assert u*u<=F(4)**(j+1)*d
            for m in range(r+3):
                pref=sum(((xs[j] if j<r else F(1))**2/F(4)**j for j in range(m)),F(0))
                assert d<=F(1,3)/F(4)**m+pref/3
            if xs: assert (g==1)==(xs[0]==1)
            for x in vals:
                if all(u>=x for u in xs):
                    gc=gain([x]*r)
                    assert g<=gc
                    if x<1: assert (g==gc)==all(u==x for u in xs)
                    extrema+=1
                if all(u<=x for u in xs):
                    assert gain([x]*r)<=g
                    assert d<=4*x*x/9+F(4,3)/F(4)**(r+1)
            count+=1
    report['finite_correlation_lists']=count
    report['extremal_comparisons']=extrema
    count=0
    for x in vals:
        p=(1+x)/2
        star=3*p*p-2*p*p*p
        balanced={Y:F(0),N:F(0),T:F(0)}
        for bits in product((0,1),repeat=4):
            prob=F(1)
            for b in bits: prob*=leaf_prob(x,b)
            s=[Y if b==0 else N for b in bits]
            z=fitch(fitch(s[0],s[1]),fitch(s[2],s[3]))
            balanced[z]+=prob
        gap=x*(1-x*x)/8
        assert star-accuracy_from_mass(collapsed_enum(x,3))==gap
        assert accuracy_from_mass(balanced)-accuracy_from_mass(collapsed_enum(x,4))==gap
        count+=2
    report['resolution_comparisons']=count
    return report

if __name__=='__main__':
    report=run()
    dest=Path(__file__).with_name('verification-results.json')
    dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
