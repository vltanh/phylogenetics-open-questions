#!/usr/bin/env python3
"""Exact finite-posterior amalgamation on sunflower taxon covers.

Input: {"analyses": [{"weight": "1/2", "posterior": [
  {"tree": [["a","b"],"x"], "mass": "1"}]} , ...]}
All input trees are rooted, binary, and have distinct string taxon labels.
Every pair of local leaf sets must intersect in the same nonempty core.
Output is a compact latent-core sampler. --draws N adds exact-rational draws.
No numerical optimization or MCMC is used. KL values alone are floating-point.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import log, lcm
import argparse, json, random

Tree = str | tuple

def canonical(t):
    if isinstance(t, str): return t
    if not isinstance(t, (list,tuple)) or len(t)!=2: raise ValueError('Tree must be a label or binary pair')
    a,b=map(canonical,t)
    return tuple(sorted((a,b),key=repr))

def leaves(t):
    if isinstance(t,str): return [t]
    return leaves(t[0])+leaves(t[1])

def restrict(t,keep):
    if isinstance(t,str): return t if t in keep else None
    a,b=(restrict(x,keep) for x in t)
    if a is None:return b
    if b is None:return a
    return canonical((a,b))

@dataclass(frozen=True)
class Decoration:
    core: Tree
    stem: tuple=()
    left: 'Decoration|None'=None
    right: 'Decoration|None'=None

def decompose(t,core):
    if isinstance(t,str): return Decoration(t) if t in core else None
    a,b=t
    da,db=decompose(a,core),decompose(b,core)
    if da is None and db is None:return None
    if da is None:return Decoration(db.core,(a,)+db.stem,db.left,db.right)
    if db is None:return Decoration(da.core,(b,)+da.stem,da.left,da.right)
    if repr(da.core)>repr(db.core):da,db=db,da
    return Decoration((da.core,db.core),(),da,db)

def decode(d):
    base=d.core if isinstance(d.core,str) else canonical((decode(d.left),decode(d.right)))
    for t in reversed(d.stem):base=canonical((t,base))
    return base

def glue(ds):
    if not ds:raise ValueError('At least one analysis is required')
    t=ds[0].core
    if any(d.core!=t for d in ds):raise ValueError('Core topologies disagree')
    stem=tuple(s for d in ds for s in d.stem)
    if isinstance(t,str):return Decoration(t,stem)
    return Decoration(t,stem,glue([d.left for d in ds]),glue([d.right for d in ds]))

def filler(core_tree,private):
    t=core_tree
    for x in sorted(private):t=canonical((t,x))
    return t

def weighted_choice(rows,rng):
    den=lcm(*(mass.denominator for _,mass in rows))
    integer=[int(mass*den) for _,mass in rows]
    z=rng.randrange(sum(integer))
    for (obj,_),n in zip(rows,integer):
        if z<n:return obj
        z-=n
    raise AssertionError('unreachable')

class OptimalSampler:
    def __init__(self,analyses):
        if not analyses:raise ValueError('Need at least one analysis')
        self.weights=[F(a.get('weight',1)) for a in analyses]
        if any(w<=0 for w in self.weights):raise ValueError('Weights must be positive')
        z=sum(self.weights);self.weights=[w/z for w in self.weights]
        self.post=[];self.taxa=[]
        for a in analyses:
            p={}
            for row in a['posterior']:
                t=canonical(row['tree']);m=F(row['mass'])
                if m<0:raise ValueError('Negative mass')
                ls=leaves(t)
                if len(set(ls))!=len(ls):raise ValueError('Repeated taxon')
                if m:p[t]=p.get(t,F(0))+m
            if not p or sum(p.values())!=1:raise ValueError('Posterior mass must sum exactly to one')
            taxa=set(leaves(next(iter(p))))
            if any(set(leaves(t))!=taxa for t in p):raise ValueError('A local posterior has changing leaf sets')
            self.post.append(p);self.taxa.append(taxa)
        self.core=set.intersection(*self.taxa)
        if not self.core:raise ValueError('The shared core must be nonempty')
        for i in range(len(self.taxa)):
            for j in range(i):
                if self.taxa[i]&self.taxa[j]!=self.core:raise ValueError('Taxon cover is not a sunflower')
        self.marg=[];self.groups=[]
        for p in self.post:
            groups={};marg={}
            for t,m in p.items():
                s=restrict(t,self.core)
                groups.setdefault(s,[]).append((t,m))
                marg[s]=marg.get(s,F(0))+m
            self.groups.append(groups);self.marg.append(marg)
        self.r={}
        for w,p in zip(self.weights,self.marg):
            for s,m in p.items():self.r[s]=self.r.get(s,F(0))+w*m
        self.conditionals=[]
        for i,(p,g) in enumerate(zip(self.marg,self.groups)):
            c={}
            for s in self.r:
                c[s]=[(t,m/p[s]) for t,m in g[s]] if p.get(s,0)>0 else [(filler(s,self.taxa[i]-self.core),F(1))]
            self.conditionals.append(c)
        self.minimum=sum(float(w*m)*log(float(m/self.r[s])) for w,p in zip(self.weights,self.marg) for s,m in p.items())

    def draw(self,rng=None):
        rng=rng or random.Random()
        s=weighted_choice(list(self.r.items()),rng)
        ts=[weighted_choice(c[s],rng) for c in self.conditionals]
        return decode(glue([decompose(t,self.core) for t in ts]))

    def enumerate(self):
        """Exponential in the number of analyses; intended only for small exact checks."""
        result={}
        for s,r in self.r.items():
            for choices in product(*(c[s] for c in self.conditionals)):
                mass=r
                for _,m in choices:mass*=m
                t=decode(glue([decompose(t,self.core) for t,_ in choices]))
                result[t]=result.get(t,F(0))+mass
        return result

    def export(self):
        return {'core_taxa':sorted(self.core),'normalized_analysis_weights':list(map(str,self.weights)),
            'minimum_weighted_forward_kl':self.minimum,
            'core_mixture':[{'tree':s,'mass':str(m),'conditionals':[
                [{'tree':t,'mass':str(v)} for t,v in c[s]] for c in self.conditionals]}
                for s,m in self.r.items()],
            'interpretation':'An exact optimizer of local forward-KL discrepancy; not asserted to be the pooled-sequence posterior.'}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input');parser.add_argument('--draws',type=int,default=0);parser.add_argument('--seed',type=int,default=0)
    args=parser.parse_args()
    sampler=OptimalSampler(json.load(open(args.input))['analyses']);out=sampler.export()
    if args.draws:out['draws']=[sampler.draw(random.Random(args.seed+i)) for i in range(args.draws)]
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
