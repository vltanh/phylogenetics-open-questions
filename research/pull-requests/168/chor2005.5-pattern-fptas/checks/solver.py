#!/usr/bin/env python3
"""Exact witness-retaining small-ML dynamic program. Tiny-instance reference implementation."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
import argparse,json

Tree = int | tuple

def edge_count(t: Tree) -> int:
    return 0 if isinstance(t,int) else edge_count(t[0])+edge_count(t[1])+2

def fork_count(t: Tree) -> int:
    return 0 if isinstance(t,int) else fork_count(t[0])+fork_count(t[1])+1

def kernel(r:int,u:Q,a:int,b:int)->Q:
    return (1-u if a==b else 0)+u/r

def transition(r:int,u:Q,msg:tuple)->tuple:
    return tuple(tuple((1-u)*row[a]+u*sum(row)/r for a in range(r)) for row in msg)

def join(r:int,u:Q,L:tuple,v:Q,R:tuple)->tuple:
    A,B=transition(r,u,L),transition(r,v,R)
    return tuple(tuple(x*y for x,y in zip(a,b)) for a,b in zip(A,B))

def prune(t:Tree,rows:tuple,r:int,p)->tuple:
    if isinstance(t,int):
        return tuple(tuple(Q(a==observed) for a in range(r)) for observed in rows[t])
    u,L,v,R=p
    return join(r,u,prune(t[0],rows,r,L),v,prune(t[1],rows,r,R))

def site_probs(msg:tuple,r:int)->tuple:
    return tuple(sum(row)/r for row in msg)

@dataclass(frozen=True)
class Candidate:
    msg:tuple
    params:object

class Program:
    def __init__(self,t:Tree,rows:tuple,r:int,H:int):
        if type(r) is not int or type(H) is not int or r<2 or H<2 or not rows or not rows[0] or any(len(z)!=len(rows[0]) for z in rows):
            raise ValueError('Require r >= 2, H >= 2, and a rectangular pattern array.')
        def valid_tree(v):
            return (type(v) is int and 0<=v<len(rows)) or (type(v) is tuple and len(v)==2 and all(valid_tree(w) for w in v))
        if not valid_tree(t):raise ValueError('Every leaf index must refer to an input row.')
        if any(type(x) is not int or not 0<=x<r for row in rows for x in row):
            raise ValueError('Fully observed states must be integers in 0,...,r-1.')
        self.t,self.rows,self.r,self.H=t,rows,r,H
        self.k=len(rows[0]);self.E=edge_count(t)
        self.a=Q(H,H+1)
        # floor(log_2(rH))+1, as in the paper and Lean source.
        self.B=(self.E+1)*H*((r*H).bit_length())
        self.grid=tuple(Q(z,H*H) for z in range(H,H*H+1))
        self.powers=tuple(self.a**z for z in range(self.B+1))
        self.stats={'raw_candidates':0,'tables':[]}

    def bucket(self,x:Q)->int:
        if x < self.powers[-1]: return self.B+1
        lo,hi=0,self.B
        while lo<hi:
            mid=(lo+hi)//2
            if self.powers[mid]<=x: hi=mid
            else: lo=mid+1
        return lo

    def key(self,msg:tuple)->tuple:
        return tuple(self.bucket(x) for row in msg for x in row)

    def table(self,t:Tree|None=None)->list[Candidate]:
        if t is None:t=self.t
        if isinstance(t,int):
            return [Candidate(prune(t,self.rows,self.r,None),None)]
        left,right=self.table(t[0]),self.table(t[1])
        out={}
        # Same-branch transitions are cached only as an implementation optimization.
        L=[(u,x,transition(self.r,u,x.msg)) for u in self.grid for x in left]
        R=[(v,y,transition(self.r,v,y.msg)) for v in self.grid for y in right]
        for u,x,A in L:
            for v,y,B in R:
                msg=tuple(tuple(a*b for a,b in zip(ar,br)) for ar,br in zip(A,B))
                key=self.key(msg)
                if key not in out:out[key]=Candidate(msg,(u,x.params,v,y.params))
        self.stats['raw_candidates']+=len(L)*len(R)
        self.stats['tables'].append({'edges':edge_count(t),'kept':len(out),'raw':len(L)*len(R)})
        return list(out.values())

    def choose(self,candidates:list[Candidate],counts:tuple[int,...])->Candidate:
        if len(counts)!=self.k or any(type(c) is not int or c<=0 for c in counts):
            raise ValueError('Supply one positive integer multiplicity per pattern.')
        return min(candidates,key=lambda x:sum(c*self.bucket(p) for c,p in
                   zip(counts,site_probs(x.msg,self.r))))

def parse_tree(x):
    if type(x) is int:return x
    if isinstance(x,list) and len(x)==2:return (parse_tree(x[0]),parse_tree(x[1]))
    raise ValueError('A tree is a leaf index or a pair of child trees.')

def encode(p):
    if p is None:return None
    u,L,v,R=p
    return [str(u),encode(L),str(v),encode(R)]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input');ap.add_argument('--epsilon',type=Q,default=Q(1))
    ap.add_argument('--coarse-H',type=int,help='Test-only grid parameter; no epsilon guarantee.')
    args=ap.parse_args();data=json.load(open(args.input))
    tree=parse_tree(data['tree']);E=edge_count(tree)
    if not 0<args.epsilon<=1:raise ValueError('epsilon must be in (0,1].')
    H=args.coarse_H or -(-(12*(E+1)*args.epsilon.denominator)//args.epsilon.numerator)
    program=Program(tree,tuple(tuple(row) for row in data['rows']),data['states'],H)
    table=program.table();winner=program.choose(table,tuple(data['multiplicities']))
    print(json.dumps({'H':H,'B':program.B,'grid_size':len(program.grid),
      'epsilon_guaranteed':None if args.coarse_H else str(args.epsilon),
      'parameters':encode(winner.params),
      'site_probabilities':[str(x) for x in site_probs(winner.msg,program.r)],
      'statistics':program.stats},indent=2))

if __name__=='__main__':main()
