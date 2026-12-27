#!/usr/bin/env python3
"""Exact binary Fitch root accuracy and all signed edge influences.

Tree JSON is null for a leaf or [[retention,left],[retention,right]].
Retentions may be integers or exact fraction strings.  Output edge identifiers are preorder child-vertex numbers (root is zero).
The algorithm has two passes and uses O(n) rational arithmetic operations;
integer bit complexity depends on the input denominators.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
import argparse
import json

@dataclass(frozen=True)
class Node:
    left: Node | None = None
    right: Node | None = None
    a: F = F(1)
    b: F = F(1)
    @property
    def leaf(self):
        return self.left is None

LEAF = Node()

def node(left, right, a=1, b=1):
    return Node(left, right, F(a), F(b))

def merge(a, b):
    d,c = a
    e,f = b
    return ((1+f)*d+(1+c)*e)/2, (1-c-f+3*c*f-d*e)/2

def profile(t):
    if t.leaf:
        return F(1),F(0)
    d,c=profile(t.left)
    e,f=profile(t.right)
    return merge((t.a*d,c),(t.b*e,f))

def accuracy(t):
    return (1+profile(t)[0])/2

def analyze(t):
    """Return accuracy, dict(edge-id -> exact derivative), visit count.

    Integer vertex indices keep the working storage linear even on combs.
    Parent/side metadata is reconstructed separately for human-readable output.
    """
    records=[]
    visits=0
    def down(t):
        nonlocal visits
        visits+=1
        i=len(records)
        records.append(None)
        if t.leaf:
            records[i]=(t,None,None,F(1),F(0))
        else:
            l=down(t.left);r=down(t.right)
            d,c=records[l][3:]
            e,f=records[r][3:]
            out=merge((t.a*d,c),(t.b*e,f))
            records[i]=(t,l,r,*out)
        return i
    down(t)
    slopes={}
    def up(i,alpha,beta):
        nonlocal visits
        visits+=1
        t,l,r,_,_=records[i]
        if t.leaf:return
        d,c=records[l][3:]
        e,f=records[r][3:]
        dl,dr=t.a*d,t.b*e
        kl=(alpha*(1+f)-beta*dr)/2
        kr=(alpha*(1+c)-beta*dl)/2
        slopes[l]=d*kl
        slopes[r]=e*kr
        up(l,t.a*kl,(alpha*dr+beta*(3*f-1))/2)
        up(r,t.b*kr,(alpha*dl+beta*(3*c-1))/2)
    up(0,F(1,2),F(0))
    return (1+records[0][3])/2,slopes,visits

def edge_metadata(t):
    """Linear-size parent/side representation, without materializing long paths."""
    output=[]
    count=0
    def walk(t,parent=None,side=None,retention=None):
        nonlocal count
        i=count;count+=1
        if parent is not None:
            output.append({'id':i,'parent':parent,'side':side,'retention':str(retention)})
        if not t.leaf:
            walk(t.left,i,'L',t.a);walk(t.right,i,'R',t.b)
    walk(t)
    return output

def edge_paths(t):
    """Testing/display helper; full path strings are intentionally outside the solver."""
    paths={0:''}
    for row in edge_metadata(t):paths[row['id']]=paths[row['parent']]+row['side']
    del paths[0]
    return paths

def replace_edge(t,path,value):
    if not path or t.leaf:
        raise ValueError('Not an edge path')
    value=F(value)
    if path=='L':
        return node(t.left,t.right,value,t.b)
    if path=='R':
        return node(t.left,t.right,t.a,value)
    if path[0]=='L':
        return node(replace_edge(t.left,path[1:],value),t.right,t.a,t.b)
    if path[0]=='R':
        return node(t.left,replace_edge(t.right,path[1:],value),t.a,t.b)
    raise ValueError('Use L/R paths')

def smooth(t,eps):
    eps=F(eps)
    if t.leaf:
        return t
    return node(smooth(t.left,eps),smooth(t.right,eps),
                eps+(1-2*eps)*t.a,eps+(1-2*eps)*t.b)

def parse(obj):
    if obj is None:
        return LEAF
    if not isinstance(obj,list) or len(obj)!=2:
        raise ValueError('Expected null or [[retention,left],[retention,right]]')
    (a,l),(b,r)=obj
    a,b=F(a),F(b)
    if not 0<=a<=1 or not 0<=b<=1:
        raise ValueError('Retention outside [0,1]')
    return node(parse(l),parse(r),a,b)

def to_json(t):
    return None if t.leaf else [[str(t.a),to_json(t.left)],[str(t.b),to_json(t.right)]]

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',nargs='?',help='tree JSON; absent means the three-leaf example')
    args=ap.parse_args()
    if args.input:
        with open(args.input) as f:t=parse(json.load(f))
    else:
        t=node(LEAF,node(LEAF,LEAF,F(3,4),F(3,4)),F(3,4),F(1,4))
    a,g,v=analyze(t)
    edges=edge_metadata(t)
    for row in edges:row['influence']=str(g[row['id']])
    print(json.dumps({'accuracy':str(a),'edges':edges,
                      'visits':v,'tree':to_json(t)},indent=2))
if __name__=='__main__':
    main()
