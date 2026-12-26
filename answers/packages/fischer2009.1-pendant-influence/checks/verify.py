#!/usr/bin/env python3
"""Independent exact checks: vertex-history enumeration and marked-shape witnesses."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random
from solver import LEAF, node, profile, accuracy, analyze, replace_edge, smooth, edge_paths

@lru_cache(None)
def shapes(n):
    if n==1:return (None,)
    return tuple((l,r) for k in range(1,n) for l in shapes(k) for r in shapes(n-k))

def clone(s):
    return LEAF if s is None else node(clone(s[0]),clone(s[1]))

def random_tree(s,rng):
    return LEAF if s is None else node(random_tree(s[0],rng),random_tree(s[1],rng),
        rng.choice([F(0),F(1,5),F(1,2),F(4,5),F(1)]),
        rng.choice([F(0),F(1,5),F(1,2),F(4,5),F(1)]))

def literal(t):
    """Sum over all non-root vertex states. No profile recursion is used."""
    edges=[]
    def index(t):
        idx=len(vertices)
        vertices.append(t)
        if t.leaf:return idx
        li=index(t.left);ri=index(t.right)
        edges.extend([(idx,li,t.a),(idx,ri,t.b)])
        child[idx]=(li,ri)
        return idx
    vertices=[];child={};index(t)
    def fitch(i,states):
        if i not in child:return frozenset([states[i]])
        l,r=child[i]
        a,b=fitch(l,states),fitch(r,states)
        return a & b or a | b
    answer=F(0)
    for rest in product((0,1),repeat=len(vertices)-1):
        states=(0,)+rest
        weight=F(1)
        for p,c,x in edges:
            weight*=(1+x)/2 if states[p]==states[c] else (1-x)/2
            if not weight:break
        out=fitch(0,states)
        if 0 in out:answer+=weight/F(len(out))
    return answer

def leaf_paths(s,p=''):
    if s is None:return [p]
    return leaf_paths(s[0],p+'L')+leaf_paths(s[1],p+'R')

def side_path(s,path):
    out=[]
    for d in path:
        if d=='L':out.append((False,s[1]));s=s[0]
        else:out.append((True,s[0]));s=s[1]
    assert s is None
    return out

def orient(side,ret,t,other):
    right,shape=side
    sib=clone(shape)
    return node(sib,t,other,ret) if right else node(t,sib,ret,other)

def chain(sides,x):
    if not sides:return F(x),LEAF
    a,t=chain(sides[1:],x)
    return F(1),orient(sides[0],a,t,F(0))

def positive(sides,x):return chain(sides,x)[1]
def negative(sides,x):
    root,branch,*lower=sides
    a,t=chain(lower,x)
    b=orient(branch,a,t,F(1))
    return orient(root,F(0),b,F(1))

def shape_of(t):
    return None if t.leaf else (shape_of(t.left),shape_of(t.right))

def edge_count(t):return 0 if t.leaf else 2+edge_count(t.left)+edge_count(t.right)

def interior(t):
    return t.leaf or (0<t.a<1 and 0<t.b<1 and interior(t.left) and interior(t.right))

def main():
    rng=Random(200901)
    enumerations=affine_checks=witnesses=interior_checks=0
    for n in range(1,6):
        for shape in shapes(n):
            for _ in range(3):
                t=random_tree(shape,rng)
                a,g,v=analyze(t)
                assert a==literal(t)
                enumerations+=1
                assert v==2*(edge_count(t)+1)
                for edge_id,coefficient in g.items():
                    path=edge_paths(t)[edge_id]
                    delta=accuracy(replace_edge(t,path,F(7,8)))-accuracy(replace_edge(t,path,F(1,8)))
                    assert delta==F(3,4)*coefficient
                    if len(path)==1 and ((path=='L' and t.left.leaf) or (path=='R' and t.right.leaf)):
                        assert coefficient>=F(1,4)
                    affine_checks+=1
            for path in leaf_paths(shape):
                if not path:continue
                sides=side_path(shape,path)
                d=len(path)
                low,high=positive(sides,F(1,4)),positive(sides,F(3,4))
                assert shape_of(low)==shape
                assert high==replace_edge(low,path,F(3,4))
                assert accuracy(high)-accuracy(low)==F(1,2**(d+2))
                witnesses+=1
                eps=F(1,2**(d+5)*(edge_count(low)+1))
                slo,shi=smooth(low,eps),smooth(high,eps)
                assert interior(slo) and interior(shi) and accuracy(slo)<accuracy(shi)
                interior_checks+=1
                if d<2:continue
                low,high=negative(sides,F(1,4)),negative(sides,F(3,4))
                assert shape_of(low)==shape
                assert high==replace_edge(low,path,F(3,4))
                assert accuracy(high)-accuracy(low)==-F(1,2**(d+2))
                assert literal(low)==accuracy(low) and literal(high)==accuracy(high)
                enumerations+=2;witnesses+=1
                slo,shi=smooth(low,eps),smooth(high,eps)
                assert interior(slo) and interior(shi) and accuracy(slo)>accuracy(shi)
                interior_checks+=1
    print(f'PASS: {enumerations} literal vertex-history comparisons; {affine_checks} exact edge changes; '
          f'{witnesses} prescribed-shape witnesses; {interior_checks} strict-interior checks.')
if __name__=='__main__':main()
