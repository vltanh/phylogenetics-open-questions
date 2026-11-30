#!/usr/bin/env python3
"""Independent literal-history oracle for the five-state root-prior recurrence."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import importlib.util
import json

root = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("prior",root/"src/prior_accuracy.py")
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)

@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    out = []
    for k in range(1,n//2+1):
        for a in shapes(k):
            for b in shapes(n-k):
                if k==n-k and repr(a)>repr(b):
                    continue
                out.append((a,b))
    return tuple(out)

def direct(tree,p,alpha):
    vertices, edges, observed = [], [], []
    def visit(t,parent=None):
        v = len(vertices)
        vertices.append(t)
        if parent is not None:
            edges.append((parent,v))
        if t is None:
            observed.append(v)
        else:
            visit(t[0],v)
            visit(t[1],v)
    visit(tree)
    mx = {}
    for states in product((0,1),repeat=len(vertices)):
        x = tuple(states[v] for v in observed)
        mass = alpha if states[0]==0 else (1-alpha)
        for u,v in edges:
            mass *= p if states[u]!=states[v] else (1-p)
        mx[x] = max(mx.get(x,Q(0)), mass)
    return sum(mx.values(),Q(0)),len(vertices)

def check_all():
    comparisons=0
    histories=0
    for n in range(1,9):
        for tree in shapes(n):
            cases = product((Q(0),Q(1,10),Q(1,5),Q(1,2)),
                            (Q(1,2),Q(3,4),Q(9,10),Q(1))) if n<=6 \
                    else ((Q(1,5),Q(9,10)),)
            for p,alpha in cases:
                actual,v=direct(tree,p,alpha)
                expected=P.prior_accuracy(tree,p,alpha)
                assert actual==expected,(n,tree,p,alpha,actual,expected)
                comparisons += 1
                histories += 2**v
    sandwich=0
    for n in range(1,11):
        for tree in shapes(n):
            for p in (Q(0),Q(1,100),Q(1,10),Q(1,5),Q(1,2)):
                t=p/(1-p)
                h=P.histogram(tree,t)
                assert h[0]==h[4] and h[1]==h[3]
                a=h[3]+h[4]
                assert 0<=h[2]<=2*t*a
                u=P.uniform_recurrence(n,p)
                assert P.prior_accuracy(tree,p,Q(1,2))==u
                for alpha in (Q(1,2),Q(2,3),Q(3,4),Q(1)):
                    value=P.prior_accuracy(tree,p,alpha)
                    assert u<=value<=(1+2*t)*u
                    sandwich += 1
    balanced=((None,None),(None,None))
    comb=(None,(None,(None,None)))
    assert P.prior_accuracy(balanced,Q(1,5),Q(9,10))==Q(57344,78125)
    assert P.prior_accuracy(comb,Q(1,5),Q(9,10))==Q(56064,78125)
    return {"status":"passed","literal_MAP_comparisons":comparisons,
            "full_assignments_examined":histories,
            "prior_sandwich_checks":sandwich,
            "tree_shapes_by_leaf_count_1_through_10":
            [len(shapes(n)) for n in range(1,11)]}

if __name__=="__main__":
    print(json.dumps(check_all(),indent=2))
