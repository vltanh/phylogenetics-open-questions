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

def heterogeneous():
    """Compare message histograms with literal complete assignments and event masses."""
    from random import Random
    rng = Random(2907)
    for k in (2,3):
        states = range(k)
        def row():
            v = [rng.randrange(6) for _ in states]
            v[rng.randrange(k)] += 1
            return tuple(Q(x,sum(v)) for x in v)
        for n in range(2,5):
            for shape in shapes(n):
                prior = row()
                leaves, edges, paths = [], {}, [()]
                def construct(sh,path):
                    if sh is None:
                        leaves.append(path)
                        return None
                    children = []
                    for i,sub in enumerate(sh):
                        pth = path+(i,)
                        paths.append(pth)
                        trans = tuple(row() for _ in states)
                        edges[pth] = trans
                        children.append((trans,construct(sub,pth)))
                    return tuple(children)
                tree = construct(shape,())
                masses = {}
                target = paths[-1]
                K = tuple(tuple(edges[target][i][j]*(Q(1,2) if i!=j else 0)
                                for j in states) for i in states)
                for assignment in product(states,repeat=len(paths)):
                    s = dict(zip(paths,assignment))
                    mass = prior[s[()]]
                    for path,M in edges.items():
                        mass *= M[s[path[:-1]]][s[path]]
                    obs = tuple(s[x] for x in leaves)
                    v = masses.setdefault(obs,[0,0,0])
                    v[0] = max(mass,v[0])
                    joint = mass/2 if s[target[:-1]]!=s[target] else 0
                    v[1] += joint
                    v[2] += mass-joint
                assert sum(v[1]+v[2] for v in masses.values())==1
                for event,exact in [(None,sum(v[0] for v in masses.values())),
                                     ((target,K),sum(max(v[1:]) for v in masses.values()))]:
                    assert P.tree_accuracy(tree,prior,event=event)==exact
                    for eps in (Q(1,8),Q(1,2)):
                        low = P.tree_accuracy(tree,prior,event=event,epsilon=eps)
                        assert (1-eps)*exact<=low<=exact
    assert P.tree_accuracy(None,(1,0))==1
    I = ((1,0),(0,1))
    cherry = ((I,None),(I,None))
    assert P.tree_accuracy(cherry,(0,1),event=((0,),I),epsilon=Q(1,3))==1
    for kwargs in [dict(event=((),I)),dict(event=((1,1),I)),dict(epsilon=0),
                   dict(event=((1,),((1,1),(1,1))))]:
        try:
            P.tree_accuracy(cherry,(0,1),**kwargs)
        except ValueError:
            continue
        raise AssertionError("Invalid arguments accepted")


def split_tests():
    for n in range(4,24):
        for p in (Q(0),Q(1,10),Q(1,5),Q(1,2)):
            for a in (0,Q(1,2),1-p,1-p/2,p/2,1):
                values = [P.split_accuracy(i,n-i,p,a) for i in range(1,n)]
                assert min(values)==values[0] and max(values)==values[1]
                assert (min(values)<max(values))==(0<p<Q(1,2) and max(a,1-a)>1-p)
                u = P.uniform_recurrence(n,p)
                assert all((v-u)**2*n<=16 for v in values)


def check_all():
    split_tests()
    heterogeneous()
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
                    if tree is not None:
                        i = P.leaves(tree[0])
                        assert value==P.split_accuracy(i,n-i,p,alpha)
                    assert u<=value<=(1+2*t)*u
                    sandwich += 1
    balanced=((None,None),(None,None))
    comb=(None,(None,(None,None)))
    assert P.prior_accuracy(balanced,Q(1,5),Q(9,10))==Q(57344,78125)
    assert P.prior_accuracy(comb,Q(1,5),Q(9,10))==Q(56064,78125)
    return {"status":"passed","root_split":True,"heterogeneous":True,"literal_MAP_comparisons":comparisons,
            "full_assignments_examined":histories,
            "prior_sandwich_checks":sandwich,
            "tree_shapes_by_leaf_count_1_through_10":
            [len(shapes(n)) for n in range(1,11)]}

if __name__=="__main__":
    print(json.dumps(check_all(),indent=2))
