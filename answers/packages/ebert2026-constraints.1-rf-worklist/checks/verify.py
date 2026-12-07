#!/usr/bin/env python3
"""Exact closure, realization and monotone circuit checks."""
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from rf_closure import circuit_instance, closure, realize


def tc(r):
    out = set(r)
    while True:
        nxt = out | {(p,s) for p,q in out for t,s in out if q==t}
        if nxt==out:
            return out
        out=nxt


def slow_closure(labels,r,f):
    active = {p for e in r for p in e} | {(x,x) for x in labels}
    out = r | {(p,p) for p in active}
    while True:
        s = tc(out)
        for ab,q in product(active,active):
            a,b = ab
            if any(a in p and u==q for p,u in out):
                if any(b in p and u==q for p,u in out):
                    s.add((ab,q))
        s.update((q,p) for p,q in f & out)
        if s==out:
            return s
        out=s


def pairs_from_closure(data):
    items,_,_,out,_ = data
    return {(p,items[j]) for p,qs in zip(items,out,strict=True) for j in qs}


def check_witness(answer,r,f,variant,strict,network):
    child,leaf = answer
    supports = {p for e in r|f for p in e}
    paths = tc({(u,v) for u,children in enumerate(child) for v in children})
    assert not any(u==v for u,v in paths)
    assert {i for i,c in enumerate(child) if not c}==set(leaf.values())
    indeg = [sum(i in c for c in child) for i in range(len(child))]
    assert all(len(c)!=1 or indeg[i]>=2 for i,c in enumerate(child))
    if network:
        assert indeg.count(0)==1

    def reach(u,v):
        return u==v or (u,v) in paths

    def lca(p):
        common = [i for i in range(len(child)) if all(reach(i,leaf[x]) for x in p)]
        minima = [i for i in common if not any(j!=i and reach(i,j) for j in common)]
        return minima[0] if len(minima)==1 else None

    lcas = {p:lca(p) for p in supports}
    old = tc(r)
    for p,q in r:
        a,b = lcas[p],lcas[q]
        assert a is not None and b is not None
        if (q,p) in old:
            assert a==b and not strict
        else:
            assert a!=b and reach(b,a)
    for p,q in f:
        a,b = lcas[p],lcas[q]
        if variant=='defined-forbidden':
            assert a is not None and b is not None
        if a is not None and b is not None:
            assert not (reach(b,a) and (variant=='weak-forbidden' or a!=b))


rng = Random(503827)
modes = ('strict-forbidden','defined-forbidden','weak-forbidden')
checks=0
for n in (2,3,4):
    labels = list(range(n))
    all_pairs = list(combinations_with_replacement(labels,2))
    possible = list(product(all_pairs,all_pairs))
    for _ in range(45):
        r=set(rng.sample(possible,rng.randrange(0,10)))
        f=set(rng.sample(possible,rng.randrange(0,10)))
        assert pairs_from_closure(closure(labels,r,f))==slow_closure(labels,r,f)
        checks+=1
        for v,strict in product(modes,(False,True)):
            a=realize(labels,r,f,v,strict_required=strict,network=True)
            b=realize(labels,r,f,v,strict_required=strict,network=False,hasse=True)
            assert (a is None)==(b is None)
            if a is not None:
                check_witness(a,r,f,v,strict,True)
                check_witness(b,r,f,v,strict,False)

def check_circuit(gates, expected):
    labels,r,query = circuit_instance(gates)
    assert all(p[0]==p[1] and q[0]!=q[1] for p,q in r)
    assert realize(labels,r,set(),strict_required=True) is not None
    assert (query in pairs_from_closure(closure(labels,r,set())))==expected
    for v in modes:
        answer = realize(labels,r,{query},v,strict_required=True,network=True)
        assert (answer is None)==expected
        if answer is not None:
            check_witness(answer,r,{query},v,True,True)


for value in (False,True):
    check_circuit([(str(value),),('AND',0,0)], value)

for _ in range(140):
    gates=[(rng.choice(('True','False')),),(rng.choice(('True','False')),)]
    evaluations=[g[0]=='True' for g in gates]
    for i in range(2,rng.randrange(5,14)):
        x,y = rng.choices(range(i),k=2)
        op = rng.choice(('AND','OR'))
        gates.append((op,x,y))
        evaluations.append(all((evaluations[x],evaluations[y]))
                           if op=='AND' else any((evaluations[x],evaluations[y])))
    check_circuit(gates, evaluations[-1])

print(f'PASS: {checks} reference closures, 142 monotone circuits, and all realization variants.')
