"""Finite round-trip, projectivity and classical Aho tests on labelled network profiles."""
from itertools import combinations,product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from local import Net,local,parse
from optimum import enumerate_systems,make,index,minimize


def tree_clusters(net):
    _,_,desc=net.information()
    return set(map(frozenset,desc.values()))


def aho(X,triples):
    if len(X)==1:
        return {frozenset(X)}
    mp=[{a} for a in X]
    for a,b,c in triples:
        if not {a,b,c}<=X:
            continue
        q=next(s for s in mp if a in s)
        r=next(s for s in mp if b in s)
        if q!=r:
            q|=r
            mp.remove(r)
    assert len(mp)>1
    return set.union({frozenset(X)},*(aho(g,triples) for g in mp))


def rooted_triples(net):
    X=sorted(net.leaves)
    clusters=tree_clusters(net)
    return {(a,b,c) for a,b in combinations(X,2) for c in X if c not in [a,b] and
            any(a in s and b in s and c not in s for s in clusters)}


def verify():
    rng=Random(631)
    n=4
    X=set(range(n))
    all_nets=[make(s,n) for s in enumerate_systems(n)]
    dr={}
    triples=list(map(frozenset,combinations(X,3)))
    pairs=list(map(frozenset,combinations(X,2)))
    for net in all_nets:
        sig=net.signature()
        assert net.restrict(X).signature()==sig
        row=tuple(net.restrict(y).signature() for y in triples)
        assert row not in dr
        dr[row]=sig
        for y in triples:
            tr=net.restrict(y)
            for p in pairs:
                if p<=y:
                    assert tr.restrict(p).signature()==net.restrict(p).signature()
    trees=[net for net in all_nets if not any(len(p)==2 for p in net.maps()[0].values())]
    count=0
    for a,b in combinations(trees,2):
        result=local([a,b])
        assert tree_clusters(result)==aho(X,rooted_triples(a)&rooted_triples(b))
        count+=1
    locks_checked=0
    for t in [1,2,3,4]:
        for _ in range(30):
            profile=rng.choices(all_nets,k=t)
            out=local(profile)
            if t==1:
                assert out.signature()==profile[0].signature()
            for y in triples:
                src=[net.restrict(y) for net in profile]
                if not src[0].is_star() and all(a.signature()==src[0].signature() for a in src):
                    assert out.restrict(y).signature()==src[0].signature()
                    locks_checked+=1
    indexed=index(all_nets,triples)
    for _ in range(40):
        profile=rng.choices(trees,k=3)
        req=set.intersection(*(rooted_triples(net) for net in profile))
        expected=min(len(rooted_triples(net)-req) for net in trees if req<=rooted_triples(net))
        best,answers=minimize(profile,indexed,triples)
        assert best==expected and all(rooted_triples(net)>=req for net in answers)
        first,strict=minimize(profile,indexed,triples,True)
        assert first>=best
    print('40 exact MinILC and hard-star comparisons on tree profiles;')
    print(len(all_nets),'four-taxon networks with distinct complete trinet profiles;',
          len(all_nets)*12,'nested restrictions;')
    print(len(trees),'four-taxon trees;',count,'exact two-tree BUILD comparisons;')
    print('120 network profiles;',locks_checked,'unanimous informative cells checked.')


if __name__=='__main__':
    verify()
