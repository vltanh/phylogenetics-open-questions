"""Independent network generator and validation of cluster constraints."""
from collections import Counter
from itertools import combinations, product
from random import Random
from components import solve, reduce_anchors, laminar


def networks(n,r):
    """Exhaust over topological orders/types with leaves 0..n-1 and no reference-tree edits."""
    internal = n-1+2*r
    order = list(range(n,n+internal))+list(range(n))
    for retics in combinations(order[1:internal],r):
        sets = [list(combinations(order[i+1:],1 if u in retics else 2)) for i,u in enumerate(order[:internal])]
        for rs in product(*sets):
            # Canonical root fixed; internal nodes in a topological order.
            indegree = Counter(x for row in rs for x in row)
            if not all(indegree[x]==(2 if x in retics else 1) for x in order[1:]):
                continue
            yield n,set(order),{(u,v) for u,row in zip(order,rs) for v in row}


def switch_clusters(witness,taxa):
    root,vertices,arcs = witness
    parents = {x:{u for u,v in arcs if v==x} for x in vertices}
    retics = [v for v in vertices if len(parents[v])>1]
    result = set()
    for choice in product(*(parents[r] for r in retics)):
        active = arcs-{(u,r) for r,p in zip(retics,choice) for u in parents[r]-{p}}
        clusters = set()
        def leaves(v):
            d = frozenset((v,)) if v in taxa else frozenset().union(*(leaves(w) for u,w in active if u==v))
            if 1<len(d)<len(taxa):
                clusters.add(d)
            return d
        assert leaves(root)==taxa
        result.add(frozenset(clusters))
    return result


def answer(switch_sets,profile):
    return any(all(any(row<=s for s in choices) for row in profile) for choices in switch_sets)


if __name__=='__main__':
    rng = Random(42)
    for n in [2,3,4]:
        taxa = frozenset(range(n))
        oracle = [set() for _ in range(2)]
        for rank in (0,1):
            for w in networks(n,rank):
                oracle[rank].add(frozenset(switch_clusters(w,taxa)))
        oracle[1].update(oracle[0])
        full = set().union(*oracle[0])
        rows = sorted({frozenset(sub) for tree in full for m in range(len(tree)+1)
                       for sub in combinations(tree,m)},key=repr)
        profiles = {p for m in range(1,min(3,len(rows))+1) for p in combinations(rows,m)}
        if n==4:
            profiles={p for p in profiles if len(p)<=2}
            profiles.update(tuple(rng.sample(rows,rng.randrange(3,8))) for _ in range(160))
        tested=0
        for p in profiles:
            for k in (0,1):
                expected=answer(oracle[k],p)
                w=solve(taxa,p,k)
                assert (w is not None)==expected,(n,k,p)
                reduction=reduce_anchors(taxa,p,k)
                assert expected==(reduction is not None and answer(oracle[k],reduction))
                if w:
                    assert answer([switch_clusters(w,taxa)],p)
                    assert len(w[2])-len(w[1])+1==int(not answer(oracle[0],p))
                tested+=1
        print(n,'taxa,',len(rows),'unresolved or resolved trees,',tested,'tested profile/budget pairs')
    taxa=frozenset(range(3))
    profile=[frozenset((taxa-{v},)) for v in taxa]
    w=solve(taxa,profile,2)
    assert w and len(w[2])-len(w[1])+1==2 and answer([switch_clusters(w,taxa)],profile)
    print('Rank-two witness reconstructed for all three rooted triplets')
