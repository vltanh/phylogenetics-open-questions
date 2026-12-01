"""Independent enumeration of all small networks by adjacency matrices and all partial trees."""
from collections import Counter
from itertools import combinations,product
from random import Random
from overlap import solve, labels, restrictions, acyclic, fork
from components import solve_components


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


if __name__=='__main__':
    rng=Random(23)
    for n in (2,3,4):
        x = frozenset(range(n))
        domains = [frozenset(s) for k in range(1,n+1) for s in combinations(x,k)]
        oracle = []
        for r in (0,1):
            count=0
            display_sets=set()
            for root,V,A in networks(n,r):
                count+=1
                sets=restrictions(V,A,root,x,domains)
                display_sets.add(frozenset().union(*sets.values()))
            oracle.extend((r,s) for s in display_sets)
            print(f'{n} labels, rank {r}: {count} topologically ordered labelled networks, {len(display_sets)} distinct display profiles')
        all_trees=sorted(frozenset().union(*(s for r,s in oracle)),key=repr)
        if n<=3:
            # Restrict to unions equal to X when comparing against networks on X.
            groups = [p for size in range(1,len(all_trees)+1) for p in combinations(all_trees,size)]
        else:
            groups = [rng.sample(all_trees,rng.randrange(1,8)) for _ in range(250)]
            for r,s in oracle[::3]:
                seq=sorted(s,key=repr)
                groups.append(rng.sample(seq,min(6,len(seq))))
        checks=0
        for group in groups:
            if frozenset().union(*map(labels,group))!=x:
                continue
            minimum=min((r for r,s in oracle if set(group)<=s),default=2)
            for k in (0,1):
                result=solve(group,k)
                result2=solve_components(group,k)
                assert (result is not None)==(result2 is not None)==(minimum<=k), (group,k,result,result2)
                if result2 is not None:
                    r2,v2,a2=result2
                    assert len(a2)-len(v2)+1==minimum and acyclic(v2,a2)
                    displayed=restrictions(v2,a2,r2,x,domains)
                    assert all(t in displayed[labels(t)] for t in group)
                if result is not None:
                    root,V,A=result
                    assert acyclic(V,A)
                    assert len(A)-len(V)+1==minimum
                    m=restrictions(V,A,root,x,domains)
                    assert all(t in m[labels(t)] for t in group)
                checks+=1
        print(f'{n} labels: {checks} profile/budget checks')
    # Three full rooted triplets require at least two reticulations and can be realized by two.
    trio=[fork(fork(x,y),z) for x,y,z in ((0,1,2),(0,2,1),(1,2,0))]
    for fn in (solve,solve_components):
        root,verts,arcs=fn(trio,2)
        assert len(arcs)-len(verts)+1==2 and acyclic(verts,arcs)
        full=frozenset(range(3))
        assert set(trio)<=restrictions(verts,arcs,root,full,[full])[full]
    # For p=2 the two disjoint leaf domains can each have arbitrarily many missing labels.
    def caterpillar(xs):
        result=xs[0]
        for v in xs[1:]:result=fork(result,v)
        return result
    disjoint=[caterpillar(list(range(25))),caterpillar(list(range(25,50)))]
    r,v,a=solve_components(disjoint,0)
    x=frozenset(range(50))
    assert len(a)-len(v)+1==0
    sets=restrictions(v,a,r,x,[labels(t) for t in disjoint])
    assert all(t in sets[labels(t)] for t in disjoint)
    print('Both rank-two witnesses and a disjoint-domain p=2, ell=50 component witness verified')
