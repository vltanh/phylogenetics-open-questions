"""Independent graph and exhaustive small-table checks for the pair-distance prior."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

from distance_prior import balanced_pair_bound, canonical, distance, incident_triads, posterior_pair, topology_count


def all_trees(tips):
    graphs = [tuple((i,-1) for i in range(3))]
    for i in range(3,tips):
        node = 1-i
        graphs = [edges[:j]+edges[j+1:]+((u,node),(v,node),(i,node))
                  for edges in graphs for j,(u,v) in enumerate(edges)]
    trees = set()
    for edges in graphs:
        neighbors = defaultdict(list)
        for u,v in edges:
            neighbors[u].append(v)
            neighbors[v].append(u)

        def side(u, blocked):
            if u >= 0:
                return 1 << u
            return sum(side(v,u) for v in neighbors[u] if v != blocked)

        trees.add(frozenset(canonical(side(u,v),(1<<tips)-1)
                            for u,v in edges if u<0 and v<0))
    return sorted(trees, key=lambda t: sorted(t))


def check_triads():
    for tips in range(4,8):
        trees = set(all_trees(tips))
        assert len(trees) == topology_count(tips)
        independently_found = defaultdict(set)
        for tree in trees:
            for split in tree:
                independently_found[tree-{split}].add(tree)
        assert all(len(group)==3 for group in independently_found.values())
        assert 3*len(independently_found) == len(trees)*(tips-3)
        for tree in trees:
            incident = dict(incident_triads(tree,tips))
            actual = {other for other in trees if distance(tree,other)==1}
            predicted = set().union(*(set(group) for group in incident.values())) - {tree}
            assert actual == predicted
            assert len(incident) == tips-3
            for key in incident:
                assert set(incident[key]) == independently_found[key]
            for a,b in combinations(actual,2):
                if distance(a,b) == 1:
                    assert (tree & a) == (tree & b)
    trees = all_trees(5)
    for genes in (2,3,4):
        achieved = max(sum(distance(a,b)==1 for a,b in combinations(ts,2))
                       for ts in combinations_with_replacement(trees,genes))
        assert Q(2*achieved,genes*(genes-1)) == balanced_pair_bound(genes,3)
    return trees


def check_sparse_posterior(trees):
    a = trees[0]
    b,c = sorted((x for x in next(iter(incident_triads(a,5)))[1] if x != a), key=lambda t: sorted(t))
    d = next(x for x in trees if distance(a,x)==2)
    rows = ({a:Q(2,3),b:Q(1,3)}, {a:Q(1,5),c:Q(4,5),d:Q(1,2)}, {b:Q(1,2),c:Q(3,4),d:Q(2,5)})
    target = Q(1,2)
    evidence, near = posterior_pair(rows,5,target,0,1)
    mix = 3*target/2
    keys = {tree-{split} for tree in trees for split in tree}
    direct = Counter()
    for assignment in product(trees,repeat=3):
        shared = set.intersection(*(set(tree) for tree in assignment))
        valid = sum(key <= shared for key in keys)
        prior = ((1-mix)/len(trees) if len(set(assignment))==1 else 0) + mix*valid/(len(keys)*27)
        contribution = prior * prod(row.get(tree,0) for row,tree in zip(rows,assignment,strict=True))
        direct[distance(*assignment[:2])] += contribution
    assert evidence == sum(direct.values()) and near == direct[1]/evidence
    assert 0 < near < 1
    print(f"Synthetic pair posterior P(distance=1) = {near}.")


def check_replacement():
    trees = all_trees(4)
    pool = [trees[0],trees[0],trees[1],trees[2]]
    without = Counter(distance(x,y) for x,y in combinations(pool,2))
    with_replacement = Counter(distance(x,y) for x,y in product(pool,repeat=2))
    n = len(pool)
    for d in without:
        assert Q(with_replacement[d],n*n) == Q(n-1,n)*Q(without[d],sum(without.values())) + Q(d==0,n)


if __name__ == "__main__":
    check_sparse_posterior(check_triads())
    check_replacement()
    print("Checked all trees through seven tips, exact finite nearest-mass bounds, and posterior evidence.")
