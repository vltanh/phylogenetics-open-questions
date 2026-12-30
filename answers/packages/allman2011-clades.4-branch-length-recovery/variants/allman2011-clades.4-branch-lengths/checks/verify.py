"""Exact finite MSC checks by summing ranked pair mergers."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, prod


def clusters(tree):
    if isinstance(tree, int):
        return {1 << tree}
    a,b = map(clusters, tree)
    return a | b | {max(a) | max(b)}


def unrestricted():
    a,b,c,d = range(4)
    rows = [[(a,((b,d),c)), ((a,(b,c)),d), (((a,b),d),c)],
            [(a,((b,c),d)), (((a,b),c),d), ((a,(b,d)),c)]]
    totals = []
    for row in rows:
        events = [clusters(tree) for tree in row]
        totals.append(Counter(mask for g in events for mask in g))
        hits = sum(any((mask & 7) == 3 for mask in g) for g in events)
        assert hits == len(totals)
    assert totals[0] == totals[1]


@cache
def count_law(n,x):
    """Pure death transition from n lineages, by partial fractions."""
    rates = [comb(k,2) for k in range(1,n+1)]
    law = {}
    for j in range(n):
        d = rates[j:]
        law[j+1] = prod(d[1:]) * sum(
            x**u / prod(v-u for v in d if u != v) for u in d)
    assert all(p >= 0 for p in law.values()) and sum(law.values()) == 1
    return law


def edge_law(incoming,x):
    out = Counter()
    for (roots,forest),prob in incoming.items():
        n = len(roots)
        law = count_law(n,x)
        stack = [(roots,forest,prob)]
        while stack:
            r,g,p = stack.pop()
            size = len(r)
            if law[size]:
                out[r,g] += p*law[size]
            if size > 1 and any(law[j] for j in range(1,size)):
                for a,b in combinations(r,2):
                    u = a | b
                    stack.append(((r-{a,b}) | {u},g | {u},p/comb(size,2)))
    assert sum(out.values()) == 1
    return out


def distribution(tree,x):
    if isinstance(tree,int):
        leaf = frozenset([1<<tree])
        return {(leaf,leaf):Q(1)}
    a,b = (distribution(t,x) for t in tree)
    incoming = Counter()
    for ((ra,ga),pa),((rb,gb),pb) in product(a.items(),b.items()):
        incoming[ra|rb,ga|gb] += pa*pb
    return edge_law(incoming,x.get(max(clusters(tree)),Q(0)))


def clades(tree,x):
    out = Counter()
    for (roots,forest),p in distribution(tree,x).items():
        assert len(roots) == 1
        for mask in forest:
            out[mask] += p
    assert {mask for mask,v in out.items() if v > Q(1,3)} <= clusters(tree)
    for e,z in x.items():
        assert out[e] <= 1-Q(2,3)*z
    return out


def verify(tree):
    all_masks = clusters(tree)
    edges = sorted(c for c in all_masks if c.bit_count() > 1 and c != max(all_masks))
    for e in edges:
        for z in [Q(0),Q(1,5),Q(2,3),Q(1)]:
            y = clades(tree,{e:z})
            for c in all_masks:
                assert y[c] == 1 - (Q(2,3)*z if c == e else 0)
    short = {e:Q(j+1,j+2) for j,e in enumerate(edges)}
    long = {e:Q(1,100+j) for j,e in enumerate(edges)}
    near = {e:Q(1,101+j) for j,e in enumerate(edges)}
    p = clades(tree,long)
    for other in (near,short):
        q = clades(tree,other)
        assert max(abs(long[e]-other[e]) for e in edges) <= 3*max(abs(p[e]-q[e]) for e in edges)


if __name__ == "__main__":
    unrestricted()
    for tree in [((0,1),2), ((0,1),(2,3)), (((0,1),2),3),
                 (((0,1),2),(3,4)), (((0,1),(2,3)),4), ((((0,1),2),3),4)]:
        verify(tree)
    print("Exact merger laws, marginals, triple example, boundary identities and residual tests passed.")
