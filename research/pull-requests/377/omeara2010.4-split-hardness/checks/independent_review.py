"""Independent exact checks from actual rooted triplets and LCA reconciliation.

No claim of proving the unrestricted complexity result by finite testing.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import random


def leaves(t):
    if isinstance(t, int):
        return frozenset((t,))
    return leaves(t[0]) | leaves(t[1])


def reconciliation(t, colour):
    if isinstance(t, int):
        return colour[t], 0
    a, da = reconciliation(t[0], colour)
    b, db = reconciliation(t[1], colour)
    here = a if a == b else 2
    return here, da + db + int(here == 2 and (a == 2 or b == 2))


def intraspecific_components(t, colour):
    ll = leaves(t)
    if len({colour[a] for a in ll}) == 1:
        return [t]
    assert not isinstance(t, int)
    return intraspecific_components(t[0], colour) + intraspecific_components(t[1], colour)


def triplet_signature(t):
    assert not isinstance(t, int)
    a, b = t
    if isinstance(a, int):
        a, b = b, a
    assert isinstance(b, int) and isinstance(a, tuple)
    return frozenset(leaves(a)), b


def score(trees, colour, w):
    d = sum(reconciliation(t, colour)[1] for t in trees)
    structure = Q(0)
    components = [intraspecific_components(t, colour) for t in trees]
    for aa, bb in combinations(components, 2):
        for a in aa:
            for b in bb:
                common = leaves(a) & leaves(b)
                if len(common) < 3:
                    continue
                assert len(common) == 3
                if triplet_signature(a) == triplet_signature(b):
                    structure += 2  # exact neutral three-lineage tail: 1/(1/3)-1
    return w * structure / len(trees) + (1-w) * d


def graph_profile(n, edges):
    return [((u, n+u), v) for u,v in edges for _ in range(2)]


def fixed_weight_audit():
    cases = checks = 0
    n = 4
    possible = list(combinations(range(n), 2))
    for flags in product((0, 1), repeat=len(possible)):
        edges = [e for e, f in zip(possible, flags) if f]
        if not edges:
            continue
        trees = graph_profile(n, edges)
        active = sorted(set.union(*(set(leaves(t)) for t in trees)))
        original = sorted({x for e in edges for x in e})
        best = None
        maxcut = max(sum(c[u] != c[v] for u,v in edges)
                     for cc in product((0,1), repeat=len(original))
                     for c in [dict(zip(original,cc))])
        for cc in product((0,1), repeat=len(active)):
            if len(set(cc)) == 1:
                continue
            c = dict(zip(active,cc))
            val = score(trees,c,Q(1,2))
            h = sum(c[u] != c[n+u] for u,v in edges)
            b = sum(c[u] != c[n+u] and c[u] == c[v] for u,v in edges)
            uncut = sum(c[u] == c[v] for u,v in edges)
            assert val == Q(uncut-b, 2*len(edges)) + h
            best = val if best is None else min(best,val)
            checks += 1
        assert best == Q(len(edges)-maxcut,2*len(edges))
        cases += 1
    return cases, checks


def signed_cut_audit():
    rng = random.Random(20261129)
    cases = checks = 0
    n = 5
    all_trees = [((a,b),c) for a,b,c in product(range(n),repeat=3) if a<b and c not in (a,b)]
    for _ in range(40):
        trees = [rng.choice(all_trees) for _ in range(rng.randint(1,12))]
        w = rng.choice([Q(0),Q(1,5),Q(1,2),Q(9,10),Q(1)])
        r = Counter((leaves(t),triplet_signature(t)) for t in trees)
        h = Counter()
        for (ss,shape), count in r.items():
            h[ss] += count*(count-1)//2
        constants = 2*w*sum(h.values())/len(trees)
        weights = Counter()
        for t in trees:
            weights[tuple(sorted(triplet_signature(t)[0]))] += 1-w
        for ss,v in h.items():
            for e in combinations(sorted(ss),2):
                weights[e] -= w*v/len(trees)
        for cc in product((0,1),repeat=n):
            c = dict(enumerate(cc))
            predicted = constants + sum(v for (a,b),v in weights.items() if c[a]!=c[b])
            assert score(trees,c,w) == predicted
            checks += 1
        cases += 1
    return cases, checks


if __name__ == '__main__':
    print('fixed-default-weight:', fixed_weight_audit())
    print('signed-cut-identity:', signed_cut_audit())
