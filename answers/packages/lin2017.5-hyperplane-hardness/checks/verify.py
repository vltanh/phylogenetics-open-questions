#!/usr/bin/env python3
"""Independent exact-rational replay of the finite hyperplane/Vertex Cover reduction.
The gap evaluator sorts actual full rows; the decoder only uses the reduced graph loss.
No experiment replaces the uniform proof in docs/paper.tex and lean/.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
import json


def observations(n, edges):
    M = n + 1
    for i in range(n):
        yield [Q(-1)] + [Q(0 if j == i else -M) for j in range(n)]
    for i, j in edges:
        yield [Q(0)] + [Q(0 if k in (i, j) else -M) for k in range(n)]


def gap(scores):
    s = sorted(scores)
    return s[1] - s[0]


def loss(n, edges, x):
    apex = [Q(0)] + list(map(Q, x))
    return sum((gap([a - b for a, b in zip(apex, u)])
                for u in observations(n, edges)), Q(0))


def reduced(edges, x):
    return sum((1-v for v in x), Q(0)) + sum((min(x[i], x[j]) for i, j in edges), Q(0))


def decode(n, edges, x):
    """Return a cover whose cardinality is at most actual tropical loss.
    Uses exact comparisons; endpoint rounding is deterministic.
    """
    old = loss(n, edges, x)
    if old >= n:
        return set(range(n)), old
    z = [min(Q(1), max(Q(0), Q(v))) for v in x]
    assert reduced(edges, z) <= old
    for i in range(n):
        prior = reduced(edges, z)
        z[i] = Q(0) if sum((z[j] if i == k else z[k]
                          for k, j in edges if i in (k, j)), Q(0)) >= 1 else Q(1)
        assert reduced(edges, z) <= prior
    cover = {i for i, v in enumerate(z) if v == 0}
    for i, j in edges:
        if i not in cover and j not in cover:
            cover.add(i)
    assert all(i in cover or j in cover for i, j in edges)
    assert len(cover) <= reduced(edges, z) <= old
    return cover, old


def vertex_cover(n, edges):
    for k in range(n+1):
        for subset in combinations(range(n), k):
            S = set(subset)
            if all(i in S or j in S for i, j in edges):
                return S


def main():
    rng = Random(201705)
    graph_count = candidate_count = binary_count = 0
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        masks = range(1 << len(possible))
        for mask in masks:
            E = [e for j, e in enumerate(possible) if mask >> j & 1]
            optimum = vertex_cover(n, E)
            graph_count += 1
            witness = [Q(0 if i in optimum else 1) for i in range(n)]
            assert loss(n, E, witness) == len(optimum)
            # Full binary score identity, including noncovers, from actual rows.
            for x in product((Q(0), Q(1)), repeat=n):
                assert loss(n, E, x) == reduced(E, x)
                binary_count += 1
            # Outside the cube, at boundaries, and far outside the localization interval.
            candidates = [[Q(rng.randint(-4*n, 4*n), rng.choice((1, 2, 3, 5)))
                           for _ in range(n)] for _ in range(18)]
            candidates += [[Q(1-n)]*n, [Q(1-n)-Q(1,3)]*n,
                           [Q(0)]*n, [Q(1)]*n, [Q(n+2)]*n]
            for x in candidates:
                S, f = decode(n, E, x)
                assert len(optimum) <= len(S) <= f
                candidate_count += 1
    # A too-small suppression constant really can invalidate the reduction.
    n = 6
    E = list(combinations(range(1, n), 2))
    x = [Q(-2)] + [Q(-1)]*(n-1)
    bad_rows = [[Q(-1)] + [Q(0 if j == i else -1) for j in range(n)] for i in range(n)]
    bad_rows += [[Q(0)] + [Q(0 if k in (i,j) else -1) for k in range(n)] for i,j in E]
    bad = sum(gap([a-b for a,b in zip([Q(0)]+x,u)]) for u in bad_rows)
    assert bad == 2 < len(vertex_cover(n,E)) == 4
    print(json.dumps({"graphs": graph_count, "full_binary_row_checks": binary_count,
                      "rational_candidate_decodings": candidate_count,
                      "unsafe_constant_suppression_counterexample": str(bad),
                      "status":"PASS"}, indent=2))

def hyper_observations(n, sets):
    M = n + 1
    for i in range(n):
        yield [Q(-1)] + [Q(0 if j == i else -M) for j in range(n)]
    for S in sets:
        assert S
        yield [Q(0)] + [Q(0 if j in S else -M) for j in range(n)]


def hyper_loss(n, sets, x):
    a = [Q(0)] + list(map(Q, x))
    return sum((gap([ai-ui for ai,ui in zip(a,u)]) for u in hyper_observations(n,sets)), Q(0))


def hyper_reduced(sets, x):
    return sum((1-v for v in x), Q(0)) + sum((min(x[i] for i in S) for S in sets), Q(0))


def decode_hyper(n, sets, x):
    old = hyper_loss(n, sets, x)
    if old >= n:
        return set(range(n)), old
    z = [min(Q(1), max(Q(0), Q(v))) for v in x]
    assert hyper_reduced(sets, z) <= old
    for i in range(n):
        prior = hyper_reduced(sets, z)
        z[i] = Q(0)
        f0 = hyper_reduced(sets, z)
        z[i] = Q(1)
        f1 = hyper_reduced(sets, z)
        z[i] = Q(0) if f0 <= f1 else Q(1)
        assert hyper_reduced(sets, z) <= prior
    hit = {i for i,v in enumerate(z) if v == 0}
    for S in sets:
        if not (hit & S):
            hit.add(min(S))
    assert all(hit & S for S in sets)
    assert len(hit) <= hyper_reduced(sets,z) <= old
    return hit,old


def hitting_set(n, sets):
    for k in range(n+1):
        for C in combinations(range(n),k):
            C=set(C)
            if all(C&S for S in sets):
                return C


def check_hypergraphs():
    rng=Random(2017051)
    families=decodings=binary=0
    for n in range(1,7):
        subsets=[set(i for i in range(n) if bits>>i&1) for bits in range(1,1<<n)]
        if n<=3:
            samples=[[S for j,S in enumerate(subsets) if bits>>j&1] for bits in range(1<<len(subsets))]
        else:
            samples=[rng.sample(subsets,rng.randrange(len(subsets)+1)) for _ in range(80)]
        for H in samples:
            C=hitting_set(n,H)
            x=[Q(0 if i in C else 1) for i in range(n)]
            assert hyper_loss(n,H,x)==len(C)
            families+=1
            for x in product((Q(0),Q(1)),repeat=n):
                assert hyper_loss(n,H,x)==hyper_reduced(H,x)
                binary+=1
            for _ in range(24):
                x=[Q(rng.randrange(-5*n,5*n+1),rng.choice((1,2,3,5))) for _ in range(n)]
                out,f=decode_hyper(n,H,x)
                assert len(C)<=len(out)<=f
                decodings+=1
    print(json.dumps({"hypergraph_families":families,"hypergraph_binary_row_checks":binary,
                      "hypergraph_candidate_decodings":decodings,"status":"PASS"},indent=2))


if __name__ == '__main__':
    main()
    check_hypergraphs()
