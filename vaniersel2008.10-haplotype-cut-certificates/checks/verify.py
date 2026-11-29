#!/usr/bin/env python3
"""Independent finite checks for the haplotype cut-space lower bound.

The verifier uses only Python's standard library. Certificate construction by
exhaustive small cuts is intended for these small independent checks, not as the
inference algorithm. The lower bound itself takes O(number of input entries).
"""
from itertools import combinations, product
import json
from pathlib import Path


def blend(u, v):
    return tuple(x if x == y else 2 for x, y in zip(u, v))


def rank_f2(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def column_bound(genotypes):
    if not genotypes:
        return 0
    return max(sum(g[j] == 2 for g in genotypes)
               for j in range(len(genotypes[0])))


def lower_bound(genotypes):
    """LB_sha for distinct nontrivial rows; empty input needs no haplotypes."""
    if len(set(genotypes)) != len(genotypes):
        raise ValueError("remove duplicate genotypes first")
    if any(2 not in g for g in genotypes):
        raise ValueError("the theorem requires nontrivial genotypes")
    if not genotypes:
        return 0
    ell = column_bound(genotypes)
    return (2 * len(genotypes) + ell) // (ell + 1) + 1


def cut_size(edges, cut):
    return sum(((cut >> u) ^ (cut >> v)) & 1 for u, v in edges)


def make_certificate(q, edges, ell):
    """Extract a small-cut basis including the constant-one vector."""
    one = (1 << q) - 1
    basis = [one]
    for c in range(1 << q):
        if cut_size(edges, c) <= ell and rank_f2(basis + [c]) > len(basis):
            basis.append(c)
    if len(basis) != q:
        raise AssertionError("small cuts do not span")
    return basis[1:]


def verify_certificate(haplotypes, genotypes, edges, cuts, ell):
    q, n = len(haplotypes), len(genotypes)
    if q == 0 or len(set(haplotypes)) != q or len(set(genotypes)) != n:
        return False
    if len(edges) != n or any(2 not in g for g in genotypes):
        return False
    if len(cuts) + 1 > q or len(set(cuts)) != len(cuts):
        return False
    if any(not (0 <= c < 1 << q) for c in cuts):
        return False
    if any(not (0 <= u < q and 0 <= v < q) for u, v in edges):
        return False
    if any(blend(haplotypes[u], haplotypes[v]) != g
           for (u, v), g in zip(edges, genotypes)):
        return False
    if column_bound(genotypes) > ell:
        return False
    if rank_f2(cuts + [(1 << q) - 1]) != q:
        return False
    if any(cut_size(edges, c) > ell for c in cuts):
        return False
    lengths = [sum(((c >> u) ^ (c >> v)) & 1 for c in cuts)
               for u, v in edges]
    assert all(d >= 1 for d in lengths)
    assert lengths.count(1) <= len(cuts)
    assert 2 * n <= sum(cut_size(edges, c) for c in cuts) + len(cuts)
    assert 2 * n <= (ell + 1) * (q - 1)
    return True


def main():
    h = [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0),
         (0, 0, 1, 0), (0, 0, 0, 1)]
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
    g = [blend(h[u], h[v]) for u, v in edges]
    cuts = make_certificate(len(h), edges, 2)
    assert verify_certificate(h, g, edges, cuts, 2)
    assert lower_bound(g) == 5
    assert not verify_certificate(h, g, edges, cuts[:-1], 2)
    assert not verify_certificate(h, g + [g[0]], edges + [edges[0]], cuts, 2)
    example = dict(haplotypes=h, genotypes=g, edges=edges, cuts=cuts, ell=2,
                   lower_bound=5, number_of_haplotypes=5)
    (Path(__file__).parent / 'example.json').write_text(json.dumps(example, indent=2) + '\n')

    square_h = list(product((0, 1), repeat=2))
    square_edges = [(0, 1), (2, 3), (0, 2), (1, 3)]
    square_g = [blend(square_h[u], square_h[v]) for u, v in square_edges]
    square_cuts = make_certificate(4, square_edges, 2)
    assert verify_certificate(square_h, square_g, square_edges, square_cuts, 2)
    assert lower_bound(square_g) == 4
    assert not any(blend(u, v) == square_g[0] and blend(u, w) == square_g[1]
                   for u, v, w in product(square_h, repeat=3))

    # Every subset of at most four haplotypes in the three-dimensional cube,
    # every simple resolution graph, and every distinct induced genotype list.
    universe = list(product((0, 1), repeat=3))
    checked = 0
    for q in range(2, 5):
        for ht in combinations(universe, q):
            possible = list(combinations(range(q), 2))
            for mask in range(1, 1 << len(possible)):
                es = [e for i, e in enumerate(possible) if mask >> i & 1]
                gs = [blend(ht[u], ht[v]) for u, v in es]
                if len(set(gs)) != len(gs):
                    continue
                ell = column_bound(gs)
                cert = make_certificate(q, es, ell)
                assert verify_certificate(list(ht), gs, es, cert, ell)
                assert lower_bound(gs) <= q
                checked += 1
    print(json.dumps({'distinct_resolution_graphs_checked': checked,
                      'sharp_example': {'n': 6, 'ell': 2, 'q': 5},
                      'nonclique_optimum_example': {'n': 4, 'ell': 2, 'q': 4},
                      'malformed_certificates_rejected': 2}, indent=2))


if __name__ == '__main__':
    main()
