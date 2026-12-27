"""Independent checks of the represented-locus denominator and padded reduction.

The general proof is algebraic; these checks start with actual nested gene trees
to detect a mismatch between the reduction and the score extracted from source.
"""
from fractions import Fraction as Q
from itertools import combinations, product

from independent_review import (
    graph_profile, intraspecific_components, leaves, reconciliation,
    triplet_signature,
)


def represented_score(trees, colour):
    duplication = sum(reconciliation(t, colour)[1] for t in trees)
    represented = [sum(any(colour[x] == s for x in leaves(t)) for t in trees)
                   for s in (0, 1)]
    structure = Q(0)
    components = [intraspecific_components(t, colour) for t in trees]
    for aa, bb in combinations(components, 2):
        for a in aa:
            for b in bb:
                if len(leaves(a) & leaves(b)) != 3:
                    continue
                if triplet_signature(a) == triplet_signature(b):
                    s = colour[next(iter(leaves(a)))]
                    assert represented[s] > 0
                    structure += Q(2, represented[s])
    return Q(duplication, 2) + structure / 2


def qdiv(a, b):
    assert b >= 0 and (b != 0 or a == 0)
    return Q(a, b) if b else Q(0)


def clone_formula(n, edges, colour):
    m = len(edges)
    h = sum(colour[u] != colour[n+u] for u, v in edges)
    mono = [sum(colour[u] == colour[n+u] == colour[v] == s
                for u, v in edges) for s in (0, 1)]
    a, b = mono
    return h + (qdiv(a, m-b) + qdiv(b, m-a)) / 2


def all_small_graphs():
    possible = list(combinations(range(3), 2))
    for flags in product((0, 1), repeat=len(possible)):
        edges = [e for e, f in zip(possible, flags) if f]
        if edges:
            yield edges


def main():
    literal = padded = threshold_checks = gap_checks = 0
    for edges in all_small_graphs():
        trees = graph_profile(3, edges)
        active = sorted(set.union(*(set(leaves(t)) for t in trees)))
        for cc in product((0, 1), repeat=len(active)):
            colour = dict(zip(active, cc))
            actual = represented_score(trees, colour)
            assert actual == clone_formula(3, edges, colour)
            if any(colour[u] != colour[3+u] for u, v in edges):
                assert actual >= 1
            literal += 1

        m = len(edges)
        padding = m*m + 1
        n = 3 + 2*padding
        padded_edges = edges + [(3+2*i, 4+2*i) for i in range(padding)]
        big_m = len(padded_edges)
        assert big_m == m*m + m + 1
        padded_trees = graph_profile(n, padded_edges)
        for cc in product((0, 1), repeat=3):
            colour = dict(enumerate(cc))
            for i in range(padding):
                colour[3+2*i], colour[4+2*i] = 0, 1
            colour.update({n+u: colour[u] for u, v in padded_edges})
            actual = represented_score(padded_trees, colour)
            assert actual == clone_formula(n, padded_edges, colour)
            a0 = sum(cc[u] == cc[v] == 0 for u, v in edges)
            b0 = sum(cc[u] == cc[v] == 1 for u, v in edges)
            cut = m-a0-b0
            for k in range(1, m+1):
                t = m-k
                tau = Q(t, 2*(big_m-t))
                assert (actual <= tau) == (cut >= k)
                # Every possible monochromatic-color count of disjoint padding
                # edges is realizable; all remaining padding edges can be cut.
                for extra_a in range(padding+1):
                    for extra_b in range(padding-extra_a+1):
                        a, b = a0+extra_a, b0+extra_b
                        score = (qdiv(a, big_m-b)+qdiv(b, big_m-a))/2
                        if score <= tau:
                            assert cut >= k
                        threshold_checks += 1
            padded += 1

    for m in range(1, 31):
        big_m = m*m+m+1
        for t in range(m):
            tau = Q(t, 2*(big_m-t))
            assert 0 <= tau < 1
            assert tau < Q(t+1, 2*big_m)
            gap_checks += 1
    print({'literal_normalized_profiles': literal,
           'actual_padded_witnesses': padded,
           'padding_count_threshold_checks': threshold_checks,
           'rational_gap_checks': gap_checks})


if __name__ == '__main__':
    main()
