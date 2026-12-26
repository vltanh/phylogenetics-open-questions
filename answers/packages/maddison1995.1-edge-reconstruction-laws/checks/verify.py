#!/usr/bin/env python3
"""Deterministic exact checks against full true-history/reconstruction enumeration."""
import json
from fractions import Fraction as F
from itertools import product
from edge_laws import ExactTree, compatible_pairs, normalize


def main():
    counts = {"clamp_vectors": 0, "tree_edge_laws": 0, "score_free_laws": 0}
    for B in range(3):
        for q in (2, 3):
            vectors = list(product(range(B + 3), repeat=q))
            costs = [tuple(tuple((a + 2 * b + seed) % (B + 1) for b in range(q))
                           for a in range(q)) for seed in range(B + 1)]
            for l in vectors:
                for r in vectors:
                    ml, dl = normalize(l, B)
                    mr, dr = normalize(r, B)
                    for c in costs:
                        raw_min, raw_pairs = compatible_pairs(l, r, c)
                        extra, capped_pairs = compatible_pairs(dl, dr, c)
                        assert raw_min == ml + mr + extra
                        assert raw_pairs == capped_pairs
                        counts["clamp_vectors"] += 1
    # Fully asymmetric, branch-heterogeneous finite Markov models; zero entries
    # and nonuniform root priors are included. This checks the outside messages.
    shapes = [((0, 1), (0, 2)),
              ((0, 1), (0, 2), (2, 3), (2, 4)),
              ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6))]
    for q in (2, 3):
        for shape in shapes:
            for seed in range(3):
                p, c = {}, {}
                for i, edge in enumerate(shape):
                    rows = [[(a + 2 * b + i + seed) % 5 for b in range(q)]
                            for a in range(q)]
                    rows = [row if sum(row) else [1] * q for row in rows]
                    p[edge] = [tuple(F(x, sum(row)) for x in row) for row in rows]
                    c[edge] = [tuple(int(a != b) if seed == 0 else
                                     (2 * a + b + i + seed) % 3 for b in range(q))
                               for a in range(q)]
                prior = [F(a + 1, q * (q + 1) // 2) for a in range(q)]
                tree = ExactTree(shape, 0, prior, p, c)
                for edge in shape:
                    assert tree.edge_law(edge) == tree.enumeration_law(edge)
                    counts["tree_edge_laws"] += 1
                    assert tree.edge_law(edge, False) == tree.enumeration_law(edge, False)
                    counts["score_free_laws"] += 1
    # Same marginal zero sets, different one-above sets, different optimum edge
    # support. This blocks a tempting Fitch-set-only branch estimator.
    c = ((0, 1), (1, 0))
    _, p1 = compatible_pairs((0, 1), (1, 0), c)
    _, p2 = compatible_pairs((0, 2), (2, 0), c)
    assert p1 == ((0, 0), (0, 1), (1, 1))
    assert p2 == ((0, 1),)
    print(json.dumps(counts, indent=2))
    return counts


if __name__ == "__main__":
    main()
