#!/usr/bin/env python3
"""Independent graph/path checks of the paper's exact matrix statements.

Graph generation and path products do not use the recursive Lean tree model.
Fraction arithmetic verifies all tree identities. NumPy eigenvalues check
operator-norm assertions numerically; these checks are not formal verification.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, product
from math import log2, sqrt
from pathlib import Path
import json
import random

import numpy as np


def tree(n: int, rng: random.Random) -> tuple[set[int], list[tuple[int, int]]]:
    """Start with a tripod and subdivide an edge for every new leaf."""
    leaves = {0, 1, 2}
    edges = [(n, i) for i in leaves]
    for leaf in range(3, n):
        u, v = edges.pop(rng.randrange(len(edges)))
        w = n + leaf - 2
        edges += [(u, w), (w, v), (w, leaf)]
        leaves.add(leaf)
    return leaves, edges


def kernel(n: int, edges: list[tuple[int, int]], weights) -> list[list[F]]:
    adj: dict[int, list[tuple[int, F]]] = {}
    for (u, v), w in zip(edges, weights):
        adj.setdefault(u, []).append((v, w))
        adj.setdefault(v, []).append((u, w))
    B = [[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        stack = [(i, -1, F(1))]
        while stack:
            u, parent, value = stack.pop()
            if u < n and u != i:
                B[i][u] = value
            stack.extend((v, u, value * w) for v, w in adj[u] if v != parent)
    return B


def opnorm(A) -> float:
    return float(np.max(np.abs(np.linalg.eigvalsh(np.array(A, dtype=float)))))


def source_radius(n: int, delta: F, xi: F):
    if delta * delta > F(1, 2):
        return delta**3 * (1 - xi**2) / 2
    exponent = log2(n / 2)
    if exponent.is_integer():
        return (2 * delta**2) ** int(exponent) * delta * (1 - xi**2) / 4
    return (2 * float(delta)**2) ** exponent * float(delta) * (1 - float(xi)**2) / 4


def run() -> dict:
    rng = random.Random(20261129)
    counts = {"trees": 0, "path_entries": 0, "box_vertices": 0,
              "row_bounds": 0, "cherry_bounds": 0, "pendant_identities": 0,
              "positive_spike_witnesses": 0, "strict_upper_witnesses": 0}
    max_vertex_error = 0.0
    min_reverse_gap = float("inf")
    for n in [4, 5, 6, 8, 12, 20, 32]:
        for q in [F(1, 2), F(3, 4), F(9, 10), F(99, 100)]:
            eta = q*q
            for rep in range(3):
                _, edges = tree(n, rng)
                delta = eta * F(4, 5)
                xi = eta + (1 - eta) / 10
                weights = [delta + (eta-delta) * F(rng.randint(1, 5), 5) for _ in edges]
                weights[0] = eta  # eta is attained, hence q is the exact Atteson parameter.
                B = kernel(n, edges, weights)
                pairs = list(combinations(range(n), 2))
                assert all(0 < B[i][j] <= eta**2 for i, j in pairs)
                assert all(B[i][j] == B[j][i] for i, j in pairs)
                counts["trees"] += 1
                counts["path_entries"] += len(pairs)
                r = min(B[i][j] for i, j in pairs)
                a = (1-q)*r
                u = 1/q - 1
                z = float(u)*opnorm(B)
                b = source_radius(n, delta, xi)
                assert 0 < float(b) <= float(delta**3*(1-xi**2)/2) + 1e-15
                assert z > float(b)
                min_reverse_gap = min(min_reverse_gap, z-float(b))

                assert max(B[i][j] for i, j in pairs) >= delta**2
                counts["cherry_bounds"] += 1
                if delta >= F(1, 2):
                    assert all(sum(row) >= 2*delta**2 for row in B)
                    counts["row_bounds"] += n

                # A rational pendant multiplier inside the allowed range.
                c = 2 / (1 + q)
                t = c*c - 1
                assert 0 < t <= u
                scaled = [w*c if i < n or j < n else w for (i, j), w in zip(edges, weights)]
                assert all(0 < w < 1 for w in scaled)
                B2 = kernel(n, edges, scaled)
                for i, j in pairs:
                    assert B2[i][j] == (1+t)*B[i][j]
                counts["pendant_identities"] += len(pairs)

                # Exhaust all interval vertices, not a sample, for 4 and 5 leaves.
                if n <= 5:
                    largest = 0.0
                    for signs in product([0, 1], repeat=len(pairs)):
                        E = [[F(0) for _ in range(n)] for _ in range(n)]
                        for bit, (i, j) in zip(signs, pairs):
                            E[i][j] = E[j][i] = (u if bit else q-1)*B[i][j]
                        largest = max(largest, opnorm(E))
                        counts["box_vertices"] += 1
                    err = abs(largest-z)
                    max_vertex_error = max(max_vertex_error, err)
                    assert err < 1e-10

                if float(b) > float(a):
                    s = (float(a)+min(float(b), float(r))) / 2
                    i, j = min(pairs, key=lambda ij: B[ij[0]][ij[1]])
                    E = np.zeros((n, n))
                    E[i, j] = E[j, i] = -s
                    assert opnorm(E) < float(b)
                    assert 0 < float(B[i][j])-s < 1
                    assert -s < -float((1-q)*r)
                    counts["positive_spike_witnesses"] += 1

                t = (float(u) + float(b)/opnorm(B)) / 2
                assert 0 < t < float(u)
                assert t*opnorm(B) > float(b)
                assert all(0 < (1+t)*float(B[i][j]) < 1 for i, j in pairs)
                counts["strict_upper_witnesses"] += 1

    examples = []
    for w, delta, xi in [(F(81,100), F(4,5), F(41,50)),
                         (F(1,4), F(6,25), F(13,50))]:
        q = F(9,10) if w == F(81,100) else F(1,2)
        a = (1-q)*w**3
        b = source_radius(4, delta, xi)
        z = (1/q-1)*(w*w+2*w**3)
        examples.append({"edge_affinity": str(w), "delta": str(delta), "xi": str(xi),
                         "inner": str(a), "snj": str(b), "outer": str(z),
                         "inner_decimal": float(a), "snj_decimal": float(b),
                         "outer_decimal": float(z),
                         "relation": "incomparable" if b > a else "SNJ strictly contained in Atteson"})
    return {"counts": counts, "largest_vertex_norm_error": max_vertex_error,
            "smallest_reverse_radius_gap": min_reverse_gap, "examples": examples,
            "exact_checks": "Fraction path products, range bounds, cherry/row bounds, pendant scaling",
            "numerical_checks": "NumPy eigvalsh for norms and box vertices; noninteger powers use float",
            "formal_verification": "separate from this Python checker; see VERIFICATION.md"}


if __name__ == "__main__":
    report = run()
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))
