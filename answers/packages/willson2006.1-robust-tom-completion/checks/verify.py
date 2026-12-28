#!/usr/bin/env python3
"""Independent exact checks generated from directed graphs and originating weights."""
from __future__ import annotations

from fractions import Fraction as Q
import importlib.util
from itertools import combinations, product
from pathlib import Path
import random
import sys

module_path = Path(__file__).resolve().parents[1] / "algorithm" / "reconstruct.py"
spec = importlib.util.spec_from_file_location("tom_reconstruct", module_path)
assert spec and spec.loader
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
reconstruct = module.reconstruct


def grid(m: int, n: int, zero_top: bool = False):
    vertices = list(product(range(m + 1), range(n + 1)))
    edges = {(v, w) for v in vertices for w in vertices
             if (w[0] == v[0] + 1 and w[1] == v[1])
             or (w[0] == v[0] and w[1] == v[1] + 1)}
    h = {v: Q(1 + ((7 * v[0] + 3 * v[1]) % 5), 1) for v in vertices}
    h[(0, 0)] = Q(0)
    if zero_top:
        h[(m, n)] = Q(0)
    return vertices, edges, h, (0, 0)


def diamonds(k: int, zero_last: bool = False):
    vertices = [0]
    edges = set()
    last = 0
    for _ in range(k):
        a, b, c = len(vertices), len(vertices) + 1, len(vertices) + 2
        vertices += [a, b, c]
        edges |= {(last, a), (last, b), (a, c), (b, c)}
        last = c
    h = {v: Q(1 + v % 5) for v in vertices}
    h[0] = Q(0)
    if zero_last:
        h[last] = Q(0)
    return vertices, edges, h, 0


def tree(k: int):
    vertices = list(range(k))
    edges = {((v - 1) // 3, v) for v in vertices[1:]}
    h = {v: Q(1 + v % 4) for v in vertices}
    h[0] = Q(0)
    return vertices, edges, h, 0


def verify_graph(case, seed: int):
    vertices, edges, origins, root = case
    incoming = {v: {p for p, c in edges if c == v} for v in vertices}
    outgoing = {v: {c for p, c in edges if p == v} for v in vertices}
    ancestors = {v: {v} for v in vertices}
    changed = True
    while changed:
        changed = False
        for p, c in edges:
            new = ancestors[p] - ancestors[c]
            if new:
                ancestors[c] |= new
                changed = True
    assert all(root in ancestors[v] for v in vertices)
    assert not incoming[root]
    assert origins[root] == 0
    assert all(origins[v] >= 0 for v in vertices)
    for v in vertices:
        assert all(not any(p != w != v and p in ancestors[w] and w in ancestors[v]
                           for w in vertices) for p in incoming[v]), "Arcs must be covers"
        if v != root:
            assert len(incoming[v]) in (1, 2)
            if len(incoming[v]) == 1:
                assert origins[v] > 0
            else:
                assert all(origins[p] > 0 for p in incoming[v])
    meet = {}
    for a, b in product(vertices, repeat=2):
        common = ancestors[a] & ancestors[b]
        maxima = [v for v in common if common <= ancestors[v]]
        assert len(maxima) == 1
        meet[a, b] = maxima[0]
    for a, b, c in product(vertices, repeat=3):
        assert meet[meet[a, b], c] in (meet[a, b], meet[a, c], meet[b, c])
    observed = [v for v in vertices if v == root or len(outgoing[v]) <= 1]
    # The data are built from source ancestor symmetric differences, independent
    # of the depth/MRCA and six-min formulas used by the reconstruction.
    exact = [[sum((origins[v] for v in ancestors[a] ^ ancestors[b]), Q(0))
              for b in observed] for a in observed]
    heights = {v: sum((origins[u] for u in ancestors[v]), Q(0)) for v in vertices}
    gap = min((w for w in origins.values() if w > 0), default=Q(1))
    rng = random.Random(seed)
    runs = 0
    for epsilon in (Q(0), gap / 7, gap * Q(999, 6000)):
        for mode in range(3):
            noisy = [row[:] for row in exact]
            for i, j in combinations(range(len(observed)), 2):
                sign = (-1 if (i + j) % 2 else 1) if mode == 0 else rng.choice((-1, 0, 1))
                err = epsilon * sign if mode != 2 else epsilon * Q(rng.randint(-10, 10), 10)
                noisy[i][j] += err
                noisy[j][i] += err
            result = reconstruct(noisy, observed.index(root), epsilon)
            decode = [meet[observed[a], observed[b]] for a, b in result.representatives]
            assert len(decode) == len(set(decode)) == len(vertices)
            assert set(decode) == set(vertices)
            assert {(decode[p], decode[c]) for p, c in result.edges} == edges
            assert all(decode[result.observed_vertices[i]] == v for i, v in enumerate(observed))
            for i, v in enumerate(decode):
                assert abs(result.heights[i] - heights[v]) <= 3 * epsilon / 2
                bound = (3 if len(incoming[v]) == 1 else 6) * epsilon
                assert abs(result.origins[i] - origins[v]) <= bound
                if origins[v] > 0:
                    assert result.origins[i] > 0
                for j, w in enumerate(decode):
                    assert result.ancestors[i][j] == (v in ancestors[w])
            for a, b in product(range(len(observed)), repeat=2):
                assert decode[result.candidate_classes[a, b]] == meet[observed[a], observed[b]]
            runs += 1
    return runs, len(vertices), len(observed)


def main():
    cases = [grid(m, n, zero) for m in range(1, 5) for n in range(1, 5)
             for zero in (False, True)]
    cases += [diamonds(k, zero) for k in range(1, 7) for zero in (False, True)]
    cases += [tree(k) for k in (1, 2, 3, 4, 8, 16, 31, 50)]
    results = [verify_graph(case, 20261129 + i) for i, case in enumerate(cases)]
    print(f"PASS: {len(cases)} source graphs, {sum(x[0] for x in results)} exact-rational noise trials")
    print("Verified source assumptions, all latent vertices, labels, ancestors, arcs, and weight bounds")
    print(f"Largest graph: {max(x[1] for x in results)} vertices; noise up to 0.999 * lambda / 6")


if __name__ == "__main__":
    main()
