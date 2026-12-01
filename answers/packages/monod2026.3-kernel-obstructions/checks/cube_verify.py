"""Independent exact check of the fixed-taxon supremum-norm realization."""
from fractions import Fraction as F
from itertools import combinations
import random

rng = random.Random(1989)
checks = 0
triples = 0
for q in range(6, 13):
    points = [[F(rng.randint(-20, 20), 3) for _ in range(3)] for _ in range(8)]
    points.append(points[0][:])
    radius = sum(abs(t) for p in points for t in p)
    trees = []
    for p in points:
        paired = [t for v in p for t in (v / 2, -v / 2)]
        heights = [(radius + 1) * (k + 1) + radius + paired[k if k < 6 else 0]
                   for k in range(q)]
        assert heights[0] > 0 and all(a < b for a, b in zip(heights, heights[1:]))
        edge = {(a, b): heights[b - 1] for a, b in combinations(range(q + 1), 2)}
        for a, b, c in combinations(range(q + 1), 3):
            assert edge[a, b] < edge[a, c] == edge[b, c]
            triples += 1
        trees.append(list(edge.values()))
    for i, u in enumerate(trees):
        for j, v in enumerate(trees):
            delta = [a - b for a, b in zip(u, v)]
            assert max(delta) - min(delta) == max(abs(a - b) for a, b in zip(points[i], points[j]))
            checks += 1

print({"fixed_taxon_counts": 7, "exact_distance_checks": checks,
       "strict_ultrametric_triples": triples, "duplicate_points_included": True})
