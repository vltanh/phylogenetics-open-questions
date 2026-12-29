from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from solver import (fit, distance, cross_loss, within_loss, top_pair,
                    robust_pair, bootstrap_endpoint_support, summarize, uniform_upper)

rng = Random(29112026)
counts = {"projection": 0, "optimization": 0, "boxes": 0,
          "bootstrap_vectors": 0, "witness": 0}
grid = [Q(k, 2) for k in range(5)]
for i, j in combinations(range(4), 2):
    for a, b, r in product(grid, repeat=3):
        for k in range(4):
            # Independent metric minimization over both interval breakpoints and
            # the stationary radius r when feasible.
            candidates = [(i, Q(0)), (i, a), (j, Q(0)), (j, b)]
            if r <= a:
                candidates.append((i, r))
            if r <= b:
                candidates.append((j, r))
            exact = min(distance((k, r), q)**2 for q in candidates)
            assert exact == cross_loss([(k, r, Q(1))], i, j, a, b)
            counts["projection"] += 1

for test in range(240):
    rays = rng.randrange(2, 8)
    data = [(rng.randrange(rays), Q(rng.randrange(5), 2), Q(rng.randrange(4)))
            for _ in range(rng.randrange(9))]
    result = fit(data, rays)
    candidates = [cross_loss(data, i, j, a, b)
                  for i, j in combinations(range(rays), 2) for a, b in product(grid, repeat=2)]
    candidates += [within_loss(data, i, a, b) for i in range(rays)
                   for a in grid for b in grid if a <= b]
    assert result["loss"] == min(candidates)
    for f in result["fits"]:
        if f[0] == "cross":
            _, i, j, a, b = f
            assert cross_loss(data, i, j, a, b) == result["loss"]
            assert cross_loss(data, i, j, a+3, b+5) == result["loss"]
        elif f[0] == "within":
            _, i, a, b = f
            assert within_loss(data, i, a, b) == result["loss"]
    counts["optimization"] += 1

intervals = [(Q(a), Q(b)) for a in range(3) for b in range(a, 3)]
for box in product(intervals, repeat=3):
    lo, hi = tuple(x[0] for x in box), tuple(x[1] for x in box)
    for i, j in combinations(range(3), 2):
        actual = all(top_pair(s, i, j) for s in product(*box))
        assert robust_pair(lo, hi, i, j) == actual
        counts["boxes"] += 1

sample = [(0, Q(1, 3), 1), (0, Q(2, 3), 1), (1, Q(1, 2), 1),
          (1, Q(3, 4), 1), (2, Q(1, 4), 1)]
support = bootstrap_endpoint_support(sample, 3)
maxima = summarize(sample, 3)[1]
assert all(all(v[j] <= maxima[j] < 1 for j in range(3)) for v in support)
counts["bootstrap_vectors"] = len(support)
# This covers all 5^5=3125 ordered resamples, including omitted ray cases.
assert uniform_upper(Q(3, 4), 0, 0.05) == float("inf")

p = [Q(1, 2), Q(1, 3), Q(1, 6)]
for i, j in product(range(3), repeat=2):
    if i == j:
        continue
    for a, b in product(grid, repeat=2):
        loss = sum(p[k] * (max(Q(1)-a, Q(0))**3/Q(3) if k == i else
                          max(Q(1)-b, Q(0))**3/Q(3) if k == j else Q(1, 3)) for k in range(3))
        assert loss >= Q(1, 18)
        assert (loss == Q(1, 18)) == ({i, j} == {0, 1} and a >= 1 and b >= 1)
        counts["witness"] += 1
print(counts)
