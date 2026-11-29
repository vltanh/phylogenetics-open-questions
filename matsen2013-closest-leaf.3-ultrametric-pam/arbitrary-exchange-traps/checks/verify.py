#!/usr/bin/env python3
"""Independent exact checks; these do not replace the arbitrary-k proof."""
from itertools import combinations
from math import comb


def instance(k):
    assert k >= 2
    radius = [1] + [6*k+1]*(k-1) + [2]*k
    mass = [5*k*(2*k+1)] + [6*k+1]*(k-1) + [6*k*(2*k+1)]*k
    dist = [[0 if x == y else radius[x]+radius[y] for y in range(2*k)]
            for x in range(2*k)]
    return radius, mass, dist


def verify(k):
    radius, mass, dist = instance(k)
    assert all(r > 0 for r in radius) and all(w > 0 for w in mass)
    n = 2*k
    assert all(dist[x][y] == dist[y][x] and
               dist[x][z] <= dist[x][y]+dist[y][z]
               for x in range(n) for y in range(n) for z in range(n))
    bad, good = frozenset(range(k)), frozenset(range(k, n))
    baseline = 18*k*k*(2*k+1)
    gap, slope = 6*k+3, 12*k*k-3
    scores = {}
    for choice in combinations(range(n), k):
        s = frozenset(choice)
        actual = sum(mass[x]*min(dist[x][y] for y in s) for x in range(n))
        # Count directly by label class; no reduced-model computation of actual.
        j = len(s & good)
        expected = baseline + (2*j if 0 in s else (k-j)*slope-gap)
        assert actual == expected, (k, s, actual, expected)
        assert len(s-bad) == j
        if s not in (bad, good):
            assert actual >= baseline+2
        scores[s] = actual
    assert scores[bad] == baseline
    assert scores[good] == baseline-gap
    assert [s for s, c in scores.items() if c < baseline] == [good]
    minimum = min(scores.values())
    assert sum(c == minimum for c in scores.values()) == 1
    assert len(scores) == comb(n, k)
    return {"k": k, "leaves": n, "selections": len(scores),
            "bad_cost": baseline, "optimal_cost": baseline-gap,
            "minimum_escape_radius": k}


if __name__ == "__main__":
    import json
    results = [verify(k) for k in range(2, 9)]
    print(json.dumps({"status": "passed", "results": results}, indent=2))
