"""Quartet guide, optimum parsimony, and one Hogeweg--Hesper weighting update."""
from fractions import Fraction
from itertools import combinations
import json
import sys


SPLITS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def quartet_summary(rows, weights=None):
    if len(rows) != 4 or len({len(r) for r in rows}) != 1:
        raise ValueError("provide four aligned rows of equal length")
    length = len(rows[0])
    weights = [1] * length if weights is None else list(weights)
    if len(weights) != length or any(w < 0 for w in weights):
        raise ValueError("one nonnegative weight per site is required")
    evidence = [0, 0, 0]
    neutral = 0
    nuisance = {p: 0 for p in combinations(range(4), 2)}
    for col, w in zip(zip(*rows), weights):
        state_count = len(set(col))
        for h, ((i, j), (k, l)) in enumerate(SPLITS):
            if col[i] == col[j] and col[k] == col[l] and col[i] != col[k]:
                evidence[h] += w
                break
        else:
            neutral += (state_count - 1) * w
            for i, j in nuisance:
                nuisance[i, j] += w * (col[i] != col[j])
    total = sum(evidence)
    costs = [neutral + 2*total - s for s in evidence]
    nearest = [total-evidence[h]+min(nuisance[e],nuisance[f])
               for h,(e,f) in enumerate(SPLITS)]
    return costs, nearest


def weighting(rows, split):
    ((a, b), (c, d)) = SPLITS[split]
    for col in zip(*rows):
        # Every non-informative pattern takes exactly (#observed states)-1 steps.
        misfit = len(set(col)) == 2 and sorted(col.count(x) for x in set(col)) == [2, 2]
        yield Fraction(2, 3) if misfit and not (col[a] == col[b] and col[c] == col[d]) else 1


def guard(rows, separator="T"):
    if not rows:
        raise ValueError("at least one row is required")
    length = len(rows[0])
    if len({len(r) for r in rows}) != 1 or any(separator in r for r in rows):
        raise ValueError("lengths must agree and the separator must be a fresh symbol")
    return [(separator*(length+1)).join(r) for r in rows]


if __name__ == "__main__":
    rows = json.load(sys.stdin)
    costs, nearest = quartet_summary(rows)
    print(json.dumps({"splits": ["AB|CD","AC|BD","AD|BC"], "parsimony_scores": costs,
                      "minimum_pair_distances": nearest,
                      "guide_splits": [h for h,v in enumerate(nearest) if v == min(nearest)],
                      "optimal_splits": [h for h,v in enumerate(costs) if v == min(costs)]}))
