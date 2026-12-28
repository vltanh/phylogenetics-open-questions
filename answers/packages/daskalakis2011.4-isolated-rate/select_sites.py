"""Find candidate slow columns from signs in independent pilot and test data."""

from fractions import Fraction
from itertools import combinations
from math import isqrt
import json
import sys


def fourth_root_ceiling(n):
    if n < 1:
        raise ValueError("The number of leaves must be positive")
    return isqrt(isqrt(n - 1)) + 1


def screen(pilot, pick, remove):
    """Greedily retain close pairs whose endpoints are far from earlier pairs."""
    if not pilot:
        raise ValueError("Missing pilot sites")
    n = len(pilot[0])
    if n < 3 or any(len(row) != n or set(row) - {-1, 1} for row in pilot):
        raise ValueError("Expected signs at the same leaves for each pilot site")
    if not 0 < remove < pick < 1:
        raise ValueError("Expected 0 < remove < pick < 1")
    scores = [[len(pilot)] * n for _ in range(n)]
    for a, b in combinations(range(n), 2):
        scores[a][b] = scores[b][a] = sum(row[a] * row[b] for row in pilot)
    pairs = []
    active = set(range(n))
    for a, b in combinations(range(n), 2):
        if a in active and b in active and scores[a][b] >= pick * len(pilot):
            pairs.append((a, b))
            active = {c for c in active
                      if max(scores[a][c], scores[b][c]) < remove * len(pilot)}
    return pairs


def select(pilot, test, pick, remove):
    """Return the pair list, integer scores and selected indices in input order."""
    pairs = screen(pilot, Fraction(pick), Fraction(remove))
    n = len(pilot[0])
    if any(len(row) != n or set(row) - {-1, 1} for row in test):
        raise ValueError("Expected test signs on the pilot leaf set")
    if not test or not pairs:
        return pairs, [], []
    scores = [sum(row[a] * row[b] for a, b in pairs) for row in test]
    best = max(scores)
    scale = fourth_root_ceiling(n)
    indices = [i for i, score in enumerate(scores)
               if (best - score) * scale <= 2 * len(pairs)]
    return pairs, scores, indices


if __name__ == "__main__":
    data = json.load(sys.stdin)
    pairs, scores, indices = select(**data)
    print(json.dumps(dict(pairs=pairs, scores=scores, indices=indices)))
