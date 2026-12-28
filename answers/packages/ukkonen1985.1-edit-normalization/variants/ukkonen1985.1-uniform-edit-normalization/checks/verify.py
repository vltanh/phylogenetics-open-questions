#!/usr/bin/env python3
"""Independent finite illustrations of the symbolic separating-pair formula.

The all-length theorem is proved by Lean; these checks are not that proof.
"""
from fractions import Fraction as F
from classify_costs import classify


def restricted_distance(x, y, I, D, S, T):
    dp = [[F(0)] * (len(y) + 1) for _ in range(len(x) + 1)]
    for i in range(len(x) + 1):
        dp[i][0] = i * D
    for j in range(len(y) + 1):
        dp[0][j] = j * I
    for i in range(1, len(x) + 1):
        for j in range(1, len(y) + 1):
            dp[i][j] = min(dp[i-1][j] + D, dp[i][j-1] + I,
                           dp[i-1][j-1] + (x[i-1] != y[j-1]) * S)
            if i > 1 and j > 1 and x[i-1] == y[j-2] and x[i-2] == y[j-1]:
                dp[i][j] = min(dp[i][j], dp[i-2][j-2] + T)
    return dp[-1][-1]


if __name__ == "__main__":
    cases = [(1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 1, 3),
             (0, 0, 7, 0), (0, 3, 2, 2), (3, 0, 2, 2),
             (2, 3, 0, 0), (F(1, 3), F(7, 4), F(2, 5), F(1, 2))]
    for costs in cases:
        I, D, S, T = map(F, costs)
        threshold = min(2*S, I+D)
        assert restricted_distance("AB", "BCA", I, D, S, T) == I + threshold
        report = classify(I, D, S, T)
        assert report["restricted_equals_unrestricted_for_all_strings"] == (T >= threshold)
        if T < threshold:
            via = restricted_distance("AB", "BA", I,D,S,T) + restricted_distance("BA", "BCA", I,D,S,T)
            assert via < restricted_distance("AB", "BCA", I,D,S,T)
    assert classify(1, 1, 1, 1, alphabet_size=2)["restricted_equals_unrestricted_for_all_strings"] is None
    print(f"Passed {len(cases)} rational boundary/zero-cost illustrations; binary scope guard passed.")
