#!/usr/bin/env python3
"""Exact finite support checks for the oracle-to-estimated quartet gap transfer.
No probability model for support estimation is assumed.
"""
from fractions import Fraction as F
from itertools import product

# 0,1,2 are resolved; 3 is unresolved. Check deterministic kernels;
# stochastic kernels are convex combinations of these.
N = 4
cases = 0
for counts in product(range(5), repeat=N):
    if sum(counts) != 4:
        continue
    p = [F(x, 4) for x in counts]
    for mapping in product(range(N), repeat=N):
        q = [F(0)] * N
        mismatch = F(0)
        for i, j in enumerate(mapping):
            q[j] += p[i]
            if i != j:
                mismatch += p[i]
        for rival in range(1, 3):
            oracle_gap = p[0] - p[rival]
            observed_gap = q[0] - q[rival]
            assert observed_gap >= oracle_gap - 2 * mismatch
        cases += 1

# The coefficient 2 is best possible for every indicated epsilon.
for eps in [F(0), F(1, 100), F(1, 4), F(1, 2), F(1)]:
    p = [F(1), F(0), F(0), F(0)]
    q = [1-eps, eps, F(0), F(0)]
    assert q[0] - q[1] == p[0] - p[1] - 2 * eps

print(f"PASS: {cases} deterministic kernels; sharp transfer coefficient 2")
