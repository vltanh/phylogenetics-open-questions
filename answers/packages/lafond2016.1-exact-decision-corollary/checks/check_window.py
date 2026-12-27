#!/usr/bin/env python3
"""Finite integer diagnostics for the exact corollaries; not a proof."""
from itertools import product
count = 0
for K in range(1, 31):
    for B in range(2*K):
        for k, j in product(range(12), repeat=2):
            lo = 2*K*j+3
            budget = 2*K*k+B+3
            if lo <= budget:
                assert j <= k
            count += 1
        for chi in range(1, 12):
            lo = 2*K*chi+3
            for cost in range(lo, lo+B+1):
                assert (cost-3)//(2*K) == chi
                assert cost < 2*K*(chi+1)+3
print(f"{count} threshold checks and all tested optimal windows passed")
