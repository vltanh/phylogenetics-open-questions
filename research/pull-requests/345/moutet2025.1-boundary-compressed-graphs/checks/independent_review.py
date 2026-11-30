#!/usr/bin/env python3
"""Independent exhaustive DPP audit; no compressed solver or gap-rule imports."""
from itertools import product
from functools import lru_cache
import json

TREES = (
    (3, ((3, 0), (3, 1), (4, 3), (4, 2))),
    (4, ((4, 0), (4, 1), (5, 2), (5, 3), (6, 4), (6, 5))),
    (4, ((4, 0), (4, 1), (5, 4), (5, 2), (6, 5), (6, 3))),
)

@lru_cache(None)
def legal_columns(n, edges, leaf_mask):
    result = []
    for internal in range(1 << (n - 1)):
        full = leaf_mask | (internal << n)
        if all(not (full >> c & 1) or (full >> p & 1) for p, c in edges):
            result.append(full)
    return tuple(result)

def score(cols, edges):
    total = 0
    for p, c in edges:
        active = False
        for state in cols:
            if not (state >> p & 1):
                continue  # A parent's absent column does not split a deletion.
            if state >> c & 1:
                active = False
            elif not active:
                active = True
                total += 1
    return total

def optimum(n, edges, leaf_cols):
    best = None
    rows = set()
    candidates = 0
    for cols in product(*(legal_columns(n, edges, x) for x in leaf_cols)):
        candidates += 1
        val = score(cols, edges)
        if best is None or val < best:
            best, rows = val, {cols}
        elif val == best:
            rows.add(cols)
    return best, rows, candidates

def expand(cols, widths):
    return tuple(x for x, width in zip(cols, widths) for _ in range(width))

def main():
    cases = candidates = optimum_count = 0
    for n, edges in TREES:
        for q in (1, 2, 3):
            patterns = (p for p in product(range(1, 1 << n), repeat=q)
                        if all(a != b for a, b in zip(p, p[1:])))
            # Complete for q<=2 and for three-leaf trees; deterministic spread otherwise.
            for ix, cols in enumerate(patterns):
                if n == 4 and q == 3 and ix % 17:
                    continue
                widths = (2, 1, 3)[:q]
                compressed_best, compressed_opt, nc = optimum(n, edges, cols)
                raw_cols = expand(cols, widths)
                raw_best, raw_opt, nr = optimum(n, edges, raw_cols)
                inflated = {expand(p, widths) for p in compressed_opt}
                assert compressed_best == raw_best, (n, edges, cols)
                assert inflated == raw_opt, (n, edges, cols, raw_opt - inflated)
                cases += 1
                candidates += nc + nr
                optimum_count += len(raw_opt)
    print(json.dumps({"independent_full_optimum_set_cases": cases,
                      "literal_feasible_extensions_scored": candidates,
                      "optimal_extensions_compared": optimum_count,
                      "status": "passed"}, indent=2))

if __name__ == "__main__":
    main()
