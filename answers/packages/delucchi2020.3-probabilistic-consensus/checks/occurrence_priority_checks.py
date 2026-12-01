#!/usr/bin/env python3
"""Exact exhaustive checks: priorities over input occurrence identifiers."""
from itertools import permutations, combinations
from collections import Counter
import json
counts = {"groupings": 0, "map_naturality": 0, "uniform_marginals": 0}
for n in range(1, 6):
    ids = tuple(range(n))
    orders = list(permutations(ids))
    subsets = [frozenset(a) for k in range(1, n+1)
               for a in combinations(ids, k)]
    for order in orders:
        ranks = {i: order.index(i) for i in ids}
        pick = lambda a: min(a, key=ranks.__getitem__)
        for a in subsets:
            for b in subsets:
                assert pick(a | b) == pick({pick(a), pick(b)})
                counts["groupings"] += 1
            for mask in range(1 << n):
                p = tuple((mask >> i) & 1 for i in ids)
                r = lambda value: 1-value
                assert r(p[pick(a)]) == tuple(map(r, p))[pick(a)]
                counts["map_naturality"] += 1
    for a in subsets:
        how_many = Counter(min(a, key=lambda i: o.index(i)) for o in orders)
        for i in a:
            assert how_many[i] * len(a) == len(orders)
            counts["uniform_marginals"] += 1
print(json.dumps(counts, sort_keys=True))
