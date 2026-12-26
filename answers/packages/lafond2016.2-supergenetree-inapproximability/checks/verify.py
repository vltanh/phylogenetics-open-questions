#!/usr/bin/env python3
"""Independent finite checks of every tree bridge in the gap construction."""
import json
from itertools import combinations, product
from reduction import *


def main():
    counts = {"anchor_splits": 0, "cost_identities": 0, "frontier_colorings": 0,
              "graph_optimum_gaps": 0, "color_witnesses": 0}
    # The two sets of anchor triples force both blocks to be the root children.
    for n in range(3, 7):
        for a_size in range(1, n):
            a, z = frozenset(range(a_size)), frozenset(range(a_size, n))
            qs = separation_triples(a, z)
            for t in binary_trees(tuple(range(n))):
                expected = {labels(t[0]), labels(t[1])} == {a, z}
                assert displays(t, qs) == expected
                counts["anchor_splits"] += 1
    # All old gene trees through six genes: actual LCA arithmetic, with no
    # assumed equality in the cost function used as the reference.
    for m in range(1, 4):
        for k in (1, 2, 4):
            data = instance(m, (), k=k)
            assert cost(data["dummy"], data["species"]) == 2
            for t in binary_trees(tuple(range(2*m))):
                p = sum(map(len, side_frontiers(t)))
                full = node(t, data["dummy"])
                assert cost(full, data["species"]) == 3 + cost(t, data["base"]) + k*p
                assert cost(t, data["base"]) <= data["bound"]
                assert displays(full, data["triples"])
                counts["cost_identities"] += 1
    # Every graph on up to three vertices and every compatible old gene tree.
    for m in range(1, 4):
        pairs = tuple(combinations(range(m), 2))
        base = base_species(m)
        height = max(map(len, paths(base).values()))
        bound = (2*m - 1) * (2*height + 1)
        k = bound + 3
        for mask in range(1 << len(pairs)):
            edges = tuple(e for j, e in enumerate(pairs) if mask >> j & 1)
            chi = chromatic_number(m, edges)
            qs = graph_triples(m, edges)
            optimum = None
            for t in binary_trees(tuple(range(2*m))):
                if not displays(t, qs):
                    continue
                fs = side_frontiers(t)
                for side in (0, 1):
                    colors = frontier_coloring(t, side)
                    assert set(colors) == set(range(m))
                    assert is_coloring(colors, edges)
                    assert chi <= len(fs[side])
                    counts["frontier_colorings"] += 1
                val = 3 + cost(t, base) + k*sum(map(len, fs))
                assert 2*k*min(map(len, fs)) <= val
                optimum = val if optimum is None else min(optimum, val)
            assert 2*k*chi + 3 <= optimum <= 2*k*chi + bound + 3
            counts["graph_optimum_gaps"] += 1
            for colors in product(range(m), repeat=m):
                if not is_coloring(colors, edges):
                    continue
                t = color_witness(m, colors)
                used = len(set(colors))
                assert displays(t, qs)
                assert tuple(map(len, side_frontiers(t))) == (used, used)
                assert cost(t, base) <= bound
                counts["color_witnesses"] += 1
    print(json.dumps(counts, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
