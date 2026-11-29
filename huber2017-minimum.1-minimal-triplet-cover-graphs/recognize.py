"""Count the unrooted binary labelled trees on which a graph is a minimal cover."""

import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations


def count_realizations(taxa, edges):
    if len(taxa) < 3 or not all(isinstance(x, str) for x in taxa):
        raise ValueError("expected at least three string taxon labels")
    index = {label: i for i, label in enumerate(taxa)}
    if len(index) != len(taxa):
        raise ValueError("taxon labels must be distinct")
    pairs = {}
    for edge in edges:
        if len(edge) != 2 or edge[0] not in index or edge[1] not in index:
            raise ValueError("each edge must name two taxa")
        a, b = sorted(index[x] for x in edge)
        if a == b or (a, b) in pairs:
            raise ValueError("expected a simple graph with distinct edges")
        pairs[a, b] = 1 << len(pairs)
    n, m = len(taxa), len(pairs)
    if m > 3*(n - 2) or m < 2*n - 3:
        return 0
    triangles = []
    used_edges = 0
    for a, b, c in combinations(range(n), 3):
        if (a, b) in pairs and (a, c) in pairs and (b, c) in pairs:
            triangle = pairs[a, b] | pairs[a, c] | pairs[b, c]
            triangles.append(((1 << a) | (1 << b) | (1 << c), triangle))
            used_edges |= triangle
    full = (1 << n) - 1
    all_edges = (1 << m) - 1
    if used_edges != all_edges or len(triangles) < n - 2:
        return 0

    @cache
    def table(subset):
        if subset.bit_count() == 1:
            return {0: 1}
        result = Counter()
        first = subset & -subset
        outside = full ^ subset
        left = (subset - 1) & subset
        while left:
            if left & first:  # one orientation of each unordered split
                right = subset ^ left
                common = all_edges
                found = False
                for triple, mask in triangles:
                    if triple & left and triple & right and triple & outside:
                        common &= mask
                        found = True
                if found:
                    for lmask, lcount in table(left).items():
                        for rmask, rcount in table(right).items():
                            result[lmask | rmask | common] += lcount * rcount
            left = (left - 1) & subset
        return result

    answer = table(full ^ 1).get(all_edges, 0)
    table.cache_clear()
    return answer


if __name__ == "__main__":
    try:
        graph = json.load(sys.stdin)
        print(count_realizations(graph["taxa"], graph["edges"]))
    except (KeyError, ValueError, TypeError) as error:
        sys.exit(str(error))
