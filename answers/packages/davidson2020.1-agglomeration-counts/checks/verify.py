#!/usr/bin/env python3
"""Independent exact checks: hook/reroot counts versus subset DP and permutations."""
import itertools
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path
from agglomeration import count, root_counts


def canonical(adj):
    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(w, v) for w in adj[v] if w != parent)) + ")"
    return min(rooted(v, -1) for v in range(len(adj)))


def next_unlabelled(trees):
    """Every tree is obtained by adjoining a leaf to a smaller tree."""
    unique = {}
    for adj in trees:
        n = len(adj)
        for v in range(n):
            extended = [list(row) for row in adj] + [[v]]
            extended[v].append(n)
            unique.setdefault(canonical(extended), extended)
    return list(unique.values())


def subset_count(adj):
    n = len(adj)
    masks = [sum(1 << v for v in row) for row in adj]
    @lru_cache(None)
    def dp(s):
        if not s:
            return 1
        return sum(dp(s ^ (1 << v)) for v in range(n)
                   if s >> v & 1 and (masks[v] & s).bit_count() <= 1)
    return dp((1 << n) - 1)


def permutation_counts(adj):
    n = len(adj)
    result = [0] * n
    for order in itertools.permutations(range(n)):
        rank = [0] * n
        for i, v in enumerate(order):
            rank[v] = i
        if all(sum(rank[w] > rank[v] for w in adj[v]) <= 1 for v in range(n)):
            result[order[-1]] += 1
    return result


def main():
    cases = permutations = 0
    spectra = {}
    trees = [[[]]]
    for m in range(1, 13):
        if m > 1:
            trees = next_unlabelled(trees)
        tree_list = trees
        spectrum = Counter()
        for tree in tree_list:
            adj = tree
            got = count(adj)
            assert got == subset_count(adj), (m, adj, got)
            assert got >= 2 ** (m - 1)
            assert (got == 2 ** (m - 1)) == (max(map(len, adj)) <= 2)
            if m >= 2:
                leaves = sum(len(row) == 1 for row in adj)
                assert got >= leaves * 2 ** (m - 2)
                assert got % 2 == 0
            if m <= 7:
                assert root_counts(adj) == permutation_counts(adj), adj
                permutations += 1
            if max(map(len, adj)) <= 3:
                spectrum[got] += 1
            cases += 1
        spectra[str(m + 2)] = {str(k): v for k, v in sorted(spectrum.items())}
    report = {"all_unlabelled_tree_checks": cases,
              "independent_permutation_checks": permutations,
              "maximum_internal_vertices": 12,
              "subcubic_count_spectrum_by_taxa": spectra,
              "lean_compilation": "not invoked by this Python checker"}
    Path(__file__).with_name("results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
