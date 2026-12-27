#!/usr/bin/env python3
"""Independent finite checks; no third-party packages and no Lean invocation."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path


def comb(labels):
    if len(labels) == 1:
        return labels[0]
    return (labels[0], comb(labels[1:]))


def trees(n):
    c = comb(list(range(n)))
    b = ((n - 4, n - 3), (n - 2, n - 1))
    for i in reversed(range(n - 4)):
        b = (i, b)
    return c, b


def fitch(t, states):
    if isinstance(t, int):
        return {states[t]}, 0
    a, ca = fitch(t[0], states)
    b, cb = fitch(t[1], states)
    common = a & b
    return (common, ca + cb) if common else (a | b, ca + cb + 1)


def rooted_score(t, states):
    root, cost = fitch(t, states)
    return cost + (0 not in root)


def sankoff(t, states, parent):
    if isinstance(t, int):
        return int(states[t] != parent)
    return min(sankoff(t[0], states, root) +
               sankoff(t[1], states, root) + (root != parent)
               for root in (0, 1))


def exhaustive_cost(t, states):
    """Enumerate every internal-state assignment independently of Fitch."""
    nodes = []
    edges = []
    def visit(subtree, parent):
        if isinstance(subtree, int):
            edges.append((parent, ("leaf", subtree)))
            return
        node = ("internal", len(nodes))
        nodes.append(node)
        edges.append((parent, node))
        visit(subtree[0], node)
        visit(subtree[1], node)
    visit(t, ("parent", 0))
    optimum = None
    for bits in product((0, 1), repeat=len(nodes)):
        values = dict(zip(nodes, bits))
        values[("parent", 0)] = 0
        values.update({("leaf", i): value for i, value in enumerate(states)})
        score = sum(values[u] != values[v] for u, v in edges)
        optimum = score if optimum is None else min(optimum, score)
    return optimum


def stats(t, patterns, signed=False):
    out = [0, 0, 0, 0]
    for x in patterns:
        weight = (-1) ** sum(x) if signed else 1
        root, cost = fitch(t, x)
        idx = 0 if root == {0} else 1 if root == {1} else 2
        out[idx] += weight
        out[3] += weight * cost
    return out


def project(patterns, subset):
    return Counter(tuple(x[i] for i in subset) for x in patterns)


def main():
    rows = []
    projection_checks = 0
    tree_score_checks = 0
    internal_assignments_checked = 0
    for n in range(4, 13):
        patterns = list(product((0, 1), repeat=n))
        even = [x for x in patterns if sum(x) % 2 == 0]
        odd = [x for x in patterns if sum(x) % 2 == 1]
        assert len(even) == len(odd) == 2 ** (n - 1)
        if n <= 8:
            subsets = [s for size in range(n)
                       for s in combinations(range(n), size)]
        else:
            # All single-coordinate deletions imply all proper projections.
            subsets = [tuple(j for j in range(n) if j != i) for i in range(n)]
        for subset in subsets:
            assert project(even, subset) == project(odd, subset)
            projection_checks += 1
        c, b = trees(n)
        sc, sb = stats(c, patterns, True), stats(b, patterns, True)
        uc, ub = stats(c, patterns), stats(b, patterns)
        assert sb[:3] == [3 * v for v in sc[:3]]
        if n >= 5:
            assert sb == [3 * v for v in sc]
        else:
            assert sb == [-3, -3, 6, 2]
        assert uc == ub
        assert sc[0] ** 2 == sc[1] ** 2 == 1
        assert sum(sc[:3]) == 0 and sc[3] == sc[2]
        totals = [[sum(rooted_score(t, x) for x in alignment)
                   for alignment in (even, odd)] for t in (c, b)]
        gaps = [totals[1][j] - totals[0][j] for j in (0, 1)]
        assert gaps[0] ** 2 == 1 and gaps[0] == -gaps[1]
        for t in (c, b):
            context = (-1, (-2, (-3, t)))
            for x in patterns:
                full = dict(enumerate(x)) | {-1: 0, -2: 0, -3: 0}
                assert fitch(context, full)[1] == rooted_score(t, x)
                if n <= 7:
                    assert sankoff(t, x, 0) == rooted_score(t, x)
                if n <= 5:
                    assert exhaustive_cost(t, x) == rooted_score(t, x)
                    internal_assignments_checked += 2 ** (n - 1)
                tree_score_checks += 1
        rows.append({"queries": n, "sites_per_alignment": len(even),
                     "comb_scores": totals[0], "balanced_spine_scores": totals[1],
                     "even_gap": gaps[0], "odd_gap": gaps[1]})
    report = {"status": "passed", "families": len(rows),
              "proper_projection_checks": projection_checks,
              "reference_context_scores": tree_score_checks,
              "exhaustive_internal_assignments": internal_assignments_checked,
              "rows": rows, "check_type": "source and finite examples"}
    print(json.dumps(report, indent=2))
    return report


if __name__ == "__main__":
    main()
