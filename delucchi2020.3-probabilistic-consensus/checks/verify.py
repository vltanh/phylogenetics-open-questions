#!/usr/bin/env python3
"""Exact sanity checks; they do not substitute for the unrestricted proof."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for tail in compositions(total - i, parts - 1):
            yield (i,) + tail


def associative(k, n):
    for x, y, z, w in product(range(n), repeat=4):
        lhs = sum(k[x][y][u] * k[u][z][w] for u in range(n))
        rhs = sum(k[y][z][u] * k[x][u][w] for u in range(n))
        if lhs != rhs:
            return False
    return True


def grid_check(n, denominator):
    rows = list(compositions(denominator, n))
    pairs = list(combinations(range(n), 2))
    seen = accepted = 0
    for choice in product(rows, repeat=len(pairs)):
        k = [[None for _ in range(n)] for _ in range(n)]
        for x in range(n):
            k[x][x] = tuple(denominator if z == x else 0 for z in range(n))
        for (x, y), row in zip(pairs, choice):
            k[x][y] = k[y][x] = row
        seen += 1
        if not associative(k, n):
            continue
        accepted += 1
        assert all(sum(v > 0 for v in row) == 1 for plane in k for row in plane)
        op = [[row.index(denominator) for row in plane] for plane in k]
        assert all(op[op[x][y]][z] == op[x][op[y][z]]
                   for x, y, z in product(range(n), repeat=3))
        # Independent direct representation check: left columns are table rows.
        left = [[[k[x][j][i] for j in range(n)] for i in range(n)] for x in range(n)]
        assert len({tuple(map(tuple, a)) for a in left}) == n
        for x, y, i, j in product(range(n), repeat=4):
            lhs = sum(left[x][i][u] * left[y][u][j] for u in range(n))
            rhs = sum(k[x][y][z] * left[z][i][j] for z in range(n))
            assert lhs == rhs
    return {"states": n, "denominator": denominator, "tables": seen,
            "associative": accepted, "nondeterministic_associative": 0}


def empirical(profile, weights, n):
    return tuple(sum((w for t, w in zip(profile, weights) if t == s), Q(0))
                 for s in range(n))


def push(p, mapping, n):
    return tuple(sum((p[s] for s in range(len(p)) if mapping[s] == t), Q(0))
                 for t in range(n))


def empirical_check():
    comparisons = 0
    feature_checks = 0
    for size in range(1, 5):
        for profile in product(range(3), repeat=size):
            weight_families = [tuple(Q(1, size) for _ in range(size)),
                               tuple(Q(i + 1, size * (size + 1) // 2)
                                     for i in range(size))]
            for weights in weight_families:
                law = empirical(profile, weights, 3)
                assert sum(law) == 1 and all(v >= 0 for v in law)
                for mapping in product(range(2), repeat=3):
                    lhs = push(law, mapping, 2)
                    rhs = empirical(tuple(mapping[t] for t in profile), weights, 2)
                    assert lhs == rhs
                    comparisons += 1
                for feature_mask in range(8):
                    if all(feature_mask & (1 << t) for t in profile):
                        assert all(not mass or feature_mask & (1 << t)
                                   for t, mass in enumerate(law))
                        feature_checks += 1
    return {"pushforward_comparisons": comparisons,
            "unanimous_feature_checks": feature_checks}


def mix(a, p, b, q):
    return tuple((a * pi + b * qi) / (a + b) for pi, qi in zip(p, q))


def pooling_check():
    laws = [(Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)),
            (Q(0), Q(0), Q(1)), (Q(1, 2), Q(1, 2), Q(0)),
            (Q(1, 3), Q(1, 3), Q(1, 3))]
    comparisons = 0
    for a, b, c in product(range(1, 4), repeat=3):
        for p, q, r in product(laws, repeat=3):
            lhs = mix(a + b, mix(a, p, b, q), c, r)
            rhs = mix(a, p, b + c, mix(b, q, c, r))
            assert lhs == rhs
            comparisons += 1
    p, q = laws[0], laws[1]
    lhs = mix(1, mix(1, p, 1, p), 1, q)
    rhs = mix(1, p, 1, mix(1, p, 1, q))
    assert lhs == (Q(1, 2), Q(1, 2), Q(0))
    assert rhs == (Q(3, 4), Q(1, 4), Q(0))
    return {"positive_mass_associativity_comparisons": comparisons,
            "equal_weight_nonassociativity_total_variation": "1/4"}


def main():
    grids = [grid_check(2, d) for d in (1, 2, 3, 4)]
    grids += [grid_check(3, d) for d in (1, 2, 3, 4)]
    grids += [grid_check(4, 1)]
    assert all(r["associative"] == {2: 2, 3: 9, 4: 76}[r["states"]] for r in grids)
    report = {"arithmetic": "exact integers and fractions", "kernel_grids": grids,
              "empirical": empirical_check(), "pooling": pooling_check(),
              "lean_compiled": False,
              "scope": "finite checks support, but do not prove, the unrestricted theorem"}
    out = Path(__file__).with_name("verification.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
