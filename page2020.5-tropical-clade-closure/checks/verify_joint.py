#!/usr/bin/env python3
"""Independent finite exact checks of joint feasibility, margins and the reduction."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import random

from joint import (encode_matrices, query_matrices, rational, row_values, solve,
                   sparse_padding, tropical, validate_trees, verify_certificate)

ROOT = Path(__file__).resolve().parent
RNG = random.Random(20261201)


def is_clade(tree, C):
    C = frozenset(C)
    n = len(tree)
    if len(C) < 2 or len(C) == n:
        return True
    return max(tree[a][b] for a, b in combinations(C, 2)) < min(
        tree[a][b] for a in C for b in range(n) if b not in C)


def gap(tree, C):
    C = frozenset(C)
    return min(tree[a][b] for a in C for b in range(len(tree)) if b not in C) - max(
        tree[a][b] for a, b in combinations(C, 2))


def clades(tree):
    taxa = range(len(tree))
    return frozenset(frozenset(C) for size in range(2, len(tree))
                     for C in combinations(taxa, size) if is_clade(tree, C))


def binary(tree):
    return all(len({tree[a][b], tree[a][c], tree[b][c]}) == 2
               for a, b, c in combinations(range(len(tree)), 3))


def sparse_feasible(A, B):
    """Independent sparse row policies and Floyd--Warshall cycle test."""
    m = len(A[0])
    retained = [(a, b) for a, b in zip(A, B) if any(x is not None for x in a)]
    if any(not any(x is not None for x in b) for _, b in retained):
        return False
    if not retained:
        return True
    choices = [[j for j, value in enumerate(b) if value is not None] for _, b in retained]
    for policy in product(*choices):
        d = [[F(0) if a == b else None for b in range(m)] for a in range(m)]
        for (a, b), target in zip(retained, policy):
            for source, value in enumerate(a):
                if value is not None:
                    weight = F(value) - F(b[target])
                    if d[source][target] is None or weight > d[source][target]:
                        d[source][target] = weight
        for k in range(m):
            for i in range(m):
                for j in range(m):
                    if d[i][k] is not None and d[k][j] is not None:
                        candidate = d[i][k] + d[k][j]
                        if d[i][j] is None or candidate > d[i][j]:
                            d[i][j] = candidate
        if all(d[i][i] <= 0 for i in range(m)):
            return True
    return False


def segment_events(u, v):
    pairs = list(combinations(range(len(u)), 2))
    events = sorted({u[a][b] - v[c][d] for a, b in pairs for c, d in pairs})
    events = [events[0] - 2] + events + [events[-1] + 2]
    samples = set(events)
    for a, b in zip(events, events[1:]):
        samples.add((a + b) / 2)
    return events, samples


def segment_best(u, v, family):
    events, samples = segment_events(u, v)
    for lo, hi in zip(events, events[1:]):
        x, y = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        tx, ty = tropical([u, v], [F(0), x]), tropical([u, v], [F(0), y])
        lines = []
        for C in family:
            gx, gy = gap(tx, C), gap(ty, C)
            slope = (gy - gx) / (y - x)
            lines.append((slope, gx - slope * x))
        for (a, b), (c, d) in combinations(lines, 2):
            if a != c:
                point = (d - b) / (a - c)
                if lo <= point <= hi:
                    samples.add(point)
    return max(min(gap(tropical([u, v], [F(0), s]), C) for C in family) for s in samples)


def four_taxon_trees():
    n = 4
    family = set()
    for a, b in combinations(range(n), 2):
        remaining = [x for x in range(n) if x not in {a, b}]
        for third in remaining:
            C, D = frozenset({a, b}), frozenset({a, b, third})
            family.add(frozenset({C, D}))
        family.add(frozenset({frozenset({a, b}), frozenset(remaining)}))
    trees = []
    for hierarchy in sorted(family, key=lambda h: str(sorted(map(sorted, h)))):
        tree = [[F(0)] * n for _ in range(n)]
        for a, b in combinations(range(n), 2):
            containers = [C for C in hierarchy if {a, b} <= C]
            tree[a][b] = tree[b][a] = F(min(map(len, containers)) - 1 if containers else 3)
        trees.append(tree)
    star = [[F(0) if a == b else F(3) for b in range(n)] for a in range(n)]
    return trees + [star], list(family) + [frozenset()]


def main():
    counts = {'exact_reverse_margin_identities': 0,
              'positive_binary_encoding_checks': 0,
              'integer_strictness_equivalences': 0,
              'sparse_finiteization_equivalences': 0,
              'joint_margin_vs_complete_segment_search': 0,
              'full_binary_and_unresolved_topology_queries': 0,
              'verified_policy_cycle_certificates': 0,
              'rejected_forged_unbounded_certificate': 0}
    forged = solve([[0]], [[1]], [True])
    forged['optimal_margin'] = 'unbounded'
    try:
        verify_certificate([[0]], [[1]], [True], forged)
    except AssertionError:
        counts['rejected_forged_unbounded_certificate'] += 1
    else:
        raise AssertionError('Accepted a forged unbounded certificate with a strict row')
    for trial in range(90):
        q, m = 1 + trial % 3, 1 + (trial // 3) % 3
        A = [[F(RNG.randint(-3, 3)) for _ in range(m)] for _ in range(q)]
        B = [[F(RNG.randint(-3, 3)) for _ in range(m)] for _ in range(q)]
        trees, cherries, _ = encode_matrices(A, B)
        validate_trees(trees)
        for _ in range(4):
            x = [F(RNG.randint(-5, 5), RNG.randint(1, 3)) for _ in range(m)]
            tree = tropical(trees, x)
            assert [gap(tree, C) for C in cherries] == row_values(A, B, x)
            counts['exact_reverse_margin_identities'] += q
        result = solve(A, B)
        assert verify_certificate(A, B, [True] * q, result)
        counts['verified_policy_cycle_certificates'] += 1
        weak = sparse_feasible(A, B)
        perturbed_trees, cherries, epsilon = encode_matrices(A, B, True)
        validate_trees(perturbed_trees)
        assert all(binary(tree) and min(tree[a][b] for a, b in combinations(range(3 * q), 2)) > 0
                   for tree in perturbed_trees)
        counts['positive_binary_encoding_checks'] += m
        perturbed_A = [[a - epsilon for a in row] for row in A]
        strict_result = solve(perturbed_A, B)
        assert strict_result['feasible'] == weak
        assert verify_certificate(perturbed_A, B, [True] * q, strict_result)
        counts['integer_strictness_equivalences'] += 1
        counts['verified_policy_cycle_certificates'] += 1
    for trial in range(72):
        m, q = 1 + trial % 2, 1 + (trial // 2) % 3
        A = [[None if RNG.randrange(3) == 0 else RNG.randint(-2, 2) for _ in range(m)] for _ in range(q)]
        B = [[None if RNG.randrange(3) == 0 else RNG.randint(-2, 2) for _ in range(m)] for _ in range(q)]
        left, right, _ = sparse_padding(A, B)
        result = solve(left, right, [False] * len(left))
        assert result['feasible'] == sparse_feasible(A, B)
        assert verify_certificate(left, right, [False] * len(left), result)
        counts['sparse_finiteization_equivalences'] += 1
        counts['verified_policy_cycle_certificates'] += 1
    trees, targets = four_taxon_trees()
    targets += [frozenset({frozenset({0, 1})}), frozenset({frozenset({0, 1, 2})})]
    for i, j in [(0, 1), (0, 7), (2, 10), (4, 15), (5, 11), (9, 13), (12, 14), (15, 15)]:
        u, v = trees[i], trees[j]
        _, samples = segment_events(u, v)
        possible_topologies = {clades(tropical([u, v], [F(0), s])) for s in samples}
        for target in targets:
            _, A, B, flags, _ = query_matrices([u, v], target, exact_topology=True)
            result = solve(A, B, flags)
            assert result['feasible'] == (target in possible_topologies)
            assert verify_certificate(A, B, flags, result)
            counts['full_binary_and_unresolved_topology_queries'] += 1
            counts['verified_policy_cycle_certificates'] += 1
            if target:
                _, A, B, flags, _ = query_matrices([u, v], target)
                result = solve(A, B, flags)
                assert rational(result['optimal_margin']) == segment_best(u, v, target)
                assert verify_certificate(A, B, flags, result)
                counts['joint_margin_vs_complete_segment_search'] += 1
                counts['verified_policy_cycle_certificates'] += 1
    report = {'status': 'PASS', 'arithmetic': 'exact Fraction', 'seed': 20261201,
              'lean_compiled': False, 'checks': counts}
    (ROOT / 'joint-results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
