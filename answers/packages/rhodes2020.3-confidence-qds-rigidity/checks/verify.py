#!/usr/bin/env python3
"""Independent exact-arithmetic checks; standard library only.

Quartets are extracted from graph distances, independently of the rank-order
predicate used in Lean.  Nothing here certifies Lean elaboration or a kernel run.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random
import json


def caterpillar(order):
    n = len(order)
    assert n >= 4 and len(set(order)) == n
    internal = list(range(n, 2 * n - 2))
    edges = [(internal[i], internal[i + 1]) for i in range(n - 3)]
    edges += [(order[0], internal[0]), (order[1], internal[0])]
    edges += [(order[-2], internal[-1]), (order[-1], internal[-1])]
    edges += [(order[i], internal[i - 1]) for i in range(2, n - 2)]
    return edges


def binary_trees(n):
    if n == 3:
        yield [(0, 3), (1, 3), (2, 3)]
        return
    for old in binary_trees(n - 1):
        edges = [(u + (u >= n - 1), v + (v >= n - 1)) for u, v in old]
        new = max(max(e) for e in edges) + 1
        for i, (u, v) in enumerate(edges):
            yield edges[:i] + edges[i + 1:] + [(u, new), (v, new), (n - 1, new)]


def displayed_quartets(n, edges):
    adjacency = {v: [] for e in edges for v in e}
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    assert all(len(adjacency[x]) == 1 for x in range(n))
    assert all(len(adjacency[x]) == 3 for x in adjacency if x >= n)
    assert len(edges) == 2 * n - 3
    distances = {}
    for x in range(n):
        queue = [(x, None, 0)]
        while queue:
            y, parent, length = queue.pop()
            distances[x, y] = length
            queue.extend((z, y, length + 1) for z in adjacency[y] if z != parent)
    answer = {}
    for q in combinations(range(n), 4):
        a, b, c, d = q
        splits = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
        sums = [sum(distances[x, y] for x, y in split) for split in splits]
        assert sums.count(min(sums)) == 1
        answer[q] = splits[sums.index(min(sums))]
    return answer


def separation(q, split, x, y):
    return x in q and y in q and frozenset((x, y)) not in map(frozenset, split)


def qds(n, quartets, weight):
    return {
        (x, y): 2 * sum(weight[q] for q, split in quartets.items()
                        if separation(q, split, x, y)) + 2 * n - 4
        for x, y in combinations(range(n), 2)
    }


def lookup(distance, x, y):
    return 0 if x == y else distance[tuple(sorted((x, y)))]


def defect(distance, a, b, r, s):
    return lookup(distance, a, r) + lookup(distance, b, s) - \
        lookup(distance, a, s) - lookup(distance, b, r)


def nj(n, distance):
    rows = {x: sum(lookup(distance, x, z) for z in range(n)) for x in range(n)}
    return {pair: (n - 2) * value - rows[pair[0]] - rows[pair[1]]
            for pair, value in distance.items()}


def coefficient_row(n, quartets, a, b, r, s):
    out = []
    for q in combinations(range(n), 4):
        split = quartets[q]
        out.append(2 * (int(separation(q, split, a, r)) +
                        int(separation(q, split, b, s)) -
                        int(separation(q, split, a, s)) -
                        int(separation(q, split, b, r))))
    return out


def rational_rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for pivot in sorted(basis):
            if v[pivot]:
                c = v[pivot]
                v = [x - c * y for x, y in zip(v, basis[pivot])]
        if any(v):
            pivot = next(i for i, x in enumerate(v) if x)
            c = v[pivot]
            basis[pivot] = [x / c for x in v]
    return len(basis)


def main():
    counts = {"uniform_tree_checks": 0, "local_switch_checks": 0}
    for n in range(4, 7):
        for edges in binary_trees(n):
            quartets = displayed_quartets(n, edges)
            distance = qds(n, quartets, {q: F(1) for q in quartets})
            for (a, b), (c, d) in quartets.values():
                assert lookup(distance, a, c) + lookup(distance, b, d) == \
                    lookup(distance, a, d) + lookup(distance, b, c)
                assert lookup(distance, a, b) + lookup(distance, c, d) < \
                    lookup(distance, a, c) + lookup(distance, b, d)
            counts["uniform_tree_checks"] += 1
    rng = Random(20261129)
    for n in range(5, 13):
        for _ in range(20):
            a, b, r, s, t = rng.sample(range(n), 5)
            middle = [x for x in range(n) if x not in (a, b, r, s, t)]
            one = [a, b] + middle + [t, r, s]
            two = [a, b] + middle + [s, r, t]
            q1 = displayed_quartets(n, caterpillar(one))
            q2 = displayed_quartets(n, caterpillar(two))
            weight = {q: F(rng.randrange(-9, 10), rng.randrange(1, 8)) for q in q1}
            d1, d2 = qds(n, q1, weight), qds(n, q2, weight)
            wa, wb = weight[tuple(sorted((a, r, s, t)))], weight[tuple(sorted((b, r, s, t)))]
            assert defect(d2, a, b, r, s) - defect(d1, a, b, r, s) == 2 * (wa - wb)
            counts["local_switch_checks"] += 1
    ranks = {}
    for n in (5, 6):
        rows = []
        for a, b, r, s, t in permutations(range(n), 5):
            middle = [x for x in range(n) if x not in (a, b, r, s, t)]
            q1 = displayed_quartets(n, caterpillar([a, b] + middle + [t, r, s]))
            q2 = displayed_quartets(n, caterpillar([a, b] + middle + [s, r, t]))
            u = coefficient_row(n, q1, a, b, r, s)
            v = coefficient_row(n, q2, a, b, r, s)
            rows.append([y - x for x, y in zip(u, v)])
        ranks[str(n)] = rational_rank(rows)
        assert ranks[str(n)] == len(list(combinations(range(n), 4))) - 1
    q = displayed_quartets(6, caterpillar(list(range(6))))
    pairs = list(combinations(range(6), 2))
    expected_slope = [-4, -4, -4, 0, -4, -8, 0, -4, 0, 0, -4, 0, -4, -8, -4]
    expected_intercept = [-124, -100, -84, -80, -76, -96, -88, -76, -80, -96,
                          -84, -88, -100, -96, -124]
    symbolic = []
    # The input is affine in t, and QDS/NJ are linear in the input weights.
    # Its coefficients are therefore exactly the values at 0 and their difference at 1.
    tables = []
    for t in (F(0), F(1)):
        tables.append(nj(6, qds(6, q, {Q: t if Q == (1, 2, 3, 5) else F(1) for Q in q})))
    for i, pair in enumerate(pairs):
        slope, intercept = tables[1][pair] - tables[0][pair], tables[0][pair]
        assert (slope, intercept) == (expected_slope[i], expected_intercept[i])
        symbolic.append({"pair": pair, "slope": int(slope), "intercept": int(intercept)})
    for t in (F(1, 2), F(1), F(6), F(7), F(15, 2), F(8), F(100)):
        weights = {Q: t if Q == (1, 2, 3, 5) else F(1) for Q in q}
        scores = nj(6, qds(6, q, weights))
        minimizers = {p for p, v in scores.items() if v == min(scores.values())}
        correct, wrong = {(0, 1), (4, 5)}, {(1, 2), (3, 5)}
        assert minimizers == (correct if t < 7 else wrong if t > 7 else correct | wrong)
        normalized = nj(6, qds(6, q, {Q: w / t for Q, w in weights.items()}))
        assert all(normalized[p] == (scores[p] + 48) / t - 48 for p in pairs)
        if t > 7:
            assert all(0 < w / t <= 1 for w in weights.values())
    counts.update({"switch_matrix_ranks": ranks, "six_taxon_symbolic_NJ_table": symbolic,
                   "Lean_status": "not compiled; independent computation only"})
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
