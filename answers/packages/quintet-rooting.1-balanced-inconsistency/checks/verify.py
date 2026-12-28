#!/usr/bin/env python3
"""Exact independent checks. Uses only Python's standard library.

The MSC implementation enumerates labeled Kingman merger histories and suppresses
the resulting root. It does not use the ADR polynomial formulas to generate laws.
No stochastic simulation or numerical optimization is used for verification.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import atan, comb, pi, sqrt

CLASSES = {
    "c": [[0], [1], [2], [3, 12], [4, 11], [5, 8], [6, 7, 9, 10, 13, 14]],
    "b": [[0], [1, 2], [3, 12], [4, 5, 8, 11], [6, 7, 9, 10, 13, 14]],
    "p": [[0], [1, 2], [3, 12], [7, 10], [4, 5, 6, 8, 9, 11, 13, 14]],
}
EDGES = {
    "c": [(0, 1), (0, 3), (1, 4), (3, 4), (4, 6), (2, 1), (2, 5), (5, 4)],
    "b": [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)],
    "p": [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)],
}
MAPS = {
    1: list(range(15)),
    2: [0, 2, 1, 3, 5, 4, 9, 10, 11, 6, 7, 8, 12, 14, 13],
    59: [0, 12, 3, 2, 14, 9, 8, 7, 6, 5, 10, 13, 1, 11, 4],
    60: [0, 3, 12, 2, 9, 14, 5, 10, 13, 8, 7, 6, 1, 4, 11],
    67: list(range(15)),
    76: list(range(15)),
    105: [0, 12, 3, 2, 14, 9, 8, 7, 6, 5, 10, 13, 1, 11, 4],
}
SHAPES = {1: "c", 2: "c", 59: "c", 60: "c", 67: "p", 76: "b", 105: "b"}
TOPOLOGY_CHERRIES = [
    ((1, 2), (4, 5)), ((1, 2), (3, 5)), ((1, 2), (3, 4)),
    ((1, 3), (4, 5)), ((1, 3), (2, 5)), ((1, 3), (2, 4)),
    ((1, 4), (3, 5)), ((1, 4), (2, 5)), ((1, 4), (2, 3)),
    ((1, 5), (3, 4)), ((1, 5), (2, 4)), ((1, 5), (2, 3)),
    ((2, 3), (4, 5)), ((2, 4), (3, 5)), ((2, 5), (3, 4)),
]
TOPOLOGY_INDEX = {frozenset(map(frozenset, pair)): i for i, pair in enumerate(TOPOLOGY_CHERRIES)}


def published_law(x, y, z):
    r = x * y ** 3 * z / 15
    q = x * y * z * (5 - 3 * y ** 2) / 30
    p = q + y * z * (1 - x) / 3
    c = x / 3 - x * y * z / 3 + r
    a = 1 - 2 * x / 3 - 2 * y * z / 3 + x * y * z / 3 + r
    return [a, p, p, c, q, q, r, r, q, r, r, q, c, r, r]


def merge_forest(forest, i, j):
    a, b = forest[i], forest[j]
    merged = tuple(sorted((a, b), key=repr))
    return tuple(sorted([v for k, v in enumerate(forest) if k not in (i, j)] + [merged], key=repr))


def history_weight(n, j, e):
    """Time integral for ONE specified merger sequence ending with j lineages.

    The k-lineage total departure rate is C(k,2), and each specified pair
    merges at rate one. Partial fractions give the distinct-rate formula.
    """
    out = F(0)
    for h in range(j, n + 1):
        denominator = 1
        for k in range(j, n + 1):
            if k != h:
                denominator *= comb(k, 2) - comb(h, 2)
        out += e ** comb(h, 2) / denominator
    return out


def finite_population(forest, e):
    n = len(forest)
    by_count = {forest: F(1)}
    answer = defaultdict(F)
    for j in range(n, 0, -1):
        w = history_weight(n, j, e)
        for state, multiplicity in by_count.items():
            answer[state] += multiplicity * w
        nxt = defaultdict(F)
        for state, multiplicity in by_count.items():
            for i, k in combinations(range(j), 2):
                nxt[merge_forest(state, i, k)] += multiplicity
        by_count = nxt
    assert sum(answer.values()) == 1
    assert all(p >= 0 for p in answer.values())
    return answer


def infinite_population(forest):
    states = {forest: F(1)}
    for j in range(len(forest), 1, -1):
        nxt = defaultdict(F)
        for state, p in states.items():
            for i, k in combinations(range(j), 2):
                nxt[merge_forest(state, i, k)] += p / comb(j, 2)
        states = nxt
    return {state[0]: p for state, p in states.items()}


def cherries(tree):
    all_taxa = frozenset(range(1, 6))
    splits = set()

    def visit(t):
        if isinstance(t, int):
            return frozenset((t,))
        s = visit(t[0]) | visit(t[1])
        if len(s) == 2:
            splits.add(s)
        if len(s) == 3:
            splits.add(all_taxa - s)
        return s

    visit(tree)
    assert len(splits) == 2
    return frozenset(splits)


def kingman_law(x, y, z):
    left = defaultdict(F)
    for ab, pab in finite_population((1, 2), x).items():
        for abc, pabc in finite_population(tuple(sorted(ab + (3,), key=repr)), y).items():
            left[abc] += pab * pabc
    right = finite_population((4, 5), z)
    answer = [F(0) for _ in range(15)]
    rooted = set()
    for abc, pabc in left.items():
        for de, pde in right.items():
            for tree, p in infinite_population(tuple(sorted(abc + de, key=repr))).items():
                rooted.add(tree)
                answer[TOPOLOGY_INDEX[cherries(tree)]] += pabc * pde * p
    assert len(rooted) == 105
    assert sum(answer) == 1
    return answer


def cost(f, root, weight=F(1), denominator="lower"):
    shape = SHAPES[root]
    mapping = MAPS[root]
    groups = [[mapping[i] for i in c] for c in CLASSES[shape]]
    invariants = sum((sum((abs(f[i] - f[j]) for i, j in combinations(c, 2)), F(0)) / len(c)
                      for c in groups), F(0))
    inequalities = F(0)
    for u, v in EDGES[shape]:
        inequalities += sum((max(F(0), f[j] - f[i]) for i in groups[u] for j in groups[v]), F(0)) / len(groups[v if denominator == "lower" else u])
    return weight * invariants + inequalities


def local_terms(f):
    u, v, a, b, c, d = [f[i] for i in [1, 2, 4, 11, 5, 8]]
    w = abs(a - b) + abs(c - d)
    cross = abs(a - c) + abs(a - d) + abs(b - c) + abs(b - d)
    h = u - v + a + b - c - d
    return w, cross, h, abs(u - v)


def verify():
    laws = cells = 0
    for x, y, z in product([F(1, 4), F(1, 2), F(3, 4)], repeat=3):
        f = published_law(x, y, z)
        assert f == kingman_law(x, y, z)
        assert all(p > 0 for p in f)
        assert {root for root in MAPS if cost(f, root) == 0} == {1, 2, 76}
        p, q, r = f[1], f[4], f[6]
        assert p > q > r > 0
        assert f[0] > max(p, f[3]) and f[3] > q
        assert q < F(1, 3)
        ratio = (2 * p + 4 * q) / q
        assert ratio > 6
        # Exact multinomial covariance of the three asymptotic contrasts.
        vectors = []
        for items in [{1: 1, 2: -1, 4: 1, 11: 1, 5: -1, 8: -1},
                      {4: 1, 11: -1}, {5: 1, 8: -1}]:
            vectors.append([items.get(i, 0) for i in range(15)])
        cov = [[sum(f[i] * v[i] * w[i] for i in range(15)) -
                sum(f[i] * v[i] for i in range(15)) * sum(f[i] * w[i] for i in range(15))
                for w in vectors] for v in vectors]
        assert cov == [[2 * p + 4 * q, 0, 0], [0, 2 * q, 0], [0, 0, 2 * q]]
        gap = min(f[0] - p, f[0] - f[3], p - q, f[3] - q, q - r)
        eps = min(gap, r) / 100
        for ordering in permutations([-3, -1, 1, 3]):
            for sign in [-1, 1]:
                g = f.copy()
                g[1] += sign * eps
                g[2] -= sign * eps
                for i, delta in zip([4, 11, 5, 8], ordering):
                    g[i] += delta * eps
                assert sum(g) == 1 and min(g) > 0
                w, cr, h, xx = local_terms(g)
                assert cr >= w
                for weight in [F(1), F(2), F(5, 2)]:
                    offset = weight * w / 4 + (1 - weight) * (xx / 2 + cr / 4)
                    for denom in ["lower", "upper"]:
                        delta_plus = cost(g, 1, weight, denom) - cost(g, 76, weight, denom)
                        delta_minus = cost(g, 2, weight, denom) - cost(g, 76, weight, denom)
                        assert delta_plus == offset + h / 2
                        assert delta_minus == offset - h / 2
                        assert min(delta_plus, delta_minus) == offset - abs(h) / 2
                        if weight == 1:
                            assert (min(delta_plus, delta_minus) < 0) == (2 * abs(h) > w)
                        if 2 * abs(h) > w:
                            assert min(delta_plus, delta_minus) < 0
                cells += 1
        laws += 1
    for t in [F(1, 10), F(1), F(2), F(17), F(1000)]:
        x = 1 / (t + 1)
        f = published_law(x, F(1, 2), F(1, 2))
        assert (2 * f[1] + 4 * f[4]) / f[4] == 6 + 80 * t / 17
    # Explicit rational empirical vector, not a zero-limit tie.
    f = published_law(F(1, 2), F(1, 2), F(1, 2))
    eps = F(1, 100000)
    for i in [4, 11]:
        f[i] -= eps
    for i in [5, 8]:
        f[i] += eps
    assert cost(f, 1) < cost(f, 76)
    print(f"PASS: {laws} exact MSC laws, each enumerating all 105 rooted histories/topologies.")
    print(f"PASS: {cells} strict local order cells, three invariant weights, both normalization conventions.")
    print("PASS: all seven roots, multinomial covariance, unbounded-risk family, strict rational witness.")
    print("Analytic constant (display only):", 2 / pi * atan(6 / sqrt(13)))


if __name__ == "__main__":
    verify()
