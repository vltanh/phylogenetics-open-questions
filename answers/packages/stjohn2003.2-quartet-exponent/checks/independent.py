"""Check the bounded-edge witness through an exact reset-forest construction."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import exp

from verify import caterpillar, distances, local_laws


def forest_law(graph, focal, signal):
    """Enumerate retained-edge components before assigning uniform abstract states."""
    edges = [(i, j) for i in graph for j in graph[i] if i < j]
    partition_law = Counter()
    for mask in range(1 << len(edges)):
        parent = {tip: tip for tip in graph}

        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for i, (a, b) in enumerate(edges):
            if mask & (1 << i):
                parent[root(a)] = root(b)
        component = {}
        partition = tuple(component.setdefault(root(v), len(component)) for v in focal)
        retained = mask.bit_count()
        partition_law[partition] += signal ** retained * (1 - signal) ** (len(edges) - retained)

    site_law = Counter()
    for partition, mass in partition_law.items():
        size = max(partition) + 1
        for colors in product(range(4), repeat=size):
            site_law[tuple(colors[i] for i in partition)] += mass / 4 ** size
    assert sum(site_law.values()) == 1
    return site_law


def short_marginal(law):
    result = Counter()
    for pattern, mass in law.items():
        result[pattern[1:]] += mass
    return result


def check_hard_witness():
    checked = 0
    for n, signal in product((5, 6, 7), (Fraction(1, 3), Fraction(4, 5), Fraction(9, 10))):
        graph = caterpillar(n)
        p = forest_law(graph, ("a", "b", "c", "d"), signal)
        q = forest_law(graph, ("a", "b", "d", "c"), signal)
        reference_p, reference_q = local_laws(signal, n)
        assert p == reference_p and q == reference_q
        assert short_marginal(p) == short_marginal(q)
        if n >= 6:
            mismatch = []
            for target in ("c", "d"):
                nearby = forest_law(graph, ("z0", target), signal)
                mismatch.append(sum(mass for (i, j), mass in nearby.items() if i != j))
            assert mismatch == [Fraction(3, 4) * (1 - signal ** k) for k in (3, 5)]
        checked += 1
    return checked


def check_pair_tail():
    graph = caterpillar(40)
    tips = sorted(v for v in graph if len(graph[v]) == 1)
    matrix = {v: distances(graph, v) for v in tips}
    histogram = Counter(len(tips) - 1 - matrix[i][j] for i, j in combinations(tips, 2))
    for g, u in product((0.1, 0.3, 1.0), (1.0, 2.0, 5.0)):
        beta = exp(8 * g / 3) - 1
        s = exp(-beta)
        bound = 18 * exp(-u) * (1 + s) / (1 - s) ** 3
        actual = 2 * sum(m * exp(-u * exp(8 * g * deficit / 3)) for deficit, m in histogram.items())
        assert actual <= bound


if __name__ == "__main__":
    check_pair_tail()
    print(json.dumps({
        "reset_forest_laws_cross_checked": check_hard_witness(),
        "exact_nearby_mismatch_gap": True,
        "deficit_grouped_tail_bound": True,
    }, indent=2))
