"""Exhaustive checks of weighted cut outputs and Adjusted Rand changes."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import log


def subsets(nodes):
    seq = sorted(nodes)
    return [frozenset(part) for k in range(1, len(seq) + 1)
            for part in combinations(seq, k)]


def verify_graph(nodes, weight, threshold):
    def cuts(group):
        return [(part, sum(weight[u, v] for u in part for v in group - part))
                for part in subsets(group) if part != group]

    @cache
    def outputs(group):
        proposed = cuts(group)
        minimum = min((val for _, val in proposed), default=threshold + 1)
        if minimum > threshold:
            return {frozenset([group])}
        return {left | right for side, cost in proposed if cost <= threshold
                for left in outputs(side) for right in outputs(group - side)}

    accepted = [group for group in subsets(nodes)
                if all(value > threshold for _, value in cuts(group))]
    maximal = frozenset(group for group in accepted
                        if not any(group < other for other in accepted))
    exact = all(len(group) == 1 for group in accepted)
    assert outputs(nodes) == {maximal}
    assert exact == (len(maximal) == len(nodes))


def partitions(n):
    labels = [(0,)]
    for i in range(1, n):
        labels = [old + (x,) for old in labels for x in range(max(old) + 2)]
    return labels


def adjusted_rand(N, T, P, X):
    chance = Q(T * P, N)
    denom = Q(T + P, 2) - chance
    return (X - chance) / denom if denom > 0 else None


def verify_ari(n):
    pairs = list(combinations(range(n), 2))
    same = [{(i, j) for i, j in pairs if label[i] == label[j]}
            for label in partitions(n)]
    count = 0
    for predicted in same:
        for refined in same:
            if not refined < predicted:
                continue
            removed = predicted - refined
            for truth in same:
                base = adjusted_rand(len(pairs), len(truth),
                                     len(predicted), len(predicted & truth))
                new = adjusted_rand(len(pairs), len(truth),
                                    len(refined), len(refined & truth))
                if base is None or new is None:
                    continue
                t = Q(len(truth), len(pairs))
                precision = Q(len(truth & removed), len(removed))
                sign = t + base * (Q(1, 2) - t) - precision
                change = new - base
                assert (change > 0) == (sign > 0)
                assert (change < 0) == (sign < 0)
                count += 1
    return count


def check_cut_boundaries():
    # Ordering the magnitudes fixes the sign of each pair sum from its larger term.
    samples = list(product((-1, 1), repeat=3))
    failures = sum(all(s[i] * 2**i + s[j] * 2**j > 0
                       for i, j in combinations(range(3), 2)) for s in samples)
    assert Q(failures, len(samples)) == Q(1, 4)

    # Check the rounded tail constant using a binomial recurrence in log space.
    from math import exp, floor, lgamma, log1p, pi, sqrt
    c = 1.0
    lo, hi = 1.0, 5.0
    for _ in range(65):
        a = (lo + hi) / 2
        if a - c + c * log(c / a) > 1:
            hi = a
        else:
            lo = a
    for shift in (-1, 0, 1):
        L = 600
        inv = exp(-L)
        t = c * L + log(L) / (2 * log(a / c))
        k = floor(t) + shift
        p = a * L * inv
        scaled = exp(L + k * log(a * L) - lgamma(k + 1)
                     + sum(log1p(-j * inv) for j in range(1, k + 1))
                     + (1 / inv - 1 - k) * log1p(-p))
        total = scaled
        for j in range(k, 0, -1):
            scaled *= j * (1 - p) / ((1 - j * inv) * a * L)
            total += scaled
        predicted = a / (a - c) * (a / c) ** (k - t) / sqrt(2 * pi * c)
        assert abs(total / predicted - 1) < 0.02


def main():
    check_cut_boundaries()
    graphs = 0
    for n in range(2, 5):
        nodes = frozenset(range(n))
        edges = list(combinations(range(n), 2))
        for weights in product(range(3), repeat=len(edges)):
            weight = dict(zip(edges, weights))
            weight.update({(v, u): val for (u, v), val in list(weight.items())})
            for threshold in range(4):
                verify_graph(nodes, weight, threshold)
                graphs += 1
    vertices = frozenset(range(3))
    arcs = [(u, v) for u in vertices for v in vertices if u != v]
    for values in product(range(3), repeat=len(arcs)):
        for threshold in range(4):
            verify_graph(vertices, dict(zip(arcs, values)), threshold)
    checks = sum(verify_ari(n) for n in range(3, 6))
    c = 1 / log(10)
    rate = lambda a: a - c + c * log(c / a)
    assert rate(2.12357) < 1 < rate(2.12359)
    print(f'Checked {graphs} weighted cut profiles and {checks} ARI refinements.')


if __name__ == '__main__':
    main()
