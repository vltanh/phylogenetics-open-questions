"""Exact rational certificates for the native balanced minimum evolution SDP."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json


def dyadic(k):
    return Q(1, 2 ** k)


def depth_law(n, K):
    """Prescribe a common relaxed depth law with mean dyadic weight 1/n."""
    if n < 6 or K < 2 or (Q(4, 3) ** K < 4 * n):
        raise ValueError("Require n >= 6 and (4/3)^K >= 4n")
    raw = [Q(4, 3) ** d for d in range(2, K + 1)]
    normalized = [weight / sum(raw) for weight in raw]
    tail_mean = sum(p * dyadic(d) for d, p in enumerate(normalized, 2))
    p = (Q(1, n) - tail_mean) / (Q(1, 2) - tail_mean)
    return [Q(0), p, *((1 - p) * v for v in normalized)]


def moments(probability):
    K = len(probability) - 1
    z, s, q = [[Q(0)] * (K + 2) for _ in range(3)]
    for k in reversed(range(K+1)):
        z[k] = z[k + 1] + dyadic(k) * probability[k]
        s[k] = s[k + 1] + dyadic(2 * k) * probability[k]
        q[k] = q[k + 1] + probability[k]
    return z[:-1], s[:-1], q[:-1]


def block_matrices(n, K):
    """Produce Z=Y^0 and the K later PSD matrices from compact records."""
    probability = depth_law(n, K)
    z, s, q = moments(probability)
    L = dyadic(K)
    cross = L * (2 * z[0] - L)
    size = (3, n - 3)
    first = [(z[0] - s[0] - (n - b) * cross) / (b - 1) for b in size]
    levels = [(s[0], *first, cross)]
    for k in range(1, K + 1):
        row = dyadic(k) * z[k]
        levels.append((s[k], *((row - s[k]) / (b - 1) for b in size), Q(0)))
    return probability, (z, s, q), levels


def expanded_matrix(n, levels):
    diag, first, second, cross = levels
    return [[diag if i == j else first if i < 3 and j < 3 else
             second if i >= 3 and j >= 3 else cross for j in range(n)] for i in range(n)]


def aggregate(levels, rooted):
    result = [Q(0)] * 4
    for k, rows in enumerate(levels):
        if k < 2:
            beta = (1 + 2 * k) if rooted else 2
        else:
            beta = 3 * 4 ** (k - 1)
        for i, value in enumerate(rows):
            result[i] += beta * value
    return result


def additive_metric(n, K):
    """Make a strictly positive binary tree metric with one heavy 3|n-3 edge."""
    eps = dyadic(K) / (2 * n * n)
    graph = {i: [] for i in range(n)}

    def link(a, b, length):
        graph[a].append((b, length))
        graph[b].append((a, length))

    def subtree(lo, hi):
        if hi == lo + 1:
            return lo
        v = len(graph)
        graph[v] = []
        cut = (lo + hi) // 2
        left = subtree(lo, cut)
        right = subtree(cut, hi)
        link(v, left, eps)
        link(v, right, eps)
        return v

    a, b = subtree(0, 3), subtree(3, n)
    link(a, b, 1 + eps)
    by_leaf = []
    for root in range(n):
        distance = {root: Q(0)}
        stack = [root]
        for v in stack:
            for w, length in graph[v]:
                if w not in distance:
                    distance[w] = distance[v] + length
                    stack.append(w)
        by_leaf.append([distance[v] for v in range(n)])
    return by_leaf, 1 + (2 * n - 3) * eps


def primal_values(n, K):
    _, _, levels = block_matrices(n, K)
    D, unrooted_optimum = additive_metric(n, K)
    values = []
    for rooted in (False, True):
        matrix = expanded_matrix(n, aggregate(levels, rooted))
        value = sum(D[i][j] * matrix[i][j] for i in range(n) for j in range(n))
        lower = Q(1, 2) if rooted else unrooted_optimum
        values.append((value, lower))
    return values


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("taxa", type=int)
    parser.add_argument("--height", type=int)
    args = parser.parse_args()
    K = args.taxa - 1 if args.height is None else args.height
    try:
        values = primal_values(args.taxa, K)
    except ValueError as error:
        parser.error(str(error))
    report = {}
    for model, (value, opt) in zip(("unrooted", "rooted"), values, strict=True):
        report[model] = {"sdp_primal_upper_bound": str(value),
                         "tree_optimum_lower_bound": str(opt),
                         "certified_gap_lower_bound": str(opt / value)}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
