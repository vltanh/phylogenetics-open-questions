"""Solve synthetic LPs and verify their primal and dual certificates over rationals."""

from fractions import Fraction
from itertools import pairwise, product
from random import Random

from scipy.optimize import linprog

from rounding import cover_round, threshold_round


def hull_vertices(edges, present):
    if not present:
        return set()
    tree = {present[0]: None}
    queue = [present[0]]
    for vertex in queue:
        for a, b in edges:
            for first, second in ((a, b), (b, a)):
                if first == vertex and second not in tree:
                    tree[second] = vertex
                    queue.append(second)
    hull = {present[0]}
    for vertex in present[1:]:
        while vertex not in hull:
            hull.add(vertex)
            vertex = tree[vertex]
    return hull


def exact_score(edges, columns, costs):
    total = 0
    for (parent, child), weights in zip(edges, costs):
        pairs = [(1, 1)] + [(row[parent], row[child]) for row in columns] + [(1, 1)]
        anchors = [i for i, value in enumerate(pairs) if value == (1, 1)]
        for left, right in pairwise(anchors):
            for d, status in enumerate(((0, 1), (1, 0))):
                count = pairs[left + 1:right].count(status)
                if count:
                    total += weights[2 * d] * count + weights[2 * d + 1]
    return total


def solve_lp(order, edges, observations, leaves, weights):
    width = len(observations)
    variables = [("x", v, i) for v in range(order) for i in range(width)]
    variables += [(name, e, i) for e in range(len(edges)) for i in range(width)
                  for name in ("anchor", "u0", "u1", "v0", "v1", "w0", "w1")]
    positions = {key: j for j, key in enumerate(variables)}
    primal_cost = [0] * len(variables)
    bounds = [(0, 1)] * len(variables)
    matrix, rhs = [], []

    def row(items, bound):
        coefficients = [0] * len(variables)
        for key, coeff in items:
            coefficients[positions[key]] += coeff
        matrix.append(coefficients)
        rhs.append(bound)

    for i, observed in enumerate(observations):
        present = [v for v, state in zip(leaves, observed) if state]
        for vertex in hull_vertices(edges, present):
            bounds[positions["x", vertex, i]] = (1, 1)
        for vertex, state in zip(leaves, observed):
            bounds[positions["x", vertex, i]] = (state, state)

    for e, (parent, child) in enumerate(edges):
        for i in range(width):
            x, y = ("x", parent, i), ("x", child, i)
            anchor = ("anchor", e, i)
            row([(anchor, 1), (x, -1)], 0)
            row([(anchor, 1), (y, -1)], 0)
            row([(anchor, -1), (x, 1), (y, 1)], 1)
            for d, (source, target) in enumerate(((parent, child), (child, parent))):
                gap, presence = ("x", source, i), ("x", target, i)
                u, v, w = ((f"{name}{d}", e, i) for name in ("u", "v", "w"))
                previous = [((f"v{d}", e, i - 1), 1)] if i else []
                row([(u, 1), (gap, 1)], 1)
                row([(u, 1), (presence, -1)], 0)
                row([(u, -1), (presence, 1), (gap, -1)], 0)
                row([(u, 1), (v, -1)], 0)
                row([(v, -1), (anchor, -1)] + previous, 0)
                negative_previous = [(key, -coeff) for key, coeff in previous]
                row([(v, 1), (u, -1)] + negative_previous, 0)
                row([(v, 1), (u, -1), (anchor, 1)], 1)
                row([(w, 1), (v, -1)], 0)
                row([(w, 1)] + previous, 1)
                row([(v, 1), (w, -1)] + negative_previous, 0)
                primal_cost[positions[u]], primal_cost[positions[w]] = weights[e][2 * d:2 * d + 2]

    result = linprog(primal_cost, A_ub=matrix or None, b_ub=rhs or None, bounds=bounds, method="highs")
    assert result.success, result

    def rationalize(values):
        return [Fraction(float(v)).limit_denominator(10_000) for v in values]

    primal = rationalize(result.x)
    dual = rationalize(result.ineqlin.marginals)
    lower, upper = rationalize(result.lower.marginals), rationalize(result.upper.marginals)

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True))

    assert all(lo <= v <= hi for v, (lo, hi) in zip(primal, bounds, strict=True))
    assert all(dot(l, primal) <= r for l, r in zip(matrix, rhs, strict=True))
    assert all(y <= 0 for y in dual)
    assert all(v >= 0 for v in lower) and all(v <= 0 for v in upper)
    for j, c in enumerate(primal_cost):
        assert dot(dual, [r[j] for r in matrix]) + lower[j] + upper[j] == c
    value = dot(primal_cost, primal)
    lo, hi = zip(*bounds)
    assert value == dot(dual, rhs) + dot(lower, lo) + dot(upper, hi)
    cells = [tuple(primal[positions["x", v, i]] for v in range(order)) for i in range(width)]
    return value, cells


def integer_optimum(order, edges, observations, leaves, weights):
    choices = []
    for observed in observations:
        fixed = dict(zip(leaves, observed))
        fixed.update((v, 1) for v in hull_vertices(edges, [v for v in leaves if fixed[v]]))
        choices.append(product(*((fixed[v],) if v in fixed else (0, 1) for v in range(order))))
    return min(exact_score(edges, candidate, weights) for candidate in product(*choices))


def check_outputs(edges, leaves, observations, output):
    for observed, recovered in zip(observations, output, strict=True):
        assert tuple(recovered[v] for v in leaves) == observed
        present = [v for v, bit in enumerate(recovered) if bit]
        assert hull_vertices(edges, present) == set(present)


def check_rounding(order, edges, observations, leaves, weights):
    value, cells = solve_lp(order, edges, observations, leaves, weights)
    integer = integer_optimum(order, edges, observations, leaves, weights)
    assert value <= integer
    rounded, output = threshold_round(edges, leaves, observations, weights, cells)
    check_outputs(edges, leaves, observations, output)
    assert rounded == exact_score(edges, output, weights) <= len(observations) * value
    assert integer <= rounded
    if all(a == c and b == d for a, b, c, d in weights):
        rounded, paid, output = cover_round(edges, leaves, observations, weights)
        check_outputs(edges, leaves, observations, output)
        assert integer <= rounded == exact_score(edges, output, weights) <= paid
        count = sum(row.count(0) for row in observations if any(row))
        base = sum(Fraction(1, i) for i in range(1, count + 1)) * value
        if all(a == c == 0 for a, _, c, _ in weights):
            assert paid <= 2 * base
        else:
            assert paid <= 2 * base or (paid - 2 * base) ** 2 <= len(observations) * base ** 2
    return value, integer


def main():
    edges = [(0, 1), (0, 2), (0, 3)]
    cols = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 1)]
    assert check_rounding(4, edges, cols, [1, 2, 3], [(0, 1, 0, 1)] * 3) == (Fraction(7, 2), 4)
    assert check_rounding(1, [], [(1,), (0,)], [0], []) == (0, 0)
    rng = Random(1296)
    for trial in range(30):
        leaves = [2, 3, 4]
        edges = [(0, 1), (0, 2), (1, 3), (1, 4)]
        observations = [tuple(rng.randrange(2) for _ in leaves) for _ in range(1 + trial % 4)]
        weights = [(rng.randrange(4), rng.randrange(4), rng.randrange(4), rng.randrange(4))
                   for _ in edges]
        if trial % 3 == 0:
            weights = [(0, b, 0, b) for _, b, _, _ in weights]
        elif trial % 3 == 1:
            weights = [(a, b, a, b) for a, b, _, _ in weights]
        check_rounding(5, edges, observations, leaves, weights)
    print("Exact primal and dual certificates, independent rescoring, and rounded bounds agree.")


if __name__ == "__main__":
    main()
