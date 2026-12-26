"""Check singleton interpolation against a direct state-recursion model."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log, prod


def caterpillar(n):
    if n == 2:
        return [(0, 1)]
    if n == 3:
        return [(n, j) for j in range(3)]
    return [
        (n, 0), (n, 1),
        *((n + j, n + j + 1) for j in range(n - 3)),
        *((n + j - 1, j) for j in range(2, n - 2)),
        (2 * n - 3, n - 2), (2 * n - 3, n - 1),
    ]


def adjacency(edges, value=None):
    graph = {}
    costs = list(range(len(edges))) if value is None else value
    for (u, v), cost in zip(edges, costs):
        graph.setdefault(u, []).append((v, cost))
        graph.setdefault(v, []).append((u, cost))
    return graph


def direct_moment(edges, retention, pi, marked, nucleotide):
    graph = adjacency(edges, retention)

    def conditional(u, parent):
        values = [(-1 if u in marked and x == nucleotide else 1) for x in range(4)]
        for v, q in graph[u]:
            if v == parent:
                continue
            child = conditional(v, u)
            redraw = (1 - q) * sum(p * a for p, a in zip(pi, child))
            values = [a * (q * c + redraw) for a, c in zip(values, child)]
        return values

    return sum(p * a for p, a in zip(pi, conditional(0, None)))


def reachable(graph, start, allowed):
    seen = {start}
    todo = [start]
    while todo:
        u = todo.pop()
        for v, edge in graph[u]:
            if edge in allowed and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def cut_constant(edges, retention, marked):
    graph = adjacency(edges)
    universe = set(range(len(edges)))
    odds = [
        q for i, ((u, _), q) in enumerate(zip(edges, retention))
        if len(marked & reachable(graph, u, universe - {i})) % 2
    ]
    return prod(odds, start=Q(1))


def coefficient_counts(edges, retention, marked):
    graph = adjacency(edges)
    coeffs = [Q(0)] * (len(marked) // 2 + 1)
    forests = 0
    for keep in product((False, True), repeat=len(edges)):
        allowed = {i for i, flag in enumerate(keep) if flag}
        left = set(graph)
        odd = 0
        while left:
            comp = reachable(graph, min(left), allowed)
            odd += len(marked & comp) % 2
            left -= comp
        assert odd % 2 == 0
        probability = prod((q if flag else 1 - q for q, flag in zip(retention, keep)), start=Q(1))
        coeffs[odd // 2] += probability
        forests += 1
    assert sum(coeffs) == 1
    return coeffs, forests


def interpolate_zero(xs, ys):
    return sum(
        observed * prod((-other / (node - other) for other in xs if other != node), start=Q(1))
        for node, observed in zip(xs, ys)
    )


def all_even(n):
    for mask in range(1 << (n - 1)):
        marked = {i for i in range(n - 1) if (mask >> i) & 1}
        if len(marked) % 2:
            marked.add(n - 1)
        yield marked


def check():
    pi = [Q(1, 10), Q(2, 10), Q(3, 10), Q(4, 10)]
    nodes = [(1 - 2 * p) ** 2 for p in pi] + [Q(1)]
    assert len(set(nodes)) == 5
    subset_checks = forest_checks = pair_checks = 0

    for n in range(2, 10):
        edges = caterpillar(n)
        assert len(edges) == 2 * n - 3
        retention = [Q(2 + (i + n) % 6, 8) for i in range(len(edges))]
        constants = []
        for marked in all_even(n):
            samples = [direct_moment(edges, retention, pi, marked, x) for x in range(4)]
            from_interpolation = interpolate_zero(nodes, samples + [Q(1)])
            exact = cut_constant(edges, retention, marked)
            assert from_interpolation == exact
            if n <= 5:
                coeffs, forests = coefficient_counts(edges, retention, marked)
                forest_checks += forests
                assert coeffs[0] == exact
                for node, sample in zip(nodes, samples + [Q(1)]):
                    assert sum(c * node**k for k, c in enumerate(coeffs)) == sample
            if len(marked) == 2:
                disagreement = sum(1 - p for p in samples) / 4
                assert 1 - disagreement / (1 - sum(p**2 for p in pi)) == exact
                pair_checks += 1
            constants.append(exact)
            subset_checks += 1

        all_edges = set(range(len(edges)))
        graph = adjacency(edges)
        expectation = {}
        for i, ((u, _), q) in enumerate(zip(edges, retention)):
            side = reachable(graph, u, all_edges - {i}) & set(range(n))
            if n - 1 in side:
                side = set(range(n)) - side
            code = sum(1 << leaf for leaf in side)
            expectation[code] = expectation.get(code, 0) - log(float(q)) / 2
        expectation[0] = -sum(expectation.values())
        for index in range(len(constants)):
            inverse = sum((-1) ** ((index & m).bit_count()) * log(float(c)) for m, c in enumerate(constants)) / len(constants)
            assert abs(inverse - expectation.get(index, 0)) < 1e-12

    edges = caterpillar(4)
    pi = [Q(1, 4)] * 4
    for x in range(4):
        moment = direct_moment(edges, [Q(1, 2)] * 5, pi, set(range(4)), x)
        assert moment == Q(55, 256)
        assert 1 + (moment - 1) / Q(3, 4) == Q(-3, 64)
    return {
        "even_subsets_with_exact_interpolation": subset_checks,
        "enumerated_forest_checks": forest_checks,
        "pooled_pair_checks": pair_checks,
        "uniform_quartet_modified_log_argument": "-3/64"
    }


if __name__ == "__main__":
    import json

    print(json.dumps(check(), indent=2))
