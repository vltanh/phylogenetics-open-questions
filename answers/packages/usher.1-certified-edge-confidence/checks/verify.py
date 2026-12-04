"""Exact checks for conditional JC likelihood bounds and placement confidence sets."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random
import json


QUARTER = F(1, 4)


def transition(decay, source, destination):
    return QUARTER * (1 + (3 if source == destination else -1) * decay)


def mean(values):
    return sum(values, F(0)) / 4


def propagate(decay, values):
    center = mean(values)
    return tuple(center + decay * (value - center) for value in values)


def edge_coefficients(graph, pattern):
    @cache
    def side(node, blocked):
        incoming = [
            propagate(decay, side(neighbor, node))
            for neighbor, decay in graph[node].items()
            if neighbor != blocked
        ]
        observation = pattern.get(node)
        return tuple(
            prod(row[state] for row in incoming) * (observation in (None, state))
            for state in range(4)
        )

    coefficients = {}
    for u, neighbors in graph.items():
        for v, decay in neighbors.items():
            if u >= v:
                continue
            left, right = side(u, v), side(v, u)
            lmean, rmean = mean(left), mean(right)
            lc = tuple(value - lmean for value in left)
            rc = tuple(value - rmean for value in right)
            normalizer = 4 * lmean * rmean + decay * sum(x * y for x, y in zip(lc, rc))
            rows = tuple(
                ((lmean * rmean + decay * x * y) / normalizer - QUARTER,
                 x * rmean / normalizer, decay * lmean * y / normalizer)
                for x, y in zip(lc, rc)
            )
            coefficients[u, v] = decay, rows
    return coefficients


def site_g(coefficients, split):
    constant, left, right = coefficients
    return constant + left * split + right / split


def site_derivative(coefficients, split):
    _, left, right = coefficients
    return left - right / split ** 2


def site_probability(coefficients, split, pendant):
    return QUARTER + pendant * site_g(coefficients, split)


def interval_upper(coefficients, lo, hi, rounds=12):
    if (coefficients[2] >= 0
            or site_derivative(coefficients, lo) <= 0
            or site_derivative(coefficients, hi) >= 0):
        return max(site_g(coefficients, lo), site_g(coefficients, hi))
    for _ in range(rounds):
        mid = (lo + hi) / 2
        if site_derivative(coefficients, mid) >= 0:
            lo = mid
        else:
            hi = mid
    return min(F(3, 4), site_g(coefficients, lo) + site_derivative(coefficients, lo) * (hi - lo))


def likelihood(values, pendant):
    return prod((QUARTER + pendant * direction) ** count for direction, count in values.items())


def derivative_sign(values, pendant):
    if any(QUARTER + pendant * direction == 0 for direction in values):
        return -1
    return sum(count * direction / (QUARTER + pendant * direction)
               for direction, count in values.items())


def pendant_bracket(values, rounds=10):
    lo, hi = F(0), F(1)
    if derivative_sign(values, lo) <= 0:
        return lo, lo
    if derivative_sign(values, hi) >= 0:
        return hi, hi
    for _ in range(rounds):
        mid = (lo + hi) / 2
        if derivative_sign(values, mid) >= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def envelope_upper(values):
    lo, hi = pendant_bracket(values)
    return prod((QUARTER + direction * (hi if direction >= 0 else lo)) ** count
                for direction, count in values.items())


def merged_values(terms, evaluate):
    values = Counter()
    for coefficients, count in terms.items():
        values[evaluate(coefficients)] += count
    return values


def profile_edge(terms, decay, threshold, max_depth):
    """Return reject, include (witness), or unresolved, plus the visited box count."""
    pending = [(decay, F(1), 0)]
    unresolved, boxes = False, 0
    while pending:
        lo, hi, depth = pending.pop()
        boxes += 1
        upper = merged_values(terms, lambda row: interval_upper(row, lo, hi))
        if envelope_upper(upper) < threshold:
            continue
        mid = (lo + hi) / 2
        exact = merged_values(terms, lambda row: site_g(row, mid))
        rlo, rhi = pendant_bracket(exact)
        if max(likelihood(exact, rlo), likelihood(exact, rhi)) >= threshold:
            return "include", boxes
        if depth == max_depth or lo == hi:
            unresolved = True
        else:
            pending.extend(((lo, mid, depth + 1), (mid, hi, depth + 1)))
    return ("unresolved" if unresolved else "reject"), boxes


def two_tip_graph():
    return {0: {1: F(1, 3), 2: F(2, 5)}, 1: {0: F(1, 3)}, 2: {0: F(2, 5)}}


def quartet_graph():
    return {
        0: {1: F(4, 5), 2: F(3, 5), 5: F(2, 5)},
        1: {0: F(4, 5)},
        2: {0: F(3, 5)},
        3: {5: F(7, 10)},
        4: {5: F(3, 4)},
        5: {0: F(2, 5), 3: F(7, 10), 4: F(3, 4)},
    }


def direct_probability(graph, pattern, edge, split, pendant, query):
    links = [(u, v, decay) for u, adj in graph.items() for v, decay in adj.items() if u < v]
    u, v = edge
    decay = graph[u][v]
    links.remove((u, v, decay))
    extra = max(graph) + 1
    links.extend(((u, extra, split), (v, extra, decay / split)))
    free = tuple(node for node in (*graph, extra) if node not in pattern)
    query_likelihood, reference_likelihood = F(0), F(0)
    for assignment in product(range(4), repeat=len(free)):
        states = pattern | dict(zip(free, assignment))
        weight = QUARTER * prod(transition(rate, states[a], states[b]) for a, b, rate in links)
        reference_likelihood += weight
        query_likelihood += weight * transition(pendant, states[extra], query)
    return query_likelihood / reference_likelihood


def selected_terms(matrices, observed, edge):
    return Counter(matrix[edge][1][state] for matrix, state in zip(matrices, observed))


def model_likelihood(matrices, observed, placement):
    edge, split, pendant = placement
    return prod(site_probability(matrix[edge][1][state], split, pendant)
                for matrix, state in zip(matrices, observed))


def mixture(matrices, observed, placements):
    return sum(model_likelihood(matrices, observed, placement) for placement in placements) / len(placements)


def simulate_site(graph, edge, split, pendant, rng):
    u, v = edge
    graft = max(graph) + 1
    query = graft + 1
    augmented = {a: dict(neighbors) for a, neighbors in graph.items()}
    decay = augmented[u].pop(v)
    augmented[v].pop(u)
    augmented[u][graft] = split
    augmented[v][graft] = decay / split
    augmented[graft] = {u: split, v: decay / split, query: pendant}
    augmented[query] = {graft: pendant}
    states = {graft: rng.randrange(4)}
    stack = [(graft, None)]
    while stack:
        node, parent = stack.pop()
        for child, rate in augmented[node].items():
            if child == parent:
                continue
            state = states[node]
            if rng.random() > float(rate):
                state = rng.randrange(4)
            states[child] = state
            stack.append((child, node))
    leaves = {node: states[node] for node, neighbors in graph.items() if len(neighbors) == 1}
    return leaves, states[query]


def balanced_graph(size):
    graph = {node: {} for node in range(2 * size - 1)}
    for node in range(1, 2 * size - 1):
        parent = (node - 1) // 2
        graph[parent][node] = graph[node][parent] = F(7 + node % 2, 10)
    return graph


def main():
    graph = quartet_graph()
    messages, checks, profiled_outcomes = 0, 0, 0
    maximal_error = F(0)
    patterns = [{1: 0, 2: 1, 3: 0, 4: 3},
                {1: 2, 2: 2, 3: 1, 4: 1},
                {1: 2, 3: 1}]
    for pattern in patterns:
        for edge, (decay, rows) in edge_coefficients(graph, pattern).items():
            points = (decay, (decay + 1) / 2, F(1))
            for point, pendant in product(points, (F(0), F(2, 3), F(1))):
                probabilities = [site_probability(row, point, pendant) for row in rows]
                assert sum(probabilities) == 1 and min(probabilities) >= 0
                for query, value in enumerate(probabilities):
                    assert value == direct_probability(graph, pattern, edge, point, pendant, query)
                    messages += 1
            for start, end in zip(points, points[1:]):
                for row in rows:
                    bound = interval_upper(row, start, end)
                    for i in range(33):
                        point = start + (end - start) * F(i, 32)
                        assert site_g(row, point) <= bound
                        checks += 1

    graph = two_tip_graph()
    profiles = (
        ({1: 0, 2: 1}, {1: 2, 2: 1}, {1: 3, 2: 0}, {1: 0, 2: 1}, {1: 0, 2: 1}),
        ({1: 0, 2: 1},) * 5,
    )
    for patterns in profiles:
        matrices = tuple(edge_coefficients(graph, pattern) for pattern in patterns)
        options = tuple((edge, decay, F(1)) for edge, (decay, _) in matrices[0].items())
        for edge, (decay, _) in matrices[0].items():
            attachment = (decay + 1) / 2
            placements = tuple((edge, attachment, pendant) for pendant in (F(2, 3), F(9, 10), F(1)))
            excluded = [F(0) for _ in placements]
            for observed in product(range(4), repeat=len(patterns)):
                threshold = F(1, 10) * mixture(matrices, observed, options)
                decision = profile_edge(selected_terms(matrices, observed, edge), decay, threshold, 2)[0]
                for i, placement in enumerate(placements):
                    truth = model_likelihood(matrices, observed, placement)
                    if decision == "reject":
                        assert truth < threshold
                        excluded[i] += truth
                    profiled_outcomes += 1
            assert max(excluded) <= F(1, 10)
            maximal_error = max(maximal_error, *excluded)

    benchmark = []
    rng = Random(1012)
    for leaves in (16, 48):
        graph = balanced_graph(leaves)
        edge = (1, 3)
        decay = graph[1][3]
        attach = (decay + 1) / 2
        for length in (24, 96):
            data = [simulate_site(graph, edge, attach, F(9, 10), rng) for _ in range(length)]
            matrices = tuple(edge_coefficients(graph, pattern) for pattern, _ in data)
            observed = tuple(state for _, state in data)
            menu = tuple((branch, (rate + 1) / 2, F(9, 10))
                         for branch, (rate, _) in matrices[0].items())
            threshold = F(1, 20) * mixture(matrices, observed, menu)
            counts, boxes = Counter(), 0
            for branch, (rate, _) in matrices[0].items():
                decision, visits = profile_edge(selected_terms(matrices, observed, branch), rate, threshold, 4)
                counts[decision] += 1
                boxes += visits
                if branch == edge:
                    assert decision != "reject"
            benchmark.append({"reference_leaves": leaves, "sites": length,
                              "upper_bound_boxes": boxes, "decisions": dict(counts)})
    assert maximal_error > 0
    print(json.dumps({"exact_conditional_likelihood_comparisons": messages,
                      "exact_box_point_comparisons": checks,
                      "enumerated_confidence_decisions": profiled_outcomes,
                      "maximum_exact_enumerated_miscoverage": float(maximal_error),
                      "synthetic_runs": benchmark}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
