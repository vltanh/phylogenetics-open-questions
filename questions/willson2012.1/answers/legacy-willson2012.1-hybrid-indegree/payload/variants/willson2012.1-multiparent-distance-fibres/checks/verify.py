#!/usr/bin/env python3
"""Exact reconstruction and independent displayed-tree graph checks.

Uses only the Python standard library. Run `python3 checks/verify.py`.
The graph path computation does not use the algebraic distance formulas.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import Random


@dataclass(frozen=True)
class Parameters:
    trunk: F
    child: F
    arms: tuple
    anchors: tuple
    witnesses: dict
    probabilities: tuple

    @property
    def k(self):
        return len(self.arms)

    def valid(self):
        assert self.k >= 2
        assert len(self.anchors) == len(self.probabilities) == self.k
        assert all(x > 0 for x in (self.trunk, self.child, *self.arms,
                                  *self.anchors, *self.witnesses.values(),
                                  *self.probabilities))
        assert sum(self.probabilities) == 1


def add_edge(graph, u, v, weight):
    graph.setdefault(u, []).append((v, F(weight)))
    graph.setdefault(v, []).append((u, F(weight)))


def path_distance(graph, start, target):
    """Unique path length in a tree, using its adjacency list only."""
    stack, seen = [(start, F(0))], set()
    while stack:
        vertex, distance = stack.pop()
        if vertex == target:
            return distance
        seen.add(vertex)
        stack.extend((neighbor, distance + weight)
                     for neighbor, weight in graph[vertex] if neighbor not in seen)
    raise AssertionError("Disconnected displayed tree")


def tips(parameters):
    return ["r", "y"] + [("x", i) for i in range(parameters.k)] + [
        ("z", i) for i in sorted(parameters.witnesses)]


def displayed_tree(parameters, chosen):
    graph = {}
    add_edge(graph, "r", "v", parameters.trunk)
    add_edge(graph, "h", "y", parameters.child)
    add_edge(graph, ("q", chosen), "h", 0)
    for i in range(parameters.k):
        add_edge(graph, "v", ("q", i), parameters.arms[i])
        add_edge(graph, ("q", i), ("x", i), parameters.anchors[i])
        if i in parameters.witnesses:
            add_edge(graph, ("q", i), ("z", i), parameters.witnesses[i])
    assert sum(len(row) for row in graph.values()) // 2 == len(graph) - 1
    return graph


def observed_distances(parameters):
    parameters.valid()
    observed = {(x, y): F(0) for x, y in product(tips(parameters), repeat=2)}
    for chosen, probability in enumerate(parameters.probabilities):
        graph = displayed_tree(parameters, chosen)
        for x, y in observed:
            observed[x, y] += probability * path_distance(graph, x, y)
    return observed


def recover_summary(k, calibrated, distance):
    """Recover exactly the observable summary; requires exact model distances."""
    t = (distance["r", ("x", 0)] + distance["r", ("x", 1)]
         - distance[("x", 0), ("x", 1)]) / 2
    u = tuple(distance["r", ("x", i)] - t for i in range(k))
    v = tuple((distance["r", "y"] + distance["r", ("x", i)]
               - distance["y", ("x", i)]) / 2 - t for i in range(k))
    c = distance["r", "y"] - t - sum(v)
    a = {i: (distance["r", ("x", i)] + distance["r", ("z", i)]
             - distance[("x", i), ("z", i)]) / 2 - t for i in calibrated}
    d = {i: distance["r", ("z", i)] - t - a[i] for i in calibrated}
    return t, c, u, v, a, d


def parameterize(summary, probabilities):
    """An exact member of the complete positive fibre, or ValueError."""
    t, c, u, v, calibrated_arms, d = summary
    q = tuple(map(F, probabilities))
    if len(q) != len(u) or sum(q) != 1 or any(qi <= 0 for qi in q):
        raise ValueError("Probabilities must be positive and sum to one")
    if any(q[i] * u[i] <= v[i] for i in range(len(u))):
        raise ValueError("A private pendant length would not be positive")
    if any(q[i] * a != v[i] for i, a in calibrated_arms.items()):
        raise ValueError("A calibrated probability is inconsistent")
    arms = tuple(v[i] / q[i] for i in range(len(q)))
    result = Parameters(t, c, arms, tuple(u[i] - arms[i] for i in range(len(q))), d, q)
    result.valid()
    return result


def reconstruct(k, calibrated, distance, known_probabilities=None):
    """Return the unique parameter point if known probabilities or sampling suffice.

    Raises ValueError when there are multiple uncalibrated parents. In that case
    `recover_summary` and `parameterize` give the exact set-valued answer.
    """
    summary = recover_summary(k, calibrated, distance)
    if known_probabilities is not None:
        result = parameterize(summary, known_probabilities)
    else:
        _, _, _, v, a, _ = summary
        missing = set(range(k)) - set(calibrated)
        if len(missing) > 1:
            raise ValueError("Parameters are not identifiable; return their fibre")
        q = [F(0)] * k
        for i in calibrated:
            q[i] = v[i] / a[i]
        if missing:
            q[next(iter(missing))] = 1 - sum(q)
        result = parameterize(summary, q)
    if observed_distances(result) != distance:
        raise ValueError("Input is not the distance matrix of this topology")
    return result


def check_scaffold_inverse():
    """Use a non-star upstream tree with varying attachment depths."""
    k = 4
    graph = {}
    add_edge(graph, "r", "v0", F(2, 3))
    for i in range(k):
        if i:
            add_edge(graph, f"v{i-1}", f"v{i}", F(i + 1, 2))
        add_edge(graph, f"v{i}", ("q", i), F(i + 2, 3))
    b = tuple(F(i + 3, i + 1) for i in range(k))
    child = F(7, 5)
    p = tuple(F(i + 1, 10) for i in range(k))
    labels = ["r", "y"] + [("x", i) for i in range(k)]
    distances = {(x, y): F(0) for x, y in product(labels, repeat=2)}
    for chosen in range(k):
        tree = {x: list(row) for x, row in graph.items()}
        for i in range(k):
            add_edge(tree, ("q", i), ("x", i), b[i])
        add_edge(tree, ("q", chosen), "y", child)
        for x, y in distances:
            distances[x, y] += p[chosen] * path_distance(tree, x, y)
    recovered_b = []
    root_mean = sum(p[j] * distances["r", ("x", j)] for j in range(k))
    for i in range(k):
        row = sum(p[j] * distances[("x", i), ("x", j)] for j in range(k))
        bi = (distances["y", ("x", i)] - row - distances["r", "y"] + root_mean) / (2 * p[i])
        assert bi == b[i]
        recovered_b.append(bi)
    assert distances["r", "y"] - root_mean + sum(p[i] * recovered_b[i] for i in range(k)) == child
    for i in range(k):
        assert distances["r", ("x", i)] - b[i] == path_distance(graph, "r", ("q", i))
        for j in range(k):
            if i != j:
                assert distances[("x", i), ("x", j)] - b[i] - b[j] == path_distance(graph, ("q", i), ("q", j))


def main():
    rng = Random(20261129)
    unique_cases = ambiguous_cases = 0
    for k in range(2, 8):
        for _ in range(3):
            weights = [rng.randint(1, 9) for _ in range(k)]
            probabilities = tuple(F(w, sum(weights)) for w in weights)
            arms = tuple(F(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(k))
            anchors = tuple(F(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(k))
            for missing in (0, 1, 2):
                calibrated = set(range(k - missing))
                witnesses = {i: F(rng.randint(1, 9), 3) for i in calibrated}
                parameters = Parameters(F(2, 3), F(5, 7), arms, anchors, witnesses, probabilities)
                distances = observed_distances(parameters)
                summary = recover_summary(k, calibrated, distances)
                assert reconstruct(k, calibrated, distances, probabilities) == parameters
                if missing <= 1:
                    assert reconstruct(k, calibrated, distances) == parameters
                    unique_cases += 1
                else:
                    i, j = k - 2, k - 1
                    q = list(probabilities)
                    gap = q[j] - summary[3][j] / summary[2][j]
                    q[i] += gap / 2
                    q[j] -= gap / 2
                    alternative = parameterize(summary, q)
                    assert alternative != parameters
                    assert observed_distances(alternative) == distances
                    ambiguous_cases += 1
    check_scaffold_inverse()
    example = Parameters(F(1), F(2), (F(2), F(3), F(6)),
                         (F(3), F(2), F(1)), {0: F(4)}, (F(1, 2), F(1, 3), F(1, 6)))
    example_distances = observed_distances(example)
    alternative = parameterize(recover_summary(3, {0}, example_distances), (F(1, 2), F(3, 10), F(1, 5)))
    assert alternative.arms == (F(2), F(10, 3), F(5))
    assert alternative.anchors == (F(3), F(5, 3), F(2))
    assert observed_distances(alternative) == example_distances
    print(f"PASS: {unique_cases} unique recoveries; {ambiguous_cases} complete-matrix ambiguity checks;")
    print("      arbitrary non-star scaffold inverse; exact paper example; all distances from graph paths.")


if __name__ == "__main__":
    main()
