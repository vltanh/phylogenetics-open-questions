"""Check calibrated ages, cross-node covariance and invalid pair tables."""

from itertools import product
from math import isclose
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from estimate import date_nodes


def assert_rejected(counts, reason, calibration=80):
    try:
        date_nodes(counts, {"root": [(0, 1)]}, "root", calibration)
    except ValueError as error:
        assert reason in str(error), error
    else:
        raise AssertionError(f"Expected a {reason} error.")


def verify_invalid_tables():
    # The second row is exactly three times the first.
    singular = [[3, 8, 4, 3], [9, 24, 12, 9], [2, 3, 12, 13], [10, 6, 9, 7]]
    counts = {(i, j): value for i, row in enumerate(singular) for j, value in enumerate(row)}
    assert_rejected(counts, "singular")
    assert_rejected(counts, "positive node calibration", float("nan"))
    assert_rejected(counts, "positive node calibration", float("inf"))
    assert_rejected({(i, i): i + 1 for i in range(4)}, "calibrating distance")
    assert_rejected({(0, 1): 2, (1, 0): 3, (2, 2): 4, (3, 3): 5}, "negative determinant")


def multiply(left, right):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*right)] for row in left]


def verify_cross_node_covariance():
    states = range(4)
    step = [[(4, 2, 1, 1)[(j - i) % 4] for j in states] for i in states]
    two = multiply(step, step)
    three = multiply(two, step)
    counts = {
        (a, b, c, d): sum(
            three[root][a] * step[root][middle] * two[middle][b] * step[middle][young]
            * step[young][c] * step[young][d]
            for root, middle, young in product(states, repeat=3)
        )
        for a, b, c, d in product(states, repeat=4)
    }
    nodes = {"older": [(0, 1), (0, 2), (0, 3)], "middle": [(1, 2), (1, 3)], "younger": [(2, 3)]}
    ages, covariance = date_nodes(counts, nodes, "older", 90)
    assert all(isclose(ages[node], expected, abs_tol=1e-10)
               for node, expected in zip(nodes, (90, 60, 30)))
    assert abs(covariance["middle", "younger"]) > 0
    assert covariance["older", "middle"] == covariance["older", "younger"] == 0

    n = sum(counts.values())
    expanded = {pattern: 16 * count for pattern, count in counts.items()}
    baseline = date_nodes(expanded, nodes, "older", 90)[0]
    influences = {node: [] for node in nodes}
    for pattern in counts:
        expanded[pattern] += 1
        perturbed = date_nodes(expanded, nodes, "older", 90)[0]
        expanded[pattern] -= 1
        for node in nodes:
            influences[node].append((perturbed[node] - baseline[node]) * (16 * n + 1))
    centered = {}
    for node, entries in influences.items():
        mean = sum(c * g for c, g in zip(counts.values(), entries)) / n
        centered[node] = [g - mean for g in entries]
    for left, right in product(nodes, repeat=2):
        estimate = sum(c * x * y for c, x, y in zip(counts.values(), centered[left], centered[right]))
        estimate /= n * (n - 1)
        assert isclose(estimate, covariance[left, right], rel_tol=2e-4, abs_tol=1e-12)


if __name__ == "__main__":
    verify_invalid_tables()
    verify_cross_node_covariance()
    print("Verified invalid-table handling and cross-node covariance.")
