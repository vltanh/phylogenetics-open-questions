"""Exact finite check of the one-sided probabilistic graph in Jojic et al. §2."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


def probability_one(value, probability):
    return probability if value else 1 - probability


def root_probability(root):
    weight = Fraction(1, 2)
    for previous, current in zip(root, root[1:]):
        weight *= probability_one(current, Fraction(1 + previous, 3))
    return weight


def child_probability(root, child):
    weight = probability_one(child[0], Fraction(1 + root[0], 3))
    for j in range(1, len(child)):
        numerator = 1 + root[j - 1] + root[j] + child[j - 1]
        weight *= probability_one(child[j], Fraction(numerator, 5))
    return weight


def marginal(posterior, start, stop):
    result = defaultdict(Fraction)
    for root, weight in posterior.items():
        result[root[start:stop]] += weight
    return dict(result)


def main():
    observed = ((0, 0, 0), (0, 0, 1))
    sequences = tuple(product(range(2), repeat=3))
    total = Fraction(0)
    joint = {}
    visible = defaultdict(Fraction)
    for root, left, right in product(sequences, repeat=3):
        weight = (root_probability(root) * child_probability(root, left)
                  * child_probability(root, right))
        total += weight
        visible[left, right] += weight
        if (left, right) == observed:
            joint[root] = weight
    assert total == 1
    likelihood = visible[observed]
    posterior = {root: weight / likelihood for root, weight in joint.items()}
    assert sum(posterior.values()) == 1
    leading = marginal(posterior, 0, 2)
    trailing = marginal(posterior, 1, 3)
    overlap_left = sum(weight for (_, shared), weight in leading.items() if shared)
    overlap_right = sum(weight for (shared, _), weight in trailing.items() if shared)
    assert overlap_left == overlap_right

    # Compare what is predicted by keeping or discarding the earlier column.
    columns = tuple(zip(*observed))
    middle = middle_last = first_middle = Fraction(0)
    for leaves, weight in visible.items():
        first, second, last = zip(*leaves)
        if second == columns[1]:
            middle += weight
            if last == columns[2]:
                middle_last += weight
            if first == columns[0]:
                first_middle += weight
    full_history = likelihood / first_middle
    one_column_history = middle_last / middle
    assert full_history != one_column_history
    print(f"Joint total: {total}")
    print(f"Observed likelihood: {likelihood}")
    print(f"Shared posterior probability from both windows: {overlap_left}")
    print("Final-column prediction from two earlier columns:", full_history)
    print("Final-column prediction from one earlier column:", one_column_history)


if __name__ == "__main__":
    main()
