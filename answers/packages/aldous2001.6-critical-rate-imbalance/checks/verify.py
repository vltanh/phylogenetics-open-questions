"""Check the split and Colless laws with independent rational tree enumeration."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from json import dumps
from math import factorial
from pathlib import Path


RATIOS = tuple(map(Fraction, ("1/2", "1", "5/4", "3/2", "2", "5/2", "3", "4")))


@cache
def weight(ratio, k):
    if k == 0:
        return Fraction(1)
    return weight(ratio, k - 1) * (ratio + k - 1) / k


@cache
def split(ratio, size):
    weights = [weight(ratio, i - 1) for i in range(1, size)]
    return tuple(entry / sum(weights) for entry in weights)


def folded(ratio, size):
    result = defaultdict(Fraction)
    for i, probability in enumerate(split(ratio, size), start=1):
        result[min(i, size - i)] += probability
    return dict(result)


def yule_mean(size):
    half = size // 2
    return size * sum(Fraction(1, k) for k in range(1, half + 1)) - 2 * half


@cache
def mean(ratio, size):
    if size == 1:
        return Fraction(0)
    return sum(
        probability * (abs(2 * i - size) + mean(ratio, i) + yule_mean(size - i))
        for i, probability in enumerate(split(ratio, size), start=1)
    )


def births(tree, ratio):
    """One birth on each indexed leaf, with its instantaneous rate."""
    if tree == "A":
        yield ("A", "B"), ratio
    elif tree == "B":
        yield ("B", "B"), Fraction(1)
    else:
        left, right = tree
        for subtree, rate in births(left, ratio):
            yield (subtree, right), rate
        for subtree, rate in births(right, ratio):
            yield (left, subtree), rate


def leaf_count(tree):
    if isinstance(tree, str):
        return 1
    return sum(map(leaf_count, tree))


def colless(tree):
    if isinstance(tree, str):
        return 0
    left, right = tree
    return abs(leaf_count(left) - leaf_count(right)) + colless(left) + colless(right)


def unmarked(tree):
    if isinstance(tree, str):
        return "x"
    left, right = sorted(map(unmarked, tree))
    return f"({left}{right})"


def normalize(masses):
    total = sum(masses.values())
    return {key: mass / total for key, mass in masses.items()}


@cache
def shape_model(ratio, size):
    if size == 1:
        return {"x": Fraction(1)}
    masses = defaultdict(Fraction)
    for i, probability in enumerate(split(ratio, size), start=1):
        for left, left_p in shape_model(ratio, i).items():
            for right, right_p in shape_model(Fraction(1), size - i).items():
                first, second = sorted((left, right))
                masses[f"({first}{second})"] += probability * left_p * right_p
    return dict(masses)


def check_birth_histories(ratio, limit):
    # Ordered birth-history weights omit the common limiting time-simplex factor.
    # This independently enumerates pedigrees, without the split recurrence.
    histories = {"A": Fraction(1)}
    for size in range(2, limit + 1):
        successors = defaultdict(Fraction)
        for tree, mass in histories.items():
            for successor, rate in births(tree, ratio):
                successors[successor] += mass * rate
        histories = successors

        root, shapes = defaultdict(Fraction), defaultdict(Fraction)
        for tree, mass in normalize(histories).items():
            # Persistent A always branches left in this construction.
            root[leaf_count(tree[0])] += mass
            shapes[unmarked(tree)] += mass
        assert tuple(root[i] for i in range(1, size)) == split(ratio, size)
        assert dict(shapes) == shape_model(ratio, size)
        assert sum(mass * colless(tree) for tree, mass in normalize(histories).items()) == mean(
            ratio, size
        )
        assert sum(histories.values()) == factorial(size - 1) * weight(ratio, size - 1)


def check_order(ratio, limit):
    direction = (ratio - 1) * (ratio - 2)
    for size in range(2, limit + 1):
        assert sum(split(ratio, size)) == 1
        assert ratio * sum(weight(ratio, k) for k in range(size - 1)) == (
            (size - 1) * weight(ratio, size - 1)
        )
        distribution = folded(ratio, size)
        yule = folded(Fraction(1), size)
        for m in range(2, size // 2 + 1):
            difference = sum(distribution[k] - yule[k] for k in range(m, size // 2 + 1))
            if direction:
                assert difference * direction < 0
            else:
                assert difference == 0
        difference = mean(ratio, size) - yule_mean(size)
        if size >= 4 and direction:
            assert difference * direction > 0
        else:
            assert difference == 0
        for k in range(size - 2):
            assert weight(ratio, k + 2) - 2 * weight(ratio, k + 1) + weight(ratio, k) == (
                weight(ratio, k) * direction / ((k + 1) * (k + 2))
            )


def main():
    for ratio in RATIOS:
        check_birth_histories(ratio, 8)
        check_order(ratio, 40)
    for size in range(1, 14):
        assert shape_model(Fraction(2), size) == shape_model(Fraction(1), size)
    result = {
        "ratios": list(map(str, RATIOS)),
        "weighted_birth_histories_through_size": 8,
        "tail_and_mean_checks_through_size": 40,
        "equality_of_unmarked_shapes_through_size": 13,
        "four_taxon": {
            str(ratio): {
                "balanced_root_probability": str(folded(ratio, 4)[2]),
                "expected_colless": str(mean(ratio, 4)),
            }
            for ratio in RATIOS
        },
    }
    return dumps(result, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    results = main()
    assert Path(__file__).with_name("results.json").read_text() == results
    print(results, end="")
