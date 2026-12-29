"""Check endpoint arithmetic, projection, and a simulated four-taxon example."""

from fractions import Fraction as Q
from itertools import product
from math import comb, exp
from random import Random

from clock_regions import (
    PAIRS,
    contains,
    distance_interval,
    feasible,
    linear_constraints,
    match_interval,
    quartet_charts,
    retained_charts,
)


def direct_rate_exists(ages, intervals):
    lower, upper = Q(0), None
    for age, (lo, hi) in zip(ages, intervals, strict=True):
        if age == 0:
            if lo > 0:
                return False
            continue
        lower = max(lower, lo / age)
        if hi is not None:
            candidate = hi / age
            upper = candidate if upper is None else min(upper, candidate)
    return upper is None or (upper > 0 and lower <= upper)


def test_projection():
    chart = next(chart for chart in quartet_charts() if chart.name == "01|23")
    cases = ((Q(0), None), (Q(0), Q(0)), (Q(0), Q(1, 3)), (Q(1, 4), Q(3, 4)),
             (Q(1, 2), None), (Q(1), Q(1)))
    age_values = (Q(0), Q(1, 4), Q(1, 2), Q(1))
    checked = 0
    for left, right, root in product(cases, repeat=3):
        intervals = (left, root, root, root, root, right)
        constraints = linear_constraints(chart, [intervals])
        for ages in product(age_values, repeat=2):
            pair_ages = tuple((*ages, Q(1))[i] for i in chart.pair_age)
            assert contains(constraints, ages) == direct_rate_exists(pair_ages, intervals)
            checked += 1

    all_zero = (Q(0), Q(0))
    root_age = (Q(1), Q(1))
    zero_cherry = (all_zero, root_age, root_age, root_age, root_age, all_zero)
    assert feasible(linear_constraints(chart, [zero_cherry]))
    assert not feasible(linear_constraints(chart, [zero_cherry], positive_edges=True))
    assert len({chart.name for chart in quartet_charts()}) == 15
    print(f"Rate elimination agrees with direct intersection in {checked} cases.")


def test_binomial_coverage():
    checked = 0
    for n in (1, 2, 8, 17):
        error = Q(1, 40)
        intervals = [match_interval(n, successes, error) for successes in range(n + 1)]
        for p in (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)):
            omitted = sum(
                comb(n, k) * p**k * (1 - p)**(n - k)
                for k, (lo, hi) in enumerate(intervals)
                if not lo <= p <= hi
            )
            assert omitted <= error
            checked += 1
    assert distance_interval(2, Q(0), Q(1, 2)) is None
    assert distance_interval(2, Q(1), Q(1)) == (Q(0), Q(0))
    assert distance_interval(2, Q(1, 3), Q(1)) == (Q(0), None)
    print(f"Exact binomial noncoverage bounds checked at {checked} settings.")


def simulate_balanced(n, alphabet, rate, ages, seed):
    """Simulate the equal-input transition law; all inference uses rational data."""
    rng = Random(seed)
    counts = [0] * len(PAIRS)

    def descend(state, length):
        if rng.random() < exp(-float(rate * length) / 2):
            return state
        return rng.randrange(alphabet)

    for _ in range(n):
        root = rng.randrange(alphabet)
        tips = []
        for age in ages:
            split = descend(root, 1 - age)
            tips.extend(descend(split, age) for _ in range(2))
        for pair_index, (a, b) in enumerate(PAIRS):
            counts[pair_index] += tips[a] == tips[b]
    return tuple(counts)


def test_example():
    ages = Q(1, 4), Q(1, 2)
    summaries = [
        (alphabet, 512, simulate_balanced(512, alphabet, rate, ages, seed))
        for alphabet, rate, seed in ((2, Q(3, 4), 73), (4, Q(7, 5), 113))
    ]
    retained = retained_charts(summaries)
    assert tuple(retained) == ("01|23",), (summaries, tuple(retained))
    assert contains(retained["01|23"], ages)
    print(f"Molecules: {summaries}")
    print("The joint 95% region retains only 01|23, including ages (1/4, 1/2).")


if __name__ == "__main__":
    test_projection()
    test_binomial_coverage()
    test_example()
