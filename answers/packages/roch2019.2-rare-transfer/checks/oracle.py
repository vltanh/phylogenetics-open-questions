"""Independent likelihood, parsimony and bootstrap checks on binary quartet patterns."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

from verify import cfn_distribution, optimized_site_masses

BIT = (0, 1)
SIDES = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))
COLUMNS = tuple(product(BIT, repeat=4))


def transition(parent, child, flip_prob):
    return (1 - flip_prob) if parent == child else flip_prob


def probability(column, side, params):
    result = F(0)
    for x, y in product(BIT, repeat=2):
        states = (x, y)
        result += transition(x, y, params[-1]) * prod(
            transition(states[end], value, q)
            for end, value, q in zip(side, column, params[:4], strict=True)
        ) / 2
    return result


def parsimony(column, side):
    return min(
        int(states[0] != states[1]) + sum(states[end] != value for end, value in zip(side, column, strict=True))
        for states in product(BIT, repeat=2)
    )


def likelihood_and_parsimony():
    optimized = optimized_site_masses()
    rates = list(product((F(0), F(1, 2)), repeat=5))
    rates += [(r, r**3, r, r**3, r**3) for r in (F(1, 99), F(3, 10), F(100, 201))]
    for topology, side in enumerate(SIDES):
        for params in rates:
            distribution = cfn_distribution(tuple(i for i, end in enumerate(side) if end), params)
            for column in COLUMNS:
                assert probability(column, side, params) == distribution[column]
        for column in COLUMNS:
            closed = F(1, 2) ** (1 + parsimony(column, side))
            assert max(probability(column, side, rate) for rate in rates) == closed
            assert optimized[topology][column] == closed


@cache
def topology_probability_on_repeated_column(column, topology):
    optimum = min(parsimony(column, side) for side in SIDES)
    winners = [i for i, side in enumerate(SIDES) if parsimony(column, side) == optimum]
    return F(int(topology in winners), len(winners))


def bootstrap_filter_upper_bound():
    # Each replicate that repeats one observed column has probability L**(-L).
    complements = [tuple(1 - value for value in side) for side in SIDES]
    contrast_columns = [*SIDES, *complements, (0, 0, 0, 0), (1, 0, 0, 0)]
    for length in range(1, 6):
        threshold = 1 - F(2, 3) / length**length
        for columns in product(contrast_columns, repeat=length):
            for t, side in enumerate(SIDES):
                votes = [topology_probability_on_repeated_column(x, t) for x in columns]
                compatible = all(x in (side, complements[t]) for x in columns)
                upper = 1 - sum(1 - rate for rate in votes) / length**length
                assert (upper > threshold) == compatible
                if compatible:
                    assert upper == 1


if __name__ == '__main__':
    likelihood_and_parsimony()
    bootstrap_filter_upper_bound()
    print('Independent likelihood, parsimony and exact bootstrap bounds passed.')
