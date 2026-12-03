"""Exact maximum-likelihood moment fit for an unclocked CFN tripod."""

from fractions import Fraction
from typing import NamedTuple


PAIRS = ((0, 1), (0, 2), (1, 2))


class TripodFit(NamedTuple):
    pair_moments: tuple[Fraction, Fraction, Fraction]
    finite_fidelities_squared: tuple[Fraction, Fraction, Fraction] | None


def folded_moments(counts):
    """Numbers of patterns (+++), (++-), (+-+), (+--), modulo complement."""
    total = sum(counts)
    if len(counts) != 4 or total <= 0 or any(c < 0 for c in counts):
        raise ValueError("four nonnegative counts with positive sum required")
    a, b, c, d = counts
    return tuple(Fraction(value, total) for value in
                 (a + b - c - d, a - b + c - d, a - b - c + d))


def maximum_likelihood(counts):
    """Return the unique fitted law and squared fidelities when finite."""
    moments = folded_moments(counts)
    minimum = min(range(3), key=moments.__getitem__)
    other = [i for i in range(3) if i != minimum]
    if min(moments[i] for i in other) <= 0:
        best = max(range(3), key=moments.__getitem__)
        optimum = [Fraction(0)] * 3
        optimum[best] = max(Fraction(0), moments[best])
        return TripodFit(tuple(optimum), None)
    optimum = list(moments)
    optimum[minimum] = max(moments[minimum], moments[other[0]] * moments[other[1]])
    q12, q13, q23 = optimum
    squared = (q12*q13/q23, q12*q23/q13, q13*q23/q12)
    return TripodFit(tuple(optimum), squared)


def law(moments):
    a, b, c = moments
    return ((1+a+b+c)/4, (1+a-b-c)/4, (1-a+b-c)/4, (1-a-b+c)/4)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=int, nargs=4, help="counts for +++, ++-, +-+, +--")
    fit = maximum_likelihood(parser.parse_args().counts)
    print("pair moments", *(str(q) for q in fit.pair_moments))
    if fit.finite_fidelities_squared is None:
        print("fit requires an infinite branch length")
    else:
        print("squared fidelities", *(str(t) for t in fit.finite_fidelities_squared))
