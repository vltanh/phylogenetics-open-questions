"""Exact full-support boundary certificates for the four-taxon CFN model."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from json import dumps
from math import prod


BASE_COUNTS = (9, 6, 6, 27, 6, 2, 2, 6)
BASE_LAW = tuple(Fraction(x, sum(BASE_COUNTS)) for x in BASE_COUNTS)
RADIUS = Fraction(1, 2**40)
SPECTRUM_RADIUS = Fraction(1, 2**10)
TILT = Fraction(1, 8)
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
CROSS = tuple(product(*SPLITS[0]))
EVEN = tuple(tuple(leaf for leaf in range(4) if mask & (1 << leaf)) for mask in range(16)
             if mask.bit_count() % 2 == 0)
SIGNS = tuple(tuple(-1 if mask & (1 << j) else 1 for j in range(4)) for mask in range(8))


def character(pattern, taxa):
    return prod(pattern[i] for i in taxa)


def folded_moments(law):
    return {taxa: sum(likelihood * character(pattern, taxa)
                      for likelihood, pattern in zip(law, SIGNS, strict=True))
            for taxa in EVEN}


def spectrum(theta, split):
    """Fold states by the observed state at leaf 4 and use the even characters."""
    theta = tuple(map(Fraction, theta))
    moment = {}
    for taxa in EVEN:
        crosses = len(set(taxa).intersection(split[0])) % 2
        moment[taxa] = prod(theta[i] for i in taxa) * theta[4]**crosses
    return tuple(sum(m * character(pattern, sites) for sites, m in moment.items()) / 8 for pattern in SIGNS)


def detached_pair(u, v):
    u, v = Fraction(u), Fraction(v)
    return tuple((1 + u * pattern[0] * pattern[1]) * (1 + v * pattern[2] * pattern[3]) / 8
                 for pattern in SIGNS)


def tilt_function(pattern):
    return sum(character(pattern, pair) for pair in CROSS)


def pair_products(law):
    moments = folded_moments(law)
    return moments[0, 1], moments[2, 3]


def distance(left, right):
    return sum(abs(a - b) for a, b in zip(left, right, strict=True))


def certified_ridge(counts):
    if len(counts) != 8 or any(type(c) is not int or c <= 0 for c in counts):
        raise ValueError("Supply eight positive integer counts in folded bit mask order")
    sample = tuple(Fraction(c, sum(counts)) for c in counts)
    data_distance = distance(sample, BASE_LAW)
    if data_distance > RADIUS:
        raise ValueError("The data lie outside the proved four-taxon certificate neighborhood")
    u, v = pair_products(sample)
    return {
        "folded_counts": counts,
        "distance_from_example": str(data_distance),
        "topology": "12|34",
        "internal_fidelity": "0",
        "compatible_pendant_products": [str(u), str(v)],
        "closed_cube_maximizing_spectrum": [str(p) for p in detached_pair(u, v)],
        "parameterization": "(x, u/x, y, v/y, 0)",
        "parameters_x_and_y_intervals": [[str(u), "1"], [str(v), "1"]],
        "finite_branch_model_attains_supremum": False,
    }


def robustness_inequalities():
    """The rational constants for the analytic localization and derivative proof."""
    data_minimum = min(BASE_LAW)
    model_minimum = min(detached_pair(Fraction(1, 2), Fraction(1, 2)))
    pmin = model_minimum - SPECTRUM_RADIUS
    joint_limit = Fraction(1, 2) - 3 * SPECTRUM_RADIUS
    grad_error = 4 * (RADIUS + Fraction(3, 2) * SPECTRUM_RADIUS) / pmin
    derivative_gap = 4 * TILT * joint_limit
    return (
        data_minimum - RADIUS > Fraction(1, 64),
        model_minimum == Fraction(1, 32),
        640 * RADIUS < data_minimum * SPECTRUM_RADIUS**2 / 2,
        joint_limit**2 > 3 * SPECTRUM_RADIUS,
        pmin > 0,
        grad_error < derivative_gap,
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--counts", nargs=8, type=int, default=BASE_COUNTS,
                        help="Folded sequence-pattern counts in bit mask order")
    args = parser.parse_args()
    print(dumps(certified_ridge(args.counts), indent=2))
