"""Exact entropy certificate for the quartet law in the paper."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import asin, pi, prod


TRUTH = (Q(398, 1000), Q(346, 1000), Q(3, 1000), Q(3, 1000), Q(134, 1000))
STATES = tuple(product(range(2), repeat=2))
STAR_LEFT = (45, 30, 0, 120, 0)
STAR_RIGHT = (85, 102, 120, 0, 0)
RESOLUTION_TWO = (45, 102, 0, 0, 120)
RESOLUTION_THREE = (85, 30, 0, 0, 120)
CONTENDERS = {
    1: {STAR_LEFT, STAR_RIGHT},
    2: {STAR_LEFT, STAR_RIGHT, RESOLUTION_TWO},
    3: {STAR_LEFT, STAR_RIGHT, RESOLUTION_THREE},
}


def cuts(pattern, left, right, sibling):
    edges = [
        ((pattern >> tip) & 1) != (left if tip in (0, sibling) else right)
        for tip in range(4)
    ]
    return (*edges, left != right)


def pattern_law(rates):
    result = []
    for pattern in range(8):
        result.append(sum(
            prod(rate if cut else 1 - rate for rate, cut in zip(rates, cuts(pattern, a, b, 1)))
            for a, b in STATES
        ))
    return tuple(result)


def subset_mass(law, mask):
    return sum((law[pattern] for pattern in range(1, 8) if mask & (1 << (pattern - 1))), Q())


def reduced_logs(x, terms=16):
    """Bound log(x) by the odd-power expansion for 1 <= x <= 2."""
    z = (x - 1) / (x + 1)
    lower = 2 * sum((z ** (2 * i + 1) / (2 * i + 1) for i in range(terms)), Q())
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + tail


@cache
def log_bounds(x):
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x > 2:
        x /= 2
        exponent += 1
    lo, hi = reduced_logs(x)
    twice = sorted(exponent * endpoint for endpoint in reduced_logs(Q(2)))
    return lo + twice[0], hi + twice[1]


def entropy_bounds(q):
    q = min(q, Q(1, 2))
    if not q:
        return Q(), Q()
    alo, ahi = log_bounds(q)
    blo, bhi = log_bounds(1 - q)
    return -q * ahi - (1 - q) * bhi, -q * alo - (1 - q) * blo


def signatures(sibling):
    per_pattern = [
        [cuts(pattern, a, b, sibling) for a, b in STATES]
        for pattern in range(1, 8)
    ]
    for choices in product(*per_pattern):
        yield tuple(
            sum(1 << i for i, edges in enumerate(choices) if edges[edge])
            for edge in range(5)
        )


def certify(law):
    signatures_score = [
        entropy_bounds(subset_mass(law, mask))
        for mask in range(128)
    ]
    reference_masses = sorted(subset_mass(law, m) for m in STAR_LEFT)
    for orientations in CONTENDERS.values():
        for masks in orientations:
            assert sorted(subset_mass(law, m) for m in masks) == reference_masses

    lower = Q(200, 100)
    upper = sum(signatures_score[mask][1] for mask in STAR_LEFT)
    for sibling, contenders in CONTENDERS.items():
        evaluated = set()
        for masks in signatures(sibling):
            if masks in contenders:
                evaluated.add(masks)
            else:
                bound = sum(signatures_score[mask][0] for mask in masks)
                lower = min(lower, bound)
        assert evaluated == contenders
    assert lower - upper > Q(2, 1000)
    return upper, lower


def main():
    law = pattern_law(TRUTH)
    assert sum(law) == 1 and all(law)
    assert law[4] == law[7] and law[5] == law[6]
    a, b, c, d = law[4:]
    correlation = (a - b - c + d) / (a + b + c + d)
    assert correlation == (1 - 2 * TRUTH[0]) * (1 - 2 * TRUTH[1]) == Q(3927, 62500)
    optimum, challenger = certify(law)
    assert 10 * entropy_bounds(Q(1, 100000))[1] < Q(2, 1000)
    print("49,152 reconstructed site-assignment signatures")
    print(f"Population optimum < {float(optimum):.12f}")
    print(f"Other signatures > {float(challenger):.12f}")
    print(f"Limiting probability of an incorrect positive internal split: {0.5 - asin(float(correlation)) / pi:.12f}")


if __name__ == "__main__":
    main()
