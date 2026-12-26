"""Exact quartet and perfectly balanced split comparisons for BME relaxations."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json


def beta(rooted, k):
    return (1 + 2*k if rooted else 2) if k < 2 else 3 * 4 ** (k - 1)


def quartet_values(pair_totals):
    total = sum(pair_totals)
    minimum = min(pair_totals)
    return Q(total + minimum, 4), Q(3*total + 7*minimum, 16)


def quartet_witness():
    """Return P and the four level matrices for a prescribed 2|2 cut."""
    return (Q(1, 4), Q(1, 4), Q(1, 2)), [
        (Q(d, 128), Q(a, 128), Q(a, 128), Q(b, 128))
        for d, a, b in ((11, 9, 6), (11, 5, 0), (3, 1, 0), (1, 0, 0))
    ]


def balanced_levels(K, p):
    """Scale each level by n^2. Return diagonals 1, within A, within B, and cross."""
    n = 2 ** K
    p = min(p, n - p)
    if not (K >= 2 and 1 <= p < n):
        raise ValueError("Require a nontrivial split with height at least two")
    q = n - p
    for k in range(K + 1):
        a = 2 ** (K - k)
        cross = Q(max(a - p, 0), q)
        within_p = Q(a - 1, p - 1) if a <= p and p > 1 else Q(1 if a > p else 0)
        within_q = (a - 1 - p * cross) / (q - 1)
        yield Q(1), within_p, within_q, cross


def balanced_values(K, p, rooted=False):
    """Return the exact LP, native SDP, and height-K tree values for the cut."""
    n = 2 ** K
    p = min(p, n - p)
    scales = list(balanced_levels(K, p))
    native = Q(2 * p * (n - p), n * n) * sum(
        beta(rooted, k) * row[-1] for k, row in enumerate(scales))
    integer = Q(0)
    for k in range(K + 1):
        a = 2 ** (K - k)
        tail = p % a
        integer += Q(2 * beta(rooted, k) * tail * (a - tail), n*n)
    return None if rooted else Q(1), native, integer


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("split_size", type=int)
    args = parser.parse_args()
    try:
        lp, sdp, integer = balanced_values(args.height, args.split_size)
        _, rooted_sdp, rooted_integer = balanced_values(args.height, args.split_size, rooted=True)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps({"unrestricted_facet_lp": str(lp), "unrooted_sdp": str(sdp),
                      "height_capped_unrooted_tree": str(integer),
                      "rooted_sdp": str(rooted_sdp),
                      "height_capped_rooted_tree": str(rooted_integer)}, indent=2))


if __name__ == "__main__":
    main()
