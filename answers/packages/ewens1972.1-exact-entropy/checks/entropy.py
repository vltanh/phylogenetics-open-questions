"""Exact Ewens conditional sample-entropy probabilities, using integer product keys."""

import argparse
from fractions import Fraction
from functools import cache
from math import prod


def product_key(counts):
    return prod(j**j for j in counts)


@cache
def weight(k, n, h=None, *, point=False):
    """With h=None return the denominator, else return atom or cumulative weight."""
    if k == 0:
        return Fraction(n == 0 and (h is None or (h == 1 if point else h >= 1)))
    if n < k or (h is not None and h < 1):
        return Fraction(0)
    if k == 1:
        fits = h is None or (n**n == h if point else n**n <= h)
        return Fraction(int(fits), n)
    result = Fraction(0)
    for j in range(1, n - k + 2):
        factor = j**j
        if h is not None and factor > h:
            break
        if point and h is not None and h % factor:
            continue
        next_h = None if h is None else h // factor
        result += weight(k - 1, n - j, next_h, point=point) / j
    return result


def probabilities(counts):
    if not counts or any(j <= 0 for j in counts):
        raise ValueError("sample counts must form a nonempty list of positive integers")
    k, n = len(counts), sum(counts)
    h = product_key(counts)
    z = weight(k, n)
    return (weight(k, n, h, point=True) / z,
            (z - weight(k, n, h - 1)) / z,
            weight(k, n, h) / z)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="+", type=int, help="positive observed class sizes")
    args = parser.parse_args()
    try:
        atom, lower, upper = probabilities(args.counts)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"atom = {atom}\nP(B ≤ observed) = {lower}\nP(B ≥ observed) = {upper}")
