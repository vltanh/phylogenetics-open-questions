"""Conservative unfiltered Kingman bounds for a fixed segregating-site count."""

import argparse
from fractions import Fraction
from math import floor, isqrt


def bounds(n, m, theta):
    """Apply H_j ≤ 1 + log j < 1 + (7/10) bit_length(j)."""
    if n < 2 or m < 2 or theta <= 0:
        raise ValueError("Require n and m at least two and positive theta")
    scale = 10**9
    h = 1 + Fraction(7, 10) * (2 * n - 1).bit_length()
    square = 48 * h / (m // 2)
    upper = min(scale, isqrt(floor(scale**2 * square)) + 1)
    h_rest = 1 + Fraction(7, 10) * (2 * n - 2).bit_length()
    lower = max(0, (scale * (1 - 2 * (theta + 1) * h_rest / m)) // 36)
    return upper, lower


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="Diploid individuals")
    parser.add_argument("m", type=int, help="Segregating sites")
    parser.add_argument(
        "--theta", type=Fraction, default=Fraction(1), help="Scaled mutation rate"
    )
    args = parser.parse_args()
    try:
        upper, lower = bounds(args.n, args.m, args.theta)
    except ValueError as error:
        parser.error(str(error))
    print("Fixed-site uniqueness upper bound", f"{upper / 10**9:.9f}")
    print("Conditioned Poisson ambiguity lower bound", f"{lower / 10**9:.9f}")


if __name__ == "__main__":
    main()
