"""Exact PDA symmetry moments using integer dyadic evaluations."""
import argparse
from fractions import Fraction
from math import comb


def moment_table(limit, order=2):
    """Return J(1,n,k) for 1 <= n <= limit, 0 <= k <= order."""
    if limit < 1 or order < 0:
        raise ValueError("positive leaf count and nonnegative order required")
    binom = [[comb(k, l) for l in range(k + 1)] for k in range(order + 1)]
    q = 1 << (limit.bit_length() - 1)
    child = None
    while q:
        bound = limit // q
        row = [None, [1] + [0] * order]
        for n in range(2, bound + 1):
            acc = [0] * (order + 1)
            for i in range(1, n // 2 + 1):
                left, right = row[i], row[n - i]
                multiple = 1 if 2 * i == n else 2
                for k in range(order + 1):
                    acc[k] += multiple * sum(
                        weight * left[l] * right[k - l]
                        for l, weight in enumerate(binom[k])
                    )
            twice = [a << q for a in acc]
            if n % 2 == 0:
                diag = child[n // 2]
                for k, weights in enumerate(binom):
                    twice[k] += sum(weight * (diag[l] << (l + 1))
                                    for l, weight in enumerate(weights))
                    twice[k] -= diag[k] << (q + k)
            assert all(x >= 0 and x % 2 == 0 for x in twice)
            row.append([x // 2 for x in twice])
        child = row
        q //= 2
    return child


def index_moments(n, row):
    mass, first, second = row[:3]
    return Fraction((n - 1) * mass - first, mass), Fraction(second*mass - first**2, mass**2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    args = parser.parse_args()
    counts = moment_table(args.leaves)[args.leaves]
    mean, variance = index_moments(args.leaves, counts)
    print(f"Mean\n{mean}\nVariance\n{variance}")
