"""Check matched-letter weights, compositional identities and affine obstructions."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from boundary import kernel, length_cdf, prefix_pmf, unit_constant_coefficients

ALPHABET = ("0", "1")
EQUILIBRIUM = {"0": F(1, 3), "1": F(2, 3)}


def transitions(survival):
    return {
        a: {b: survival * (a == b) + (1 - survival) * EQUILIBRIUM[b] for b in ALPHABET}
        for a in ALPHABET
    }


def words(cutoff):
    return ["".join(letters) for k in range(cutoff + 1) for letters in product(ALPHABET, repeat=k)]


def single_prefix(q, survival, k):
    if k == 0:
        return survival + (1 - survival) * (1 - q)
    return (1 - survival) * (1 - q) * q**k


def literal_kernel(x, y, q, survival, m):
    total = F(0)
    substitution = transitions(survival)
    for k in range(len(y) + 1):
        prefix_mass = sum(
            prod(single_prefix(q, survival, count) for count in lengths)
            for lengths in product(range(k + 1), repeat=m) if sum(lengths) == k
        )
        prefix_mass *= prod(EQUILIBRIUM[letter] for letter in y[:k])
        for retained in combinations(range(len(x)), len(y) - k):
            contribution = survival**len(retained) * (1 - survival)**(len(x) - len(retained))
            contribution *= prod(substitution[x[i]][target] for i, target in zip(retained, y[k:]))
            total += prefix_mass * contribution
    return total


def pf(q, survival, z):
    return survival + (1 - survival) * (1 - q) / (1 - q * z)


def main():
    small = words(3)
    counter = 0
    for q, p, phases in product((F(1, 3), F(1, 2)), (F(1, 4), F(2, 3), F(1)), (1, 2, 3)):
        substitution = transitions(p)
        for x, y in product(small, small):
            exact = kernel(x, y, q, p, EQUILIBRIUM, substitution, phases)
            assert exact == literal_kernel(x, y, q, p, phases)
            counter += 1
    print(f"{counter} rational string kernels match explicit path enumeration")

    identities = 0
    for q, p, u, z in product((F(1, 3), F(1, 2), F(3, 4)), (F(1, 2), F(4, 5)),
                                (F(1, 4), F(2, 3), F(1)), (F(0), F(1, 3), F(3, 4), F(1))):
        x = 1 - u + u * z
        assert pf(q, u, z) * pf(q, p, x) == pf(q, p * u, z)
        assert pf(q, p, z) * (1 - q) / (1 - q * (1 - p + p * z)) == (1 - q) / (1 - q * z)
        identities += 1
    print(f"{identities} exact composition and stationarity identity comparisons")

    middle = words(8)
    endpoints = words(2)
    count = 0
    for q, p, u, phases in ((F(1, 3), F(1, 2), F(2, 3), 1), (F(1, 4), F(3, 4), F(2, 5), 2)):
        second = {(z, y): kernel(z, y, q, u, EQUILIBRIUM, transitions(u), phases)
                  for z in middle for y in endpoints}
        for x in endpoints:
            first = [kernel(x, z, q, p, EQUILIBRIUM, transitions(p), phases) for z in middle]
            total = sum(first)
            assert total == length_cdf(len(x), 8, q, p, phases)
            for y in endpoints:
                truncated = sum(value * second[z, y] for value, z in zip(first, middle))
                direct = kernel(x, y, q, p * u, EQUILIBRIUM, transitions(p * u), phases)
                assert truncated <= direct <= truncated + 1 - total
                count += 1
    print(f"{count} string composition checks with exact finite-sum tail bounds")

    certificates = 0
    for q, p, exponent in product((F(1, 3), F(1, 2), F(3, 4)), (F(1, 4), F(2, 3)),
                                  (F(1, 3), F(1), F(3, 2), F(2), F(3))):
        _, first, second, third = unit_constant_coefficients(q, p, exponent, 3)
        r = q * p / (1 - q + q * p)
        assert first * third - second**2 == exponent**2 * (q - r)**4 * (1 - exponent**2) / 12
        if exponent.denominator == 1:
            h = prefix_pmf(q, p, 3, int(exponent))
            assert [coefficient / h[0] for coefficient in h] == [1, first, second, third]
        assert (first * third == second**2) == (exponent == 1)
        certificates += 1
    print(f"{certificates} exact three-coefficient affine obstructions")


if __name__ == "__main__":
    main()
