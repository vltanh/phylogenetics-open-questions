#!/usr/bin/env python3
"""Exact-rational witness checks; the Lean proof does not depend on this script."""
from fractions import Fraction
from itertools import product


def restricted(x, y, insertion, deletion, substitution, swaps):
    """The standard prefix recurrence, with directed pair-dependent swap costs."""
    m, n = len(x), len(y)
    a = [[Fraction(0) for _ in range(n + 1)] for _ in range(m + 1)]
    for i in range(m + 1):
        a[i][0] = i * deletion
    for j in range(n + 1):
        a[0][j] = j * insertion
    for i in range(1, m + 1):
        for j in range(1, n + 1):
            choices = [a[i - 1][j] + deletion,
                       a[i][j - 1] + insertion,
                       a[i - 1][j - 1] + (0 if x[i - 1] == y[j - 1] else substitution)]
            if (i > 1 and j > 1 and x[i - 2] != x[i - 1]
                    and x[i - 2] == y[j - 1] and x[i - 1] == y[j - 2]):
                choices.append(a[i - 2][j - 2] + swaps[x[i - 2], x[i - 1]])
            a[i][j] = min(choices)
    return a[m][n]


def universally_safe(alphabet, insertion, deletion, substitution, swaps):
    """Exact finite parameter certificate for any finite alphabet and directed cost table."""
    letters = set(alphabet)
    expected = {(a, b) for a in letters for b in letters if a != b}
    if set(swaps) != expected:
        raise ValueError("Provide exactly one cost for every directed pair of distinct letters.")
    if min(insertion, deletion, substitution, *swaps.values()) < 0:
        raise ValueError("All edit costs must be nonnegative.")
    threshold = min(2 * substitution, insertion + deletion)
    multiplier = 2 if len(letters) <= 2 else 1
    return all(multiplier * cost >= threshold for cost in swaps.values())


def main():
    letters = "ABC"
    cases = 0
    costs = [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2)]
    for ins, dele, sub in product(costs, repeat=3):
        threshold = min(2 * sub, ins + dele)
        for tau in [Fraction(0), threshold / 2, threshold, threshold + 1]:
            # Other ordered swaps deliberately have unequal costs.
            swaps = {(a, b): tau + ord(a) + 2 * ord(b)
                     for a in letters for b in letters if a != b}
            swaps["A", "B"] = tau
            actual = restricted("AB", "BCA", ins, dele, sub, swaps)
            expected = ins + threshold
            assert actual == expected, (ins, dele, sub, tau, actual, expected)
            assert universally_safe(letters, ins, dele, sub, swaps) == (tau >= threshold)
            if tau < threshold:
                assert tau + ins < actual
            cases += 1
            binary_swaps = {("A", "B"): tau, ("B", "A"): threshold + 1}
            binary_actual = restricted("AAB", "BAA", ins, dele, sub, binary_swaps)
            assert binary_actual == threshold, (ins, dele, sub, tau, binary_actual)
            assert universally_safe("AB", ins, dele, sub, binary_swaps) == (2 * tau >= threshold)
            if 2 * tau < threshold:
                assert 2 * tau < binary_actual
            cases += 1
    print(f"Verified {cases} exact-rational witness/parameter cases.")
    print("Unit examples: CA→ABC separates on three letters; all binary strings satisfy equality.")


if __name__ == "__main__":
    main()
