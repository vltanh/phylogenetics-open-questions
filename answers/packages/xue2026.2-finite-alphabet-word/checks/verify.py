#!/usr/bin/env python3
"""Exact verification on synthetic mark processes and small finite alphabets."""

from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from finite_rows import recover_equal_input, recover_position_rows, recover_reversible


def compositions(total, width):
    if width == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, width - 1):
            yield (first,) + rest


def independent_observations(word, kernel, beta, c):
    """Enumerate family sizes and select the mark in the first nonempty family."""
    m, k = len(word), len(kernel)
    q = 1 - beta / (1 + c)
    family = [q] + [beta * (c / (1 + c))**(n-1) / (1 + c)**2 for n in range(1, m + 1)]
    observations = []
    for n in range(1, m + 1):
        by_symbol = [F(0)] * k
        for sizes in compositions(n, m):
            first = next(i for i, size in enumerate(sizes) if size)
            weight = F(1)
            for size in sizes:
                weight *= family[size]
            for b in range(k):
                by_symbol[b] += weight * kernel[word[first]][b]
        observations.append(tuple(by_symbol))
    return observations


def founder_survival_observations(word, transition, pi, beta, c, survival):
    """Compute marks by splitting surviving-founder and replaced-founder events."""
    m = len(word)
    tail = c / (1 + c)
    family = [1 - beta / (1 + c)] + [
        beta * tail**(n - 1) / (1 + c)**2 for n in range(1, m + 1)
    ]
    retained = [F(0)] + [
        survival * tail**(n - 1) / (1 + c) for n in range(1, m + 1)
    ]
    observed = []
    for n in range(1, m + 1):
        probabilities = [F(0)] * len(pi)
        for sizes in compositions(n, m):
            first = next(i for i, size in enumerate(sizes) if size)
            rest = F(1)
            for i, size in enumerate(sizes):
                if i != first:
                    rest *= family[size]
            at = sizes[first]
            for b, equilibrium in enumerate(pi):
                probabilities[b] += rest * (
                    retained[at] * transition[word[first]][b]
                    + (family[at] - retained[at]) * equilibrium
                )
        observed.append(tuple(probabilities))
    return observed


def equal_kernel(pi, rho):
    return tuple(tuple(rho * (i == j) + (1 - rho) * p for j, p in enumerate(pi))
                 for i in range(len(pi)))


def marked_kernel(transition, pi, alpha):
    return tuple(tuple(alpha * value + (1 - alpha) * pi[j] for j, value in enumerate(row))
                 for row in transition)


def check_equal():
    count = 0
    for pi in ((F(2, 7), F(5, 7)), (F(1, 2), F(1, 3), F(1, 6)),
               (F(1, 4), F(2, 5), F(7, 20), F(0))):
        rho = F(1, 3)
        kernel = equal_kernel(pi, rho)
        for m in range(1, 5):
            for word in product(range(len(pi)), repeat=m):
                for beta, c in ((F(1, 2), F(1, 2)), (F(1), F(1)), (F(2), F(2))):
                    observed = independent_observations(word, kernel, beta, c)
                    rows = recover_position_rows(beta, c, observed)
                    assert rows == tuple(kernel[x] for x in word)
                    assert recover_equal_input(rows, pi) == (word, rho)
                    count += 1
    return count


def check_reversible():
    pi1 = (F(1, 3),) * 3
    v, w = (2, 1, -3), (4, -5, 1)
    z = F(1, 100)
    distinct_modes = tuple(tuple(F(1, 3) + z*F(v[i]*v[j], 14) + z*z*F(w[i]*w[j], 42)
                                 for j in range(3)) for i in range(3))
    # This reversible semigroup does not satisfy the largest-in-column condition.
    assert distinct_modes[0][1] > distinct_modes[1][1]

    pi2 = (F(1, 10), F(1, 5), F(3, 10), F(2, 5))
    group = (0, 0, 1, 1)
    group_mass = (pi2[0] + pi2[1], pi2[2] + pi2[3])
    # Exponential of a sum of commuting within-group and whole-law resets.
    unequal_pi = tuple(tuple(
        F(1, 8) * (i == j)
        + F(3, 8) * (group[i] == group[j]) * pi2[j] / group_mass[group[i]]
        + F(1, 2) * pi2[j] for j in range(4)) for i in range(4))
    count = 0
    for transition, pi in ((distinct_modes, pi1), (unequal_pi, pi2)):
        k = len(pi)
        for base in permutations(range(k)):
            word = base + (base[-1], base[0])
            for beta, c, survival in ((F(1, 2), F(1, 2), F(1, 4)), (F(2), F(2), F(1, 2))):
                alpha = survival * (1 + c) / beta
                kernel = marked_kernel(transition, pi, alpha)
                observations = founder_survival_observations(word, transition, pi, beta, c, survival)
                assert observations == independent_observations(word, kernel, beta, c)
                rows = recover_position_rows(beta, c, observations)
                assert rows == tuple(kernel[x] for x in word)
                assert recover_reversible(rows, alpha) == (word, pi, transition)
                count += 1
    return count


def check_coverage_obstruction():
    # These eigenvalues are from the generator with gamma*t=log(2)
    # and eta*t equal to log(2) or twice that value.
    symmetric = (-2, 1, 1)
    antisymmetric = (0, 1, -1)

    def transition(antisymmetric_eigenvalue):
        return tuple(tuple(
            F(1, 3) + F(symmetric[i] * symmetric[j], 48)
            + antisymmetric_eigenvalue * F(antisymmetric[i] * antisymmetric[j], 2)
            for j in range(3)) for i in range(3))

    a, b = transition(F(1, 8)), transition(F(1, 32))
    assert a != b and a[0] == b[0]
    params = ((0, 0), (F(1, 3),) * 3, F(2), F(2), F(1, 2))
    x, pi, beta, c, survival = params
    assert (founder_survival_observations(x, a, pi, beta, c, survival) ==
            founder_survival_observations(x, b, pi, beta, c, survival))


def check_invalid_equal_input():
    pi = (F(1, 3),) * 3
    # A unique positive excess and total mass one do not suffice for equal input.
    try:
        recover_equal_input(((F(2, 3), F(1, 4), F(1, 12)),), pi)
    except ValueError:
        pass
    else:
        raise AssertionError("a row outside the equal-input mixture was accepted")


if __name__ == "__main__":
    check_coverage_obstruction()
    check_invalid_equal_input()
    print(f"PASS: {check_equal()} equal-input and {check_reversible()} reversible exact recoveries")
