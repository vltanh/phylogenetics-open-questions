"""Exact finite references for conditional tests of partition rates."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, prod


def partition_table(data, sizes, alphabet):
    table = []
    start = 0
    for size in sizes:
        counts = Counter(data[start:start + size])
        table.append(tuple(counts[x] for x in alphabet))
        start += size
    return tuple(table)


def allocation_mass(table):
    sizes = tuple(sum(row) for row in table)
    pooled = tuple(map(sum, zip(*table)))
    numerator = prod(map(factorial, sizes)) * prod(map(factorial, pooled))
    denominator = factorial(sum(sizes)) * prod(
        factorial(value) for row in table for value in row
    )
    return F(numerator, denominator)


def score_mass(tables, discrepancy):
    mass = defaultdict(F)
    for table, weight in tables.items():
        mass[discrepancy(table)] += weight
    return mass


def upper_tail(mass, observed):
    return sum(weight for score, weight in mass.items() if score >= observed)


def randomized_rejection(mass, statistic, alpha):
    higher = sum(weight for score, weight in mass.items() if score > statistic)
    return max(F(0), min(F(1), (alpha - higher) / mass[statistic]))


def hypergeometric_tail(left_size, right_size, pooled, observed_right):
    return F(
        sum(
            comb(right_size, right) * comb(left_size, pooled - right)
            for right in range(max(observed_right, pooled - left_size, 0),
                               min(right_size, pooled) + 1)
        ),
        comb(left_size + right_size, pooled),
    )


def verify_reference():
    tables_checked = 0
    variances_checked = 0
    alpha_checked = 0
    for sizes in [(2, 2), (1, 2, 2), (3, 2), (3, 3)]:
        alphabet = (0, 1, 2)
        n = sum(sizes)
        coefficient = tuple(F(2 * k - 1, k + 1) for k in range(len(sizes)))
        for pool in set(tuple(sorted(x)) for x in product(alphabet, repeat=n)):
            allocations = set(permutations(pool))
            counts = Counter(partition_table(y, sizes, alphabet) for y in allocations)
            law = {table: allocation_mass(table) for table in counts}
            assert sum(law.values()) == 1
            assert all(weight == F(counts[t], len(allocations)) for t, weight in law.items())
            tables_checked += len(law)
            for scores in [(F(-2), F(3, 4), F(5, 3)), (F(0), F(1), F(0))]:
                def discrepancy(table):
                    return sum(
                        a * sum(s * count for s, count in zip(scores, row))
                        for a, row in zip(coefficient, table)
                    )

                mass = score_mass(law, discrepancy)
                mean = sum(stat * weight for stat, weight in mass.items())
                variance = sum((stat - mean) ** 2 * weight for stat, weight in mass.items())
                mean_a = sum(size * a for size, a in zip(sizes, coefficient)) / n
                mean_s = sum(scores[x] for x in pool) / n
                exact = (
                    sum(size * (a - mean_a) ** 2 for size, a in zip(sizes, coefficient))
                    * sum((scores[x] - mean_s) ** 2 for x in pool)
                    / (n - 1)
                )
                assert variance == exact
                variances_checked += 1
                for alpha in (F(0), F(1, 20), F(2, 5), F(1)):
                    size = sum(
                        weight * randomized_rejection(mass, statistic, alpha)
                        for statistic, weight in mass.items()
                    )
                    assert size == alpha
                    assert sum(w for d, w in mass.items() if upper_tail(mass, d) <= alpha) <= alpha
                    alpha_checked += 1
    return tables_checked, variances_checked, alpha_checked


def f81_pair(pi, first, second, speed):
    """Fidelity (1-speed)/2 on the path, giving valid F81 for speed near zero."""
    fidelity = (1 - speed) / 2
    return pi[first] * (fidelity * (first == second) + (1 - fidelity) * pi[second])


def verify_scores():
    pool = ((0, 0), (0, 0), (0, 1), (1, 1), (1, 2), (2, 2))
    prior = [(F(1, 3), (F(1, 2), F(1, 3), F(1, 6))),
             (F(2, 3), (F(1, 6), F(1, 3), F(1, 2)))]
    coefficient = (F(-2), F(-2), F(1), F(1), F(1), F(1))
    allocations = sorted(set(permutations(pool)))
    null_weights = [weight * prod(f81_pair(pi, *x, F(0)) for x in pool)
                    for weight, pi in prior]
    sites = {}
    for x in set(pool):
        scores = [(f81_pair(pi, *x, F(1)) - f81_pair(pi, *x, F(0)))
                  / f81_pair(pi, *x, F(0)) for _, pi in prior]
        sites[x] = sum(w * s for w, s in zip(null_weights, scores)) / sum(null_weights)
    observed = [sum(a * sites[x] for a, x in zip(coefficient, y)) for y in allocations]
    assert sites[(0, 0)] != sites[(2, 2)]
    mean_observed = sum(observed) / len(observed)

    # Recover A(0) and A'(0) from products at n+1 rational h values.
    # The Lagrange derivative is independent of the analytic product rule.
    nodes = [F(i, 24) for i in range(len(pool) + 1)]
    l0 = -sum(1 / root for root in nodes[1:])
    derivative = [l0] + [
        prod(-root for k, root in enumerate(nodes) if k not in (0, j))
        / prod(node - root for k, root in enumerate(nodes) if k != j)
        for j, node in enumerate(nodes[1:], 1)
    ]
    numerators = []
    derivatives = []
    for y in allocations:
        values = [
            sum(weight * prod(f81_pair(pi, *x, a * h) for a, x in zip(coefficient, y))
                for weight, pi in prior)
            for h in nodes
        ]
        numerators.append(values[0])
        derivatives.append(sum(weight * value for weight, value in zip(derivative, values)))
    for s, a0, a1 in zip(observed, numerators, derivatives):
        assert a1 / a0 - sum(derivatives) / sum(numerators) == s - mean_observed
    return len(allocations)


def two_group_omnibus_power(size, p, q, alpha):
    n = 2 * size
    tail = {}
    for pooled in range(n + 1):
        mass = defaultdict(F)
        for left in range(max(0, pooled - size), min(size, pooled) + 1):
            right = pooled - left
            mass[abs(left - right)] += F(comb(size, left) * comb(size, right), comb(n, pooled))
        for observed in mass:
            tail[pooled, observed] = upper_tail(mass, observed)

    def binomial(count, probability):
        return comb(size, count) * probability**count * (1 - probability)**(size - count)

    return sum(
        binomial(left, p) * binomial(right, q)
        for left, right in product(range(size + 1), repeat=2)
        if tail[left + right, abs(left - right)] <= alpha
    )


def main():
    reference = verify_reference()
    derivatives = verify_scores()
    assert hypergeometric_tail(8, 8, 9, 7) == F(29, 1430)
    sizes = (8, 24, 64, 128)
    powers = [two_group_omnibus_power(m, F(1, 4), F(1, 2), F(1, 20)) for m in sizes]
    null_sizes = [two_group_omnibus_power(m, F(1, 4), F(1, 4), F(1, 20)) for m in sizes]
    assert all(0 <= size <= F(1, 20) for size in null_sizes)
    assert all(left < right for left, right in zip(powers, powers[1:]))
    assert powers[-1] > F(49, 50)
    print(f"Tables, variances, conditional levels: {reference}")
    print(f"Independent rational derivative checks: {derivatives}")
    print("One-sided JC69 reference tail: 29/1430")
    for m, power, size in zip(sizes, powers, null_sizes):
        print(f"{m:3d} sites per group: power {float(power):.6f}, null size {float(size):.6f}")


if __name__ == "__main__":
    main()
