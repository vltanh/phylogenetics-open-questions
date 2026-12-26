"""Exact finite checks for Fitch costs, feedback, and held-out quartet evidence."""

from fractions import Fraction
from itertools import product
from math import comb, prod


SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PATTERNS = tuple(product(range(2), repeat=4))
REPRESENTATIVES = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))


def classify(pattern):
    zero = frozenset(i for i, state in enumerate(pattern) if not state)
    for s, (left, right) in enumerate(SPLITS):
        if zero in (frozenset(left), frozenset(right)):
            return s
    return None


def fitch(split, pattern):
    left, right = SPLITS[split]
    return min(
        sum(pattern[i] != a for i in left)
        + sum(pattern[j] != b for j in right)
        + (a != b)
        for a, b in product(range(2), repeat=2)
    )


def reweighted_length(counts, current, candidate, fits, conflicts):
    return sum(
        n * (fits if index == current else conflicts) * fitch(candidate, pattern)
        for index, (n, pattern) in enumerate(zip(counts, REPRESENTATIVES))
    )


def check_weighting():
    for x in PATTERNS:
        label = classify(x)
        for s in range(3):
            if label is None:
                expected = 0 if len(set(x)) == 1 else 1
            else:
                expected = 1 if s == label else 2
            assert fitch(s, x) == expected
    cases = 0
    for counts in product(range(6), repeat=3):
        costs = lambda current, candidate, a, b: reweighted_length(
            counts, current, candidate, a, b
        )
        for a in range(4):
            for b in range(a + 1):
                for current in range(3):
                    values = tuple(costs(current, s, a, b) for s in range(3))
                    winners = [s for s, value in enumerate(values) if value == min(values)]
                    for s in range(3):
                        if s != current:
                            assert values[s] - values[current] == a * counts[current] - b * counts[s]
                    retain = all(
                        a * counts[current] >= b * counts[s] for s in range(3) if s != current
                    )
                    assert retain == (current in winners)
                    if not retain:
                        for s in winners:
                            assert counts[s] == max(counts)
                            assert costs(s, s, a, b) == min(costs(s, r, a, b) for r in range(3))
                    cases += 1
    print(f"48 Fitch costs and {cases} reweighting cases passed")


def fair_tail(m, k):
    return Fraction(sum(comb(m, j) for j in range(k, m + 1)), 2**m)


def certifies(counts, target, alpha):
    return all(
        fair_tail(counts[target] + counts[s], counts[target]) <= alpha
        for s in range(3) if s != target
    )


def count_vectors(total):
    for a in range(total + 1):
        for b in range(total - a + 1):
            for c in range(total - a - b + 1):
                yield (a, b, c, total - a - b - c)


def multinomial_mass(counts, probabilities):
    remaining = sum(counts)
    factors = []
    for count, probability in zip(counts, probabilities):
        factors.append(comb(remaining, count) * probability**count)
        remaining -= count
    return prod(factors)


def check_heldout():
    cases = 0
    for n in range(9):
        for grid in count_vectors(5):
            probabilities = tuple(Fraction(k, 5) for k in grid)
            masses = [(counts, multinomial_mass(counts, probabilities)) for counts in count_vectors(n)]
            assert sum(mass for _, mass in masses) == 1
            for target in range(3):
                if any(probabilities[target] <= probabilities[s] for s in range(3) if s != target):
                    for alpha in (Fraction(1, 20), Fraction(1, 8), Fraction(1, 4), Fraction(3, 4)):
                        error = sum(mass for counts, mass in masses if certifies(counts, target, alpha))
                        assert error <= alpha
                        cases += 1
    assert certifies((8, 0, 0, 0), 0, Fraction(1, 20))
    print(f"{cases} exact null-level tests passed")


def check_model():
    grid = [Fraction(k, 12) for k in range(7)]
    cases = 0
    for true_split, q, u in product(range(3), grid, grid):
        left, _ = SPLITS[true_split]
        masses = [Fraction(0)] * 3
        for root, mid, terminal_flips in product(range(2), range(2), PATTERNS):
            observed = tuple(
                root ^ (mid if i not in left else 0) ^ flip for i, flip in enumerate(terminal_flips)
            )
            mass = Fraction(1, 2) * (u if mid else 1 - u)
            mass *= prod(q if flip else 1 - q for flip in terminal_flips)
            label = classify(observed)
            if label is not None:
                masses[label] += mass
        for s in range(3):
            if s != true_split:
                assert masses[true_split] - masses[s] == u * (1 - 2*q)**2
                cases += 1
    print(f"{cases} exact two-state split contrasts passed")


if __name__ == "__main__":
    check_weighting()
    check_heldout()
    check_model()
