"""Exact enumeration, mixture separation and synthetic posterior checks."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from discordance import (ONE, ZERO, anomalous_histogram, intersection,
                         minimum_discordance, mixture, pairwise_test, posterior,
                         species_triple, truncation_error, tv)


def literal(clean, eps, alpha, rows, wanted=None):
    """Enumerate clean/anomalous flag and latent topology at every locus."""
    result = Counter()
    n = len(rows)
    support = tuple(product((0, 1), range(len(clean))))
    for history in product(support, repeat=n):
        if wanted is not None and not history[wanted][0]:
            continue
        mass = ONE
        counts = [0] * len(clean)
        for i, (flag, g) in enumerate(history):
            if flag:
                predictive = Fraction(alpha[g] + counts[g], sum(alpha) + sum(counts))
                mass *= rows[i][g] * eps * predictive
                counts[g] += 1
            else:
                mass *= rows[i][g] * (1 - eps) * clean[g]
        result[sum(counts)] += mass
    return dict(result)


def probability_vector(rng, width):
    weights = [rng.randrange(1, 9) for _ in range(width)]
    return tuple(Fraction(x, sum(weights)) for x in weights)


def compare_exact():
    rng = Random(200701)
    marked = truncated = 0
    for _ in range(72):
        k = rng.randrange(2, 5)
        n = rng.randrange(1, 5)
        p = probability_vector(rng, k)
        alpha = [rng.randrange(1, 5) for _ in p]
        eps = Fraction(rng.randrange(0, 5), 10)
        rows = tuple(tuple(Fraction(rng.randrange(1, 7), 7) for _ in p)
                     for _ in range(n))
        direct = literal(p, eps, alpha, rows)
        law = anomalous_histogram(p, eps, alpha, rows)
        assert Counter(law) == Counter(direct)
        for i in range(n):
            actual = anomalous_histogram(p, eps, alpha, rows, force_anomalous={i})
            assert Counter(actual) == Counter(literal(p, eps, alpha, rows, i))
            marked += 1
        for cap in range(n + 1):
            reduced = anomalous_histogram(p, eps, alpha, rows, cap)
            assert Counter(reduced) == Counter({k: v for k, v in direct.items() if k <= cap})
            assert 0 <= sum(direct.values()) - sum(reduced.values()) <= truncation_error(eps, rows, cap)
            truncated += 1
    print(f"72 exhaustive posterior coefficient checks, {marked} locus flags and {truncated} truncation bounds")


def check_separation():
    rng = Random(6810)
    for _ in range(200):
        k = rng.randrange(2, 8)
        p = probability_vector(rng, k)
        q = probability_vector(rng, k)
        h = probability_vector(rng, k)
        dist = tv(p, q)
        threshold = dist / (1 + dist)
        eps = Fraction(rng.randrange(0, 9), 10)
        assert (intersection(p, q, eps) is not None) == (eps >= threshold)
        for e in (threshold, eps):
            point = intersection(p, q, e)
            if point is not None:
                assert sum(point) == ONE
                assert min(point) >= ZERO
                assert minimum_discordance(p, point) <= e
                assert minimum_discordance(q, point) <= e
        r = mixture(p, h, eps)
        minimal = minimum_discordance(p, r)
        if minimal:
            recovered = tuple((b - (1 - minimal) * a) / minimal for a, b in zip(p, r))
            assert sum(recovered) == ONE and min(recovered) >= ZERO
            assert mixture(p, recovered, minimal) == r
    print("200 sharp finite contamination intersections and recovery checks")


def demos():
    a, b, c = [species_triple(i, Fraction(1, 2)) for i in range(3)]
    eps = Fraction(1, 3)
    r = (Fraction(4, 9), Fraction(4, 9), Fraction(1, 9))
    assert intersection(a, b, eps) == r
    assert mixture(a, (0, 1, 0), eps) == mixture(b, (1, 0, 0), eps) == r
    assert pairwise_test(a, b, Fraction(1, 5), [0] * 8 + [1] * 4)
    assert pairwise_test(a, b, Fraction(2, 5), [0] * 8 + [1] * 4) is None

    rows = [(Fraction(9, 10), Fraction(1, 10), Fraction(1, 10))] * 7
    rows += [(Fraction(1, 10), Fraction(9, 10), Fraction(1, 10))] * 3
    rows += [(Fraction(1, 10), Fraction(1, 5), Fraction(9, 10))]
    rates = [(ZERO, Fraction(1, 3)), (Fraction(1, 10), Fraction(1, 3)),
             (Fraction(1, 5), Fraction(1, 3))]
    trees, counts, flags = posterior((a, b, c), ((Fraction(1, 3),) * 3),
                                    rates, (1, 1, 1), rows)
    assert sum(trees) == sum(counts.values()) == ONE
    assert sum(flags) == sum(n * p for n, p in counts.items())
    assert trees[0] > max(trees[1:])
    print("posterior species probabilities:", [round(float(p), 6) for p in trees])
    print("posterior non-ILS fraction:", round(float(sum(flags) / len(rows)), 6))


if __name__ == "__main__":
    compare_exact()
    check_separation()
    demos()
