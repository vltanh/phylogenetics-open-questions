#!/usr/bin/env python3
"""Check the binomial expansion against direct circular-reversal histories."""
from argparse import ArgumentParser
from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


def identity(n):
    return tuple(range(1, n + 1))


def cut_pairs(n):
    return combinations(range(n), 2)


def reverse(order, i, j):
    # The first, positive anchor gene is outside the selected interval.
    return order[:i + 1] + tuple(-g for g in reversed(order[i + 1:j + 1])) + order[j + 1:]


@cache
def reversal_distances(n):
    initial = identity(n)
    distance = {initial: 0}
    queue = deque([initial])
    while queue:
        source = queue.popleft()
        for a, b in cut_pairs(n):
            target = reverse(source, a, b)
            if target not in distance:
                distance[target] = distance[source] + 1
                queue.append(target)
    return distance


@cache
def deficit_histogram(n, k):
    if n < 2:
        return Counter()
    distance = reversal_distances(n)
    counts = Counter({identity(n): 1})
    for _ in range(k):
        updated = Counter()
        for order, multiplicity in counts.items():
            for a, b in cut_pairs(n):
                updated[reverse(order, a, b)] += multiplicity
        counts = updated
    histogram = Counter()
    for order, multiplicity in counts.items():
        histogram[k - distance[order]] += multiplicity
    assert sum(histogram.values()) == comb(n, 2)**k
    return histogram


def coefficient(n, k, j=None):
    def total(s):
        histogram = deficit_histogram(s, k)
        if j is None:
            return sum(deficit * multiplicity for deficit, multiplicity in histogram.items())
        return histogram[j]
    return sum((-1)**(n - s) * comb(n, s) * total(s) for s in range(n + 1))


def expected_distance(n, k):
    if n < 2 or k < 0:
        raise ValueError("Require at least two genes and a nonnegative step count.")
    if k < 2:
        return Fraction(k)
    numerator = sum(comb(n, s) * coefficient(s, k)
                    for s in range(2, min(n, 2*k - 2) + 1))
    return k - Fraction(numerator, comb(n, 2)**k)


def adjacent(g, h):
    right = (abs(g), int(g > 0))
    left = (abs(h), int(h < 0))
    return frozenset((right, left))


def hit_histogram(n, k):
    """Exhaust histories on small circles with a physical adjacency hit set."""
    initial = identity(n)
    original = {adjacent(initial[i], initial[(i + 1) % n]) for i in range(n)}
    distance = reversal_distances(n)
    totals = Counter()

    def visit(order, hits, depth):
        if depth == k:
            totals[len(hits), k - distance[order]] += 1
            return
        gaps = [adjacent(order[i], order[(i + 1) % n]) for i in range(n)]
        for a, b in cut_pairs(n):
            updated = hits | (original & {gaps[a], gaps[b]})
            visit(reverse(order, a, b), updated, depth + 1)

    visit(initial, frozenset(), 0)
    return totals


def run_checks():
    rows = {
        2: (2,),
        3: (2, 36, 32),
        4: (4, 192, 1596, 2130, 924),
    }
    for k, row in rows.items():
        assert tuple(coefficient(s, k) for s in range(2, 2*k - 1)) == row
        for n in range(2, 7):
            hist = deficit_histogram(n, k)
            assert expected_distance(n, k) == Fraction(sum((k-j) * m for j, m in hist.items()),
                                                       comb(n, 2)**k)
            for j in range(1, k + 1):
                assert hist[j] == sum(comb(n, s) * coefficient(s, k, j)
                                      for s in range(2, min(n, 2*k - 2) + 1))
            if 2*(k - 1) < n - 1:
                observed = Fraction(sum(j * m for j, m in hist.items()), comb(n, 2)**k)
                upper = 2 * sum(Fraction(t, comb(n, 2)) / (1 - Fraction(2*t, n - 1))
                                for t in range(k))
                assert observed <= upper
        for n in range(2, 6):
            hits = hit_histogram(n, k)
            for s in range(2, n + 1):
                for j in range(1, k + 1):
                    assert hits[s, j] == comb(n, s) * coefficient(s, k, j)
    print("Verified the two-, three- and four-step coefficients and all positive deficit counts.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--genes", type=int)
    parser.add_argument("--steps", type=int)
    args = parser.parse_args()
    if args.genes is None and args.steps is None:
        run_checks()
    elif args.genes is None or args.steps is None:
        parser.error("Pass both --genes and --steps to evaluate the exact mean.")
    else:
        print(expected_distance(args.genes, args.steps))
