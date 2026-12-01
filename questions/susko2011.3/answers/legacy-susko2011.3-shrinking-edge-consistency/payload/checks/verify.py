#!/usr/bin/env python3
"""Independent exact checks. This does not compile or validate Lean."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from random import Random
import json


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for x in range(n + 1):
            for tail in compositions(n - x, k - 1):
                yield (x,) + tail


def kernel(r, x, i, j):
    return (x if i == j else 0) + (1 - x) / r


def quartet(r, edges, topology=0):
    a, b, y, c, d = edges
    pairs = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 2, 1))
    i, j, k, l = pairs[topology]
    pendant = (a, b, c, d)
    answer = {}
    for x in product(range(r), repeat=4):
        answer[x] = sum((F(1, r) * kernel(r, y, u, v)
                         * kernel(r, pendant[i], u, x[i])
                         * kernel(r, pendant[j], u, x[j])
                         * kernel(r, pendant[k], v, x[k])
                         * kernel(r, pendant[l], v, x[l])
                         for u in range(r) for v in range(r)), F(0))
    return answer


def corr(r, p, i, j):
    return (r * sum(v for x, v in p.items() if x[i] == x[j]) - 1) / (r - 1)


def gaps(r, p):
    c = lambda i, j: corr(r, p, i, j)
    return (c(0, 1) * c(2, 3) - c(0, 3) * c(1, 2),
            c(0, 1) * c(2, 3) - c(0, 2) * c(1, 3))


def likelihood(counts, law):
    answer = F(1)
    for n, p in zip(counts, law):
        answer *= p ** n
    return answer


def pearson(counts, p):
    n = sum(counts)
    return sum(((F(c, n) - q) ** 2 / q for c, q in zip(counts, p)), F(0))


def run():
    rng = Random(201103)
    tally = dict(kernel_semigroup=0, quartet_laws=0, likelihood_bound=0,
                 exact_pearson_moments=0, wrong_quartet_separation=0,
                 boundary_support=0, actual_ml_samples=0)
    for r in (2, 3, 4):
        grid = [F(i, 4) for i in range(5)]
        for a, b in product(grid, repeat=2):
            for i, j in product(range(r), repeat=2):
                assert sum(kernel(r, a, i, k) * kernel(r, b, k, j)
                           for k in range(r)) == kernel(r, a * b, i, j)
                tally['kernel_semigroup'] += 1
        for case in range(8):
            edges = tuple(rng.choice(grid) for _ in range(5))
            a, b, y, c, d = edges
            laws = [quartet(r, edges, t) for t in range(3)]
            for p in laws:
                assert sum(p.values()) == 1 and min(p.values()) >= 0
                tally['quartet_laws'] += 1
            expected = {(0, 1): a * b, (2, 3): c * d,
                        (0, 2): a * y * c, (0, 3): a * y * d,
                        (1, 2): b * y * c, (1, 3): b * y * d}
            assert all(corr(r, laws[0], i, j) == v for (i, j), v in expected.items())
            delta = a * b * c * d * (1 - y * y)
            assert gaps(r, laws[0]) == (delta, delta)
            assert gaps(r, laws[1])[0] == 0 and gaps(r, laws[2])[1] == 0
            for t in (1, 2):
                q = quartet(r, tuple(rng.choice(grid) for _ in range(5)), t)
                distance = sum(abs(laws[0][x] - q[x]) for x in q)
                assert delta <= F(4 * r, r - 1) * distance
                tally['wrong_quartet_separation'] += 1

    true_laws = [tuple(F(x, 5) for x in c) for c in compositions(5, 3) if min(c) > 0]
    fit_laws = [tuple(F(x, 5) for x in c) for c in compositions(5, 3)]
    for n in range(1, 7):
        for p in true_laws:
            exact_mean = F(0)
            for counts in compositions(n, 3):
                multiplicity = factorial(n)
                for c in counts:
                    multiplicity //= factorial(c)
                weight = multiplicity * likelihood(counts, p)
                chi = pearson(counts, p)
                exact_mean += weight * chi
                for q in fit_laws:
                    if likelihood(counts, q) >= likelihood(counts, p):
                        assert all(qi > 0 for ci, qi in zip(counts, q) if ci > 0)
                        distance = sum(abs(pi - qi) for pi, qi in zip(p, q))
                        assert distance * distance <= 16 * chi
                        tally['likelihood_bound'] += 1
                        if 0 in q:
                            tally['boundary_support'] += 1
            assert exact_mean == F(2, n)
            tally['exact_pearson_moments'] += 1

    # An actual continuously admissible true law and finite fitted grid. Every grid
    # maximizer is a product-likelihood fit, never a proxy statistic.
    edges = (F(1, 2), F(3, 4), F(3, 4), F(1, 4), F(1, 2))
    pmap = quartet(2, edges)
    p = tuple(pmap.values())
    patterns = tuple(pmap)
    candidates = [(t, tuple(quartet(2, e, t).values()))
                  for t in range(3)
                  for e in product((F(1, 4), F(1, 2), F(3, 4)), repeat=5)]
    candidates.append((0, p))
    for n in (1, 2, 3, 5, 10):
        for _ in range(8):
            counts = [0] * len(patterns)
            for j in rng.choices(range(len(patterns)), weights=list(map(float, p)), k=n):
                counts[j] += 1
            best = max(likelihood(counts, q) for _, q in candidates)
            for t, q in candidates:
                if likelihood(counts, q) == best:
                    distance = sum(abs(pi - qi) for pi, qi in zip(p, q))
                    assert distance * distance <= 16 * pearson(counts, p)
            tally['actual_ml_samples'] += 1
    return {'status': 'passed', 'checks': tally, 'lean_compilation_performed': False,
            'scope': 'exact rational model and finite enumeration; numerical checks are not a proof'}


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
