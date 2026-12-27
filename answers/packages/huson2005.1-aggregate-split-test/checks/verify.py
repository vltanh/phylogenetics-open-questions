"""Cross-check the polynomial statistic, exact finite null examples, and mixture."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from math import comb, erfc, exp, isclose, sqrt
from pathlib import Path
from random import Random

from statistic import (confidence_contains, confidence_cutoffs, critical_value, diagonals,
                       illustrative_bounds, intervals, mixture_tail, optimum, simulated_pvalue,
                       statistic)
from sites import circular_intervals, coefficients, hamming, pair_loads, panel_test, quartet_gap


def crossing(e, f):
    i, j = e
    k, l = f
    return i < k < j < l or k < i < l < j


def brute_supports(n):
    return [s for s in combinations(diagonals(n), n - 3)
            if not any(crossing(e, f) for e, f in combinations(s, 2))]


def check_dp():
    rng = Random(143)
    checked = 0
    sizes = {}
    for n in range(4, 9):
        family = brute_supports(n)
        sizes[n] = len(family)
        assert len(family) == comb(2 * n - 4, n - 2) // (n - 1)
        for _ in range(18):
            weights = {e: Fraction(rng.randrange(-2, 10), 3) for e in diagonals(n)}
            brute = {s: sum(weights[e] for e in s) for s in family}
            for maximize, extremum in ((False, min), (True, max)):
                value, support = optimum(n, weights, maximize=maximize)
                assert value == brute[support] == extremum(brute.values())
                checked += 1
    return {"extremum_instances": checked, "triangulation_counts": sizes}


def check_discrete_null():
    n = 5
    edges = diagonals(n)
    family = brute_supports(n)
    q = len(edges) - (n - 3)
    star = Counter()
    limiting = [Counter() for _ in family]
    for vector in product((-1, 1), repeat=len(edges)):
        noise = dict(zip(edges, vector, strict=True))
        star[statistic(n, noise)[0]] += 1
        reference = statistic(n, noise, reference_envelope=True)[0]
        for support, histogram in zip(family, limiting, strict=True):
            signal = {edge: z + 3 * (edge in support) for edge, z in noise.items()}
            observed = statistic(n, signal)[0]
            assert observed == sum(noise[e] == 1 for e in edges if e not in support) <= reference
            histogram[observed] += 1
    target = {j: comb(q, j) * 2**(n - 3) for j in range(q + 1)}
    assert all(dict(histogram) == target for histogram in limiting)
    return {"noise_arrays": 2**len(edges), "star_counts": dict(sorted(star.items())),
            "least_favourable_counts": target}


def check_gaussian_mixture():
    for t in (0.1, 0.875, 1.0, 2.0, 5.0, 11.0):
        assert isclose(mixture_tail(1, t), erfc(sqrt(t / 2)) / 2)
        assert isclose(mixture_tail(2, t), erfc(sqrt(t / 2)) / 2 + exp(-t / 2) / 4)
    values = {}
    for q in (1, 3, 28, 136, 465):
        value = critical_value(q, 0.05)
        assert isclose(mixture_tail(q, value), 0.05, abs_tol=1e-13)
        values[q] = round(value, 8)
    return values


def check_clipping():
    values = tuple(Fraction(x, 4) for x in range(-10, 11))
    width = Fraction(3, 4)
    checks = 0
    for y, theta in product(values, (x for x in values if x >= 0)):
        lo, hi = intervals({(0, 2): y}, width)[(0, 2)]
        assert 0 <= lo <= hi
        covered = lo <= theta <= hi
        assert covered == (y <= width if theta == 0 else abs(y - theta) <= width)
        checks += 1
    return checks


def check_crossings():
    for n in range(4, 15):
        edges = diagonals(n)
        assert len(edges) == n * (n - 3) // 2
        pairs = 0
        for e, f in combinations(edges, 2):
            cells = {(e[0] <= k < e[1], f[0] <= k < f[1]) for k in range(n)}
            assert crossing(e, f) == (len(cells) == 4)
            pairs += crossing(e, f)
        assert pairs == comb(n, 4)
    for n in range(4, 8):
        for support in brute_supports(n):
            assert all(e in support or any(crossing(e, f) for f in support)
                       for e in diagonals(n))


def check_membership():
    rng = Random(7771)
    for n in range(4, 8):
        edges, family = diagonals(n), brute_supports(n)
        for _ in range(90):
            weights = {e: Fraction(rng.randrange(-8, 8), 11) for e in edges}
            marked = set(rng.sample(edges, rng.randint(0, 2)))
            removed = set(rng.sample(edges, rng.randint(0, 2)))
            feasible = [s for s in family if marked <= set(s) and not removed.intersection(s)]
            for maximize in (True, False):
                actual = optimum(n, weights, maximize=maximize, required=marked, forbidden=removed)
                if not feasible:
                    assert actual is None
                    continue
                best = max if maximize else min
                assert actual[1] in feasible
                assert actual[0] == best(sum(weights[e] for e in s) for s in feasible)
            scores = {e: Fraction(rng.randrange(-1, 5), 3) for e in edges}
            c, t = Fraction(rng.randrange(1, 5), 3), Fraction(rng.randrange(6))
            bands = intervals(scores, c)
            candidate = {e: Fraction(rng.randrange(1, 4), 3) for e in marked}
            possible = any(
                set(candidate) <= set(s)
                and all(bands[e][0] <= candidate.get(e, 0) <= bands[e][1] for e in s)
                and sum(max(0, scores[e])**2 for e in edges if e not in s) <= t
                for s in family
            )
            assert confidence_contains(n, scores, t, c, candidate) == possible
            value, support = statistic(n, scores)
            witness = {e: bands[e][0] for e in support}
            assert confidence_contains(n, scores, t, c, witness) == (value <= t)
    t, c = confidence_cutoffs(6, 0.01, 0.04)
    assert isclose(mixture_tail(6, t), 0.01, abs_tol=1e-12)
    assert isclose((1 - erfc(c / sqrt(2)))**3, 0.96)


def check_simulator():
    edges = diagonals(5)
    atoms = [dict(zip(edges, x, strict=True)) for x in
             [(-1, 0, 1, 2, 0), (2, -1, 0, 1, 1), (2, -1, 0, 1, 1), (1, 0, 0, 0, 1)]]
    for support in brute_supports(5):
        for fast in (False, True):
            pvalues = []
            for z, x, y, w in product(atoms, repeat=4):
                observed = {e: z[e] + 5*(e in support) for e in edges}
                pvalues.append(simulated_pvalue(5, observed, [x, y, w], fast=fast))
            for k in range(5):
                assert 4 * sum(p <= k / 4 for p in pvalues) <= k * len(pvalues)


def check_sites():
    for n in range(4, 7):
        for i, j in combinations(range(n), 2):
            labels = [int(i <= k < j) for k in range(n)]
            for order in permutations(range(n)):
                reordered = [None] * n
                for k, z in zip(order, labels, strict=True):
                    reordered[k] = z
                matrix, _ = hamming([reordered])
                actual = coefficients(matrix, order)
                assert actual[i, j] == 1 and all(v == 0 for e, v in actual.items() if e != (i, j))
        for family in brute_supports(n):
            columns = [[int(i <= k < j) for k in range(n)] for i, j in family]
            matrix, _ = hamming(columns)
            assert all(quartet_gap(matrix, q) == 0 for q in combinations(range(n), 4))

    # The distances in the binary mixture depend only on pattern frequencies.
    for L in (2, 16, 40):
        for total in range(L + 1):
            sites = [[0, 1, 0, 1]] * total + [[0, 1, 1, 0]] * (L - total)
            matrix, _ = hamming(sites)
            assert quartet_gap(matrix, (0, 1, 2, 3)) == 2 * Fraction(min(total, L - total), L)

    # Ordered gaps use the matrix on mismatch coordinates, with duplicate taxa across panels.
    length = 512
    matrix, _ = hamming([[0, 1, 0, 1]*2, [0, 1, 1, 0]*2] * (length // 2))
    panel = [(0, 1, 2, 3), (4, 5, 6, 7)]
    prior = pair_loads(panel, [1, 1])
    score, threshold, reject = panel_test(matrix, length, .05, panel, [1, 1], prior)
    assert score == 1 and threshold < 0.37 and reject
    for panel_weights in ([1, 0], [0, 1], [2, 1]):
        assert panel_test(matrix, length, .05, panel, panel_weights, prior, capacity=2)[2]
        try:
            panel_test(matrix, length, .05, panel, panel_weights, prior)
        except ValueError:
            pass
        else:
            raise AssertionError("capacity violation was accepted")
    aggregate, pair = illustrative_bounds(1024, .1, .05)
    assert aggregate > .992 and pair < .0017
    fitted, L = hamming([[0, 1, 0, 1], [0, 1, 1, 0]] * 256)
    order = [0, 2, 1, 3]
    bands = circular_intervals(fitted, order, L, .05)
    for e, x in coefficients(fitted, order).items():
        assert x == (Fraction(1, 2) if e in diagonals(4) else 0)
        assert bands[e][0] <= x <= bands[e][1]


if __name__ == "__main__":
    check_crossings()
    check_membership()
    check_simulator()
    check_sites()
    assert mixture_tail(0, 0) == 0 and mixture_tail(0, -1) == 1
    result = json.dumps({"polygon": check_dp(), "finite_null": check_discrete_null(),
                         "gaussian_0.95_quantiles": check_gaussian_mixture(),
                         "clipped_interval_checks": check_clipping()}, indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    assert path.read_text() == result
    print("Verified polygon optima, tree membership, null ranks, Gaussian bounds and site contrasts.")
