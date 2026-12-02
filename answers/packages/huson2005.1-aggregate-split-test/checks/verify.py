"""Cross-check the polynomial statistic, exact finite null examples, and mixture."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, erfc, exp, isclose, sqrt
from pathlib import Path
from random import Random

from statistic import critical_value, diagonals, intervals, mixture_tail, optimum, statistic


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


if __name__ == "__main__":
    result = json.dumps({"polygon": check_dp(), "finite_null": check_discrete_null(),
                         "gaussian_0.95_quantiles": check_gaussian_mixture(),
                         "clipped_interval_checks": check_clipping()}, indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if path.exists():
        assert path.read_text() == result
    else:
        path.write_text(result)
    print("Verified the polygon optima, finite least-favourable law, and Gaussian calibration.")
