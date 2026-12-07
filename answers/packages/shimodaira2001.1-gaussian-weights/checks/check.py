"""Deterministic Gaussian quadrature and minimax checks using the standard library."""
import json
from math import erfc, inf, isfinite, prod, sqrt
from random import Random
from statistics import NormalDist


def phi(x):
    return erfc(-x / sqrt(2)) / 2


def crossing_bracket(f, target, lo, hi, iterations):
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if f(mid) < target:
            lo = mid
        else:
            hi = mid
    return lo, hi


def inverse_bisect(f, target, lo, hi, iterations=48):
    left, right = crossing_bracket(f, target, lo, hi, iterations)
    return (left + right) / 2


def minimax_cutoffs(p, shifts):
    """Approximate the calibrated cutoffs in the independent design experiment."""
    shifts = tuple(shifts)
    if not 0.5 < p < 1 or not shifts or any(not isfinite(h) or h <= 0 for h in shifts):
        raise ValueError("Supply a coverage in (0.5, 1) and positive finite design shifts")
    if all(h == shifts[0] for h in shifts):
        common = p ** (1 / len(shifts))
        if common == 1:
            raise ArithmeticError("The common cutoff exceeds the numerical resolution")
        return (NormalDist().inv_cdf(common),) * len(shifts)

    def cuts(eta):
        return tuple(inverse_bisect(lambda t: phi(t - d) / phi(t), eta, -12, d + 12)
                     for d in shifts)

    eta = inverse_bisect(lambda t: prod(map(phi, cuts(t))), p, 0, 1)
    thresholds = cuts(eta)
    ratios = [phi(t - h) / phi(t) for t, h in zip(thresholds, shifts)]
    if abs(prod(map(phi, thresholds)) - p) > 2e-10 or max(ratios) - min(ratios) > 2e-10:
        raise ArithmeticError("The numerical cutoffs do not resolve the design equation")
    return thresholds


def retention(shifts, thresholds, channel):
    null = prod(map(phi, thresholds))
    return null * phi(thresholds[channel] - shifts[channel]) / phi(thresholds[channel])


def check_minimax():
    rng = Random(161752)
    random_comparisons = 0
    for _ in range(48):
        d = rng.randrange(2, 7)
        p = rng.uniform(0.81, 0.99)
        gaps = tuple(rng.uniform(0.1, 5.0) for _ in range(d))
        t = minimax_cutoffs(p, gaps)
        assert abs(prod(map(phi, t)) - p) < 2e-11
        r = [retention(gaps, t, k) for k in range(d)]
        assert max(r) - min(r) < 2e-11
        for _ in range(80):
            shares = [rng.uniform(0.01, 1) for _ in range(d)]
            alt = [NormalDist().inv_cdf(p ** (s / sum(shares))) for s in shares]
            assert max(retention(gaps, alt, k) for k in range(d)) >= max(r) - 2e-11
            random_comparisons += 1

    row_p = 0.95
    sds = (1, 2, 4)
    shifts = tuple(2 / s for s in sds)
    k = NormalDist().inv_cdf(row_p ** (1 / len(sds)))
    ms = tuple(k for _ in sds)
    c = inverse_bisect(lambda x: prod(phi(x / s) for s in sds), row_p, 0, 30)
    mc = tuple(c / s for s in sds)
    opt = minimax_cutoffs(row_p, shifts)
    results = {}
    for label, cuts in [('MC', mc), ('MS', ms), ('minimax', opt)]:
        results[label] = {'standardized_cutoffs': cuts,
                          'worst_false_retention': max(retention(shifts, cuts, j) for j in range(3))}
    assert results['minimax']['worst_false_retention'] < min(
        results['MS']['worst_false_retention'], results['MC']['worst_false_retention'])
    return random_comparisons, results


class Triple:
    """Three independent scores with variances (0, 1, s^2).

    Under exact arithmetic the left/right CDF mesh gives bounds of width at
    most 1/bins. The ordinary floating-point evaluation here is a replay.
    """

    def __init__(self, s, bins=4096):
        self.sds = (0, 1, s)
        self.nodes = [-inf] + [NormalDist().inv_cdf(i / bins) for i in range(1, bins)] + [inf]
        self.bins = bins

    def enclosure(self, tested, mu, cuts):
        ids = [j for j in range(3) if j != tested]
        sd = self.sds[tested]
        if sd == 0:
            total = prod(phi((mu[tested] + cuts[j] - mu[j]) / self.sds[j]) for j in ids)
            return total, total

        def integrand(z):
            y = mu[tested] + sd * z
            return prod(phi((y + cuts[j] - mu[j]) / self.sds[j]) if self.sds[j]
                        else float(y + cuts[j] >= mu[j]) for j in ids)

        interior = sum(integrand(z) for z in self.nodes[1:-1])
        return interior / self.bins, (interior + 1) / self.bins

    def threshold_bands(self, p, method):
        result = []
        for i in range(3):
            base = [1 if method == 'MC' else sqrt(self.sds[i]**2 + v**2) for v in self.sds]

            def cuts(c):
                return [c * b for b in base]

            def f(c, end):
                return self.enclosure(i, (0, 0, 0), cuts(c))[end]

            # An upper probability bound crossing p gives a lower cutoff,
            # and a lower probability bound crossing p gives an upper cutoff.
            lo, _ = crossing_bracket(lambda c: f(c, 1), p, 0, 8 * max(self.sds), 28)
            _, hi = crossing_bracket(lambda c: f(c, 0), p, 0, 8 * max(self.sds), 28)
            result.append((cuts(lo), cuts(hi)))
        return result

    def expected_size_band(self, mu, bands):
        lower, upper = [], []
        for i, (lo, hi) in enumerate(bands):
            lower.append(self.enclosure(i, mu, lo)[0])
            upper.append(self.enclosure(i, mu, hi)[1])
        return sum(lower), sum(upper)


def check_reverse():
    triple = Triple(40)
    bands = {method: triple.threshold_bands(0.95, method) for method in ('MC', 'MS')}
    result = {str(mu): {method: triple.expected_size_band(mu, b)
                        for method, b in bands.items()}
              for mu in ((0, 1, 0), (0, 0, 40))}
    assert result['(0, 1, 0)']['MC'][0] > result['(0, 1, 0)']['MS'][1]
    assert result['(0, 0, 40)']['MC'][1] < result['(0, 0, 40)']['MS'][0]
    return result


def main():
    comparisons, row = check_minimax()
    result = {
        'random_calibrated_cutoff_comparisons': comparisons,
        'independent_three_contrast_example': row,
        'three_candidate_expected_size_brackets_s_40': check_reverse(),
    }
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
