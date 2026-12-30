"""Independent finite checks using direct conditioning on an independent score."""

import json
from math import exp, pi, prod, sqrt
from pathlib import Path
from statistics import NormalDist

from check import minimax_cutoffs


NORMAL = NormalDist()


def conditioned_retention(row, means, scales, cuts):
    rivals = [j for j in range(3) if j != row]
    if scales[row] == 0:
        return prod(NORMAL.cdf((means[row] + cuts[j] - means[j]) / scales[j]) for j in rivals)

    fixed, random = rivals
    if fixed != 0:
        fixed, random = random, fixed
    left = max(-9, (means[fixed] - cuts[fixed] - means[row]) / scales[row])
    if left >= 9:
        return 0.

    def integrand(z):
        y = means[row] + scales[row] * z
        return exp(-z * z / 2) / sqrt(2 * pi) * NORMAL.cdf(
            (y + cuts[random] - means[random]) / scales[random])

    slices = 1024
    step = (9 - left) / slices
    total = integrand(left) + integrand(9)
    total += sum((4 if k % 2 else 2) * integrand(left + k * step) for k in range(1, slices))
    return total * step / 3


def calibrate(row, scales, method, target):
    bases = [1. if method == "MC" else sqrt(scales[row] ** 2 + s ** 2) for s in scales]
    left, right = 0., 10. * max(scales)
    for _ in range(43):
        mid = (left + right) / 2
        cuts = tuple(mid * s for s in bases)
        if conditioned_retention(row, (0, 0, 0), scales, cuts) < target:
            left = mid
        else:
            right = mid
    return tuple((left + right) / 2 * s for s in bases)


def main():
    scales = (0., 1., 40.)
    table = json.loads(Path(__file__).with_name("results.json").read_text())
    for method in ("MC", "MS"):
        calibrated = [calibrate(row, scales, method, .95) for row in range(3)]
        for means in ((0, 1, 0), (0, 0, 40)):
            value = sum(conditioned_retention(row, means, scales, cuts)
                        for row, cuts in enumerate(calibrated))
            low, high = table["three_candidate_expected_size_brackets_s_40"][str(means)][method]
            assert low < value < high

    p = .95
    for shifts in ((1.,), (1., 1., 1.), (1., .5, .25)):
        t = minimax_cutoffs(p, shifts)
        assert abs(prod(NORMAL.cdf(x) for x in t) - p) < 2e-11
        values = [prod(NORMAL.cdf(x - (hi if i == j else 0.))
                       for j, x in enumerate(t)) for i, hi in enumerate(shifts)]
        assert max(values) - min(values) < 2e-11


if __name__ == "__main__":
    main()
