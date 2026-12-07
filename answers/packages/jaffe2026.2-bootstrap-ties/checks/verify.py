"""Independent root checks and replay of the symmetric exponential calculation."""

from collections import Counter
from fractions import Fraction as F
from math import exp, expm1, isclose, log, pi, sqrt
from pathlib import Path
from random import Random
from statistics import mean
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from bootstrap_ties import (centered_influences, fit_root, paired_bootstrap,
                            signed_folds, usual_bootstrap)


def check_roots(stats):
    rng = Random(260924816)
    for page_count in (3, 4, 7):
        for n in (6, 10, 40, 220):
            for _ in range(40):
                pages = [rng.randrange(page_count) for _ in range(n)]
                radii = [float(rng.expovariate(1)) for _ in range(n)]
                folds = signed_folds(pages, radii, page_count)
                fits = [fit_root(fold) for fold in folds]
                assert -log(n) - 1e-13 <= max(fit.score for fit in fits) <= 0
                for j, (values, fit) in enumerate(zip(folds, fits)):
                    if min(values) < 0 < max(values) and mean(values) < 0:
                        assert fit.root > 0
                        assert abs(mean(expm1(fit.root * x) for x in values)) < 1e-12
                        assert isclose(fit.slope, mean(x * exp(fit.root*x) for x in values),
                                       rel_tol=1e-12, abs_tol=1e-12)
                        eps = min(fit.root/8, 1e-5/max(radii))
                        assert mean(expm1((fit.root-eps)*x) for x in values) < 0
                        assert mean(expm1((fit.root+eps)*x) for x in values) > 0
                        stats["positive_root_brackets"] += 1
                    else:
                        assert fit.root == 0
                        stats["zero_root_conventions"] += 1
                    scaled = tuple(13 * x for x in values)
                    assert isclose(fit_root(scaled).score, fit.score, abs_tol=1e-12)
                    assert all(isclose(mean(row), 0, abs_tol=1e-12)
                               for row in centered_influences(values, fit))
                    assert values == tuple(r if k == j else -r for k, r in zip(pages, radii))
                stats["sample_log_bounds"] += 1


def check_multiplier_pairing(stats):
    pages = [0, 1, 2] * 10
    radii = [1.0] * len(pages)
    fits = [fit_root(row) for row in signed_folds(pages, radii, 3)]
    assert all(isclose(fit.root, log(2)) for fit in fits)
    replicates = 100
    result = paired_bootstrap(pages, radii, 3, replicates, gap=0)
    assert result["active_pages"] == (0, 1, 2)
    rng = Random(0)
    n = len(pages)
    independent = []
    for _ in range(replicates):
        partial = [0.0] * 3
        for k in pages:
            partial[k] += rng.gauss(0.0, 1.0)
        centered_max = max(partial) - mean(partial)
        # Constant-radius tied pages give a contrast difference of exactly 3/2.
        independent.append(1.5 * centered_max / sqrt(n))
    for a, b in zip(result["scaled_log_errors"], independent):
        assert isclose(a, b, abs_tol=1e-12)
        stats["shared_multiplier_checks"] += 1
    assert isclose(result["estimated_bias_coefficient"], mean(independent))
    assert result["corrected_log_rate"] < result["fitted_log_rate"]
    assert usual_bootstrap(signed_folds(pages, radii, 3), 20, Random(0)) <= 0
    zeros = paired_bootstrap([0, 1, 2], [0.0] * 3, 3, 3)
    assert zeros["fitted_log_rate"] == zeros["corrected_log_rate"] == 0
    assert zeros["scaled_log_errors"] == (0.0, 0.0, 0.0)

    clipped = paired_bootstrap([0, 1, 2], [1.0] * 3, 3, 300, seed=13, gap=0)
    raw = clipped["scaled_log_errors"]
    limit = log(4)
    assert any(fold_error > limit for fold_error in raw)
    assert isclose(clipped["estimated_bias_coefficient"],
                   mean(min(limit, max(-limit, value)) for value in raw))
    assert clipped["estimated_bias_coefficient"] < mean(raw)
    stats["individual_clip_checks"] += 1


def check_exponential_bias(stats):
    theta, mean_fold, derivative = F(1, 3), -F(1, 3), F(3, 8)
    assert F(1, 3)/(1-theta) + F(2, 3)/(1+theta) == 1
    assert F(1, 3)/(1-theta)**2 - F(2, 3)/(1+theta)**2 == derivative
    r_times_sinh = ((1-theta)**(-2) - (1+theta)**(-2))/2
    sinh_square = (1/(1-4*theta**2)-1)/2
    c, d = 2*theta, -2*mean_fold/derivative
    xi_square = 2*c*c
    psi_square = xi_square + 2*c*d*r_times_sinh + d*d*sinh_square
    assert xi_square == F(8, 9) and psi_square == F(1682, 405)
    assert psi_square / xi_square == F(841, 180)
    b_xi = sqrt(3 * xi_square)/(2*sqrt(pi))
    b_psi = sqrt(3 * psi_square)/(2*sqrt(pi))
    original = b_psi - b_xi
    naive = (2 - sqrt(2))*b_psi - b_xi
    assert 0 < naive < original
    rng = Random(2081993)
    accum = [0.0, 0.0, 0.0]
    samples = 40_000
    for _ in range(samples):
        z = [rng.gauss(0.0, 1.0) for _ in range(3)]
        fresh = [rng.gauss(0.0, 1.0) for _ in range(3)]
        zmax = max(z)-mean(z)
        smax = max(a + b for a, b in zip(z, fresh))-mean(z)-mean(fresh)
        accum[0] += sqrt(psi_square / 3) * zmax
        accum[1] += sqrt(xi_square / 3) * zmax
        accum[2] += sqrt(psi_square / 3) * smax
    targets = [b_psi, b_xi, sqrt(2)*b_psi]
    assert all(abs(sample/samples - target) < .025 for sample, target in zip(accum, targets))
    stats["paired_gaussian_checks"] += samples
    return {
        "fixed_root_coefficient": round(b_xi, 8),
        "fitted_root_coefficient": round(b_psi, 8),
        "native_corrected_log_bias": round(naive, 8),
        "original_log_bias": round(original, 8),
    }


if __name__ == "__main__":
    counts = Counter()
    check_roots(counts)
    check_multiplier_pairing(counts)
    example = check_exponential_bias(counts)
    output = {"counts": dict(counts), "exponential_example": example}
    print(json.dumps(output, indent=2, sort_keys=True))
