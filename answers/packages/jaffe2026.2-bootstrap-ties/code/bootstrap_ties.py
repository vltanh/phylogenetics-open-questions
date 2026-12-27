"""Log-domain open-book estimator and paired Gaussian multiplier correction."""

from dataclasses import dataclass
from math import exp, expm1, fsum, isfinite, log, log1p, sqrt
from random import Random


@dataclass(frozen=True)
class RootFit:
    root: float
    mean: float
    slope: float

    @property
    def score(self):
        return self.root * self.mean


def signed_folds(pages, radii, count):
    """Construct one fold vector per page for matched sample observations."""
    if count < 2 or not radii or len(pages) != len(radii):
        raise ValueError("matched nonempty observations and at least two pages are required")
    if any(j < 0 or j >= count for j in pages):
        raise ValueError("page index out of range")
    if any(not isfinite(r) or r < 0 for r in radii):
        raise ValueError("radii must be finite and nonnegative")
    return [tuple(r if j == k else -r for k, r in zip(pages, radii))
            for j in range(count)]


def fit_root(fold):
    """Fit the largest nonnegative empirical root by bracketed bisection."""
    mean = fsum(fold) / len(fold)
    upper_sample = max(fold)
    if upper_sample <= 0 or mean >= 0:
        return RootFit(0.0, mean, mean)

    # Use the largest positive fold to make the root bracket dimensionless.
    lo, hi = 0.0, log(len(fold))
    z = [x / upper_sample for x in fold]
    for _ in range(55):
        mid = (lo + hi) / 2
        if mid < 10:
            above = fsum(expm1(mid * x) for x in z) > 0
        else:
            above = fsum(exp(mid * (x - 1)) for x in z) > len(z) * exp(-mid)
        if above:
            hi = mid
        else:
            lo = mid
    root_units = (lo + hi) / 2
    slope = fsum(x * exp(root_units * norm) for x, norm in zip(fold, z)) / len(z)
    return RootFit(root_units / upper_sample, mean, slope)


def usual_bootstrap(folds, replicates, rng):
    """Algorithm 1 on the normalized log scale, using joint resamples."""
    if replicates < 1:
        raise ValueError("at least one bootstrap replicate is required")
    n = len(folds[0])
    fitted = max(fit_root(fold).score for fold in folds)
    if fitted == 0:
        return fitted
    replicate_scores = []
    for _ in range(replicates):
        indices = [rng.randrange(n) for _ in range(n)]
        replicate_scores.append(max(fit_root(tuple(fold[i] for i in indices)).score
                                    for fold in folds))
    return min(0.0, 2 * fitted - fsum(replicate_scores) / replicates)


def centered_influences(fold, fit):
    """Return empirical fitted and fixed-root influence arrays."""
    if fit.root == 0 or fit.slope <= 0:
        zeros = (0.0,) * len(fold)
        return zeros, zeros
    fixed = [fit.root * (x - fit.mean) for x in fold]
    fitted = [v - (fit.mean / fit.slope) * expm1(fit.root * x)
              for v, x in zip(fixed, fold)]
    center = fsum(fitted) / len(fold)
    return tuple(v - center for v in fitted), tuple(fixed)


def multiplier_errors(folds, fits, active, replicates, rng):
    """Sample the joint fitted/fixed maximum error with shared multipliers."""
    if replicates < 1:
        raise ValueError("at least one multiplier replicate is required")
    n = len(folds[0])
    arrays = [centered_influences(folds[j], fits[j]) for j in active]
    for _ in range(replicates):
        weights = [rng.gauss(0.0, 1.0) for _ in range(n)]
        errors = [tuple(fsum(g * x for g, x in zip(weights, values))
                        for values in pair) for pair in arrays]
        yield (max(pair[0] for pair in errors) -
               max(pair[1] for pair in errors)) / sqrt(n)


def paired_bootstrap(pages, radii, page_count, replicates=1_000, seed=0, gap=None):
    """Return fitted and corrected normalized logs and multiplier errors."""
    folds = signed_folds(pages, radii, page_count)
    n = len(radii)
    if gap is None:
        gap = n ** (-0.25)
    if not isfinite(gap) or gap < 0:
        raise ValueError("gap must be finite and nonnegative")
    fits = tuple(fit_root(fold) for fold in folds)
    fitted = max(fit.score for fit in fits)
    active = tuple(j for j, fit in enumerate(fits) if fitted - fit.score <= gap)
    errors = tuple(multiplier_errors(folds, fits, active, replicates, Random(seed)))
    clip = log1p(n)
    coefficient = fsum(min(clip, max(-clip, value)) for value in errors) / replicates
    return {
        "fitted_log_rate": fitted,
        "corrected_log_rate": min(0.0, fitted - coefficient / sqrt(n)),
        "estimated_bias_coefficient": coefficient,
        "active_pages": active,
        "scaled_log_errors": errors,
    }
