"""Mean-one rate laws for pairwise calibration. IG uses variance, Weibull uses shape."""
from functools import lru_cache
from itertools import combinations

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import gammaln, roots_legendre

DEFAULT_BOUNDS = {"inverse-gaussian": (.01, 10.), "invariant": (0., .99),
                  "lognormal": (.05, 2.), "weibull": (.35, 5.)}
PARAMETER = {"inverse-gaussian": "variance", "invariant": "invariant_mass",
             "lognormal": "log_sd", "weibull": "weibull_shape"}


@lru_cache(maxsize=1)
def quadrature():
    x, w = roots_legendre(192)
    normal = 10 * x
    log_exp = 21.5 * x - 16.5
    return (normal, 10*w*np.exp(-normal**2/2) / np.sqrt(2*np.pi),
            log_exp, 21.5*w*np.exp(log_exp - np.exp(log_exp)))


def quadrature_rates(family, parameter):
    z, normal_mass, u, exp_mass = quadrature()
    if family == "lognormal":
        return np.exp(parameter*z - parameter**2/2), normal_mass / normal_mass.sum()
    if family == "weibull":
        return np.exp(u/parameter-gammaln(1+1/parameter)), exp_mass / exp_mass.sum()
    raise ValueError(f"unknown quadrature family {family}")


def inverse(values, family, parameter):
    s = np.asarray(values, dtype=float)
    if not np.isfinite(parameter) or not np.all((s > 0) & (s <= 1)):
        raise ValueError("invalid rate parameter or similarity")
    if family == "invariant":
        if not 0 <= parameter < s.min():
            raise ValueError("invariant mass must be below every similarity")
        return -(1-parameter)*np.log((s-parameter)/(1-parameter))
    if parameter <= 0:
        raise ValueError("a positive rate parameter is required")
    if family == "inverse-gaussian":
        z = -np.log(s)
        return z + parameter*z*z/2
    rates, weights = quadrature_rates(family, parameter)
    if not np.all(np.isfinite(rates)) or not np.any(rates > 0):
        raise ValueError("quadrature exceeds floating-point range")
    # Work in batches so fitting all distances does not allocate n² times 192 cells.
    result = np.empty(s.size)
    for start in range(0, s.size, 512):
        targets = s.flat[start:start+512]
        def transform(x):
            return np.sum(np.exp(-x[:, None]*rates) * weights, axis=1)
        lo = np.zeros(len(targets))
        hi = np.maximum(1., -np.log(targets))
        for _ in range(256):
            active = transform(hi) > targets
            if not active.any():
                break
            hi[active] *= 2
        else:
            raise ValueError("inverse exceeds numerical quadrature range")
        for _ in range(49):
            mid = (lo+hi)/2
            active = transform(mid) > targets
            lo, hi = np.where(active, mid, lo), np.where(active, hi, mid)
        result[start:start+len(targets)] = np.where(targets == 1, 0., (hi+lo)/2)
    return result.reshape(s.shape)


def intersections(sim, quartet, family):
    i, j, k, l = quartet
    pairs = np.array([[sim[i,j], sim[k,l]], [sim[i,k], sim[j,l]], [sim[i,l], sim[j,k]]])
    if family == "inverse-gaussian":
        z = -np.log(pairs)
        intercept, slope = z.sum(axis=1), (z*z).sum(axis=1)/2
    else:
        intercept, slope = pairs.prod(axis=1), -pairs.sum(axis=1)
    return [(intercept[b]-intercept[a])/(slope[a]-slope[b]) for a,b in
            combinations(range(3), 2) if slope[a] != slope[b]]


def fit(sim, quartets, family, bounds, grid_size, loss, min_similarity=None, sparse=False):
    """Rank first-quartet algebraic candidates or minimize a numerical quartet residual."""
    if family not in DEFAULT_BOUNDS or grid_size < 3:
        raise ValueError("unknown family or grid size below three")
    lower, upper = bounds or DEFAULT_BOUNDS[family]
    if family == "invariant":
        ceiling = sim.min() if min_similarity is None else min_similarity
        upper = min(upper, np.nextafter(ceiling, 0.))
    if not np.isfinite([lower,upper]).all() or not (0 <= lower < upper) or (lower == 0 and family != "invariant"):
        raise ValueError("invalid parameter bounds")
    def objective(parameter):
        return loss(inverse(sim, family, parameter), quartets)
    closed_form = family in ("inverse-gaussian", "invariant")
    candidates = []
    if closed_form:
        # Sparse mode with no explicit range covers the full admissible half-line.
        qlist = quartets[:1] if sparse else quartets
        for q in qlist:
            for value in intersections(sim, q, family):
                admissible = value >= 0 if family == "invariant" else value > 0
                if admissible and (family != "invariant" or value < sim.min()):
                    if lower <= value <= upper or (sparse and bounds is None):
                        candidates.append(value)
    if not (sparse and closed_form):
        grid = np.linspace(lower, upper, grid_size)
        scores = [objective(x) for x in grid]
        candidates.extend(grid)
        for i in range(1, len(grid)-1):
            if scores[i] <= min(scores[i-1], scores[i+1]):
                run = minimize_scalar(objective, bounds=(grid[i-1], grid[i+1]),
                                      method="bounded", options={"xatol": 1e-12})
                candidates.append(run.x)
        # A minimum can be between a bound and the nearest interior grid point.
        for i,j in ((0,1), (-2,-1)):
            run = minimize_scalar(objective, bounds=(grid[i], grid[j]), method="bounded",
                                  options={"xatol": 1e-12})
            candidates.append(run.x)
    if not candidates:
        raise ValueError("first quartet has no isolated admissible candidate")
    return sorted(({"parameter": float(x), "quartet_loss": float(objective(x))}
                   for x in set(candidates)), key=lambda row: row["quartet_loss"])
