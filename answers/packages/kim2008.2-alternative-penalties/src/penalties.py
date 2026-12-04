"""Branch-heterogeneity penalties and finite rate-grid mixture objectives."""

from math import fsum, isclose, isfinite, log, sqrt


def dot(a, b):
    return fsum(x * y for x, y in zip(a, b))


def relative_entropy(p, q):
    """Forward KL, with zero numerator terms omitted."""
    if any(x > 0 and y == 0 for x, y in zip(p, q)):
        return float("inf")
    return fsum(x * log(x / y) for x, y in zip(p, q) if x > 0)


def entropy_centroid(rows, weights):
    """Returns the row centroid and its weighted Jensen–Shannon penalty."""
    center = tuple(dot(weights, column) for column in zip(*rows))
    penalty = dot(weights, (relative_entropy(row, center) for row in rows))
    return center, penalty


def olsen_projection(exposures):
    """Nearest shared edge profile with each site's total exposure preserved."""
    if not exposures or not exposures[0] or any(
            len(row) != len(exposures[0]) or any(x < 0 for x in row) for row in exposures):
        raise ValueError("Use a nonempty rectangular array of nonnegative exposures")
    totals = tuple(sum(row) for row in exposures)
    denominator = sum(x * x for x in totals)
    if denominator == 0:
        return tuple((1 + totals[0]) / len(exposures[0]) for _ in exposures[0]), 0
    profile = tuple(sum(a * b for a, b in zip(totals, col)) / denominator
                    for col in zip(*exposures))
    residual = sum(sum((b - s * v) ** 2 for b, v in zip(row, profile))
                   for s, row in zip(totals, exposures)) / len(exposures)
    return profile, residual


def gamma_raw_moments(shape, count):
    """Positive shape, mean-one Gamma rate, moments of orders 1 through count."""
    if shape <= 0 or count < 1:
        raise ValueError("Use a positive shape and at least one moment")
    result = []
    moment = 1
    for j in range(count):
        moment *= (shape + j) / shape
        result.append(moment)
    return tuple(result)


def posterior_rows(likelihoods, weights):
    """Posterior rate-category masses by observed pattern."""
    return tuple(tuple(w * p / dot(row, weights) for w, p in zip(weights, row))
                 for row in likelihoods)


def marginal_score(likelihoods, frequencies, weights):
    return fsum(f * log(dot(row, weights)) for f, row in zip(frequencies, likelihoods))


def moment_objective(likelihoods, frequencies, moments, target, strength):
    """Build the score and gradient for fixed positive site likelihoods."""
    desired = tuple(dot(row, target) for row in moments)

    def evaluate(weights):
        probs = tuple(dot(row, weights) for row in likelihoods)
        residual = tuple(dot(row, weights) - want for row, want in zip(moments, desired))
        score = fsum(f * log(p) for f, p in zip(frequencies, probs)) - strength * dot(residual, residual)
        scaled = tuple(f / p for f, p in zip(frequencies, probs))
        ll_gradient = tuple(dot(col, scaled) for col in zip(*likelihoods))
        grad = ll_gradient if not moments else tuple(
            g - 2 * strength * dot(residual, col) for g, col in zip(ll_gradient, zip(*moments)))
        return score, grad

    return evaluate


def fit_moment_mixture(likelihoods, frequencies, rates, target, strength, orders,
                       tolerance=1e-8, max_iterations=10000, orthogonal=False):
    """Conditional-gradient fit with an optional pair exchange and numerical gap."""
    m = len(rates)
    if (not likelihoods or not m or len(frequencies) != len(likelihoods) or len(target) != m
            or any(len(row) != m or any(not 0 < v <= 1 for v in row) for row in likelihoods)
            or any(not isfinite(r) or r < 0 for r in rates) or len(set(rates)) != m
            or any(f < 0 for f in frequencies)
            or any(w < 0 for w in target)
            or not isclose(fsum(frequencies), 1, abs_tol=1e-12)
            or not isclose(fsum(target), 1, abs_tol=1e-12)
            or not isfinite(strength) or strength < 0 or orders < 0
            or not tolerance > 0 or max_iterations < 0):
        raise ValueError("Supply positive likelihoods, distinct rates, normalized weights and valid fit settings")
    if orthogonal and orders != m - 1:
        raise ValueError("Orthogonal moments require all m-1 nonconstant moments")
    if orthogonal:
        moments = tuple(tuple((int(k < j) - j * int(k == j)) / sqrt(j * (j + 1))
                              for k in range(m)) for j in range(1, m))
    else:
        moments = tuple(tuple(r ** j for r in rates) for j in range(1, orders + 1))
    evaluate = moment_objective(likelihoods, frequencies, moments, target, strength)
    weights = tuple(w / fsum(target) for w in target)
    for k in range(max_iterations + 1):
        score, grad = evaluate(weights)
        best = max(range(m), key=grad.__getitem__)
        gap = max(0.0, grad[best] - dot(grad, weights))
        if gap <= tolerance or k == max_iterations:
            return weights, score, gap
        def line_max(direction, limit):
            probs = tuple(dot(row, weights) for row in likelihoods)
            prods = tuple(dot(row, direction) for row in likelihoods)
            before = tuple(dot(row, (a - b for a, b in zip(weights, target))) for row in moments)
            change = tuple(dot(row, direction) for row in moments)
            slope0 = 2 * strength * dot(before, change)
            slope1 = 2 * strength * dot(change, change)

            def slope(step):
                return (fsum(f * d / (p + step * d)
                             for f, d, p in zip(frequencies, prods, probs))
                        - slope0 - step * slope1)

            if slope(limit) >= 0:
                step = limit
            else:
                low, high = 0.0, limit
                for _ in range(42):
                    mid = (low + high) / 2
                    if slope(mid) > 0:
                        low = mid
                    else:
                        high = mid
                step = (low + high) / 2
            return tuple(w + step * d for w, d in zip(weights, direction))

        towards = tuple((1 if j == best else 0) - w for j, w in enumerate(weights))
        trial = line_max(towards, 1.0)
        worst = min((j for j, w in enumerate(weights) if w > 0), key=grad.__getitem__)
        if best != worst:
            direction = tuple(int(j == best) - int(j == worst) for j in range(m))
            exchanged = line_max(direction, weights[worst])
            if evaluate(exchanged)[0] > evaluate(trial)[0]:
                trial = exchanged
        weights = trial


def jc_pair(fidelity, matched):
    """Probability of one specified pair of states, under uniform JC."""
    return (1 + 3 * fidelity) / 16 if matched else (1 - fidelity) / 16
