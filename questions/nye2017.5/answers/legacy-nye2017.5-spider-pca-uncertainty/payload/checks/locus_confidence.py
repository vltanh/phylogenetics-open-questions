"""Exact-rational engine for the finite confidence-cell certificates in the paper.

This implements calibration, finite elimination, and small Euclidean-orthant examples.
It does not implement a general BHV distance oracle or claim scalable exhaustive grids.
All decisions and error budgets use Fraction; float conversion is for display only.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def sqrt_upper(value, denominator=10**6):
    """Smallest multiple of 1/denominator whose square is at least value."""
    value = Q(value)
    if value < 0 or denominator <= 0:
        raise ValueError("nonnegative value and positive denominator required")
    scaled = value * denominator**2
    numerator = isqrt(scaled.numerator // scaled.denominator)
    if numerator**2 * scaled.denominator < scaled.numerator:
        numerator += 1
    answer = Q(numerator, denominator)
    assert answer**2 >= value
    return answer


def hoeffding_threshold(n, loss_bound, grid_count, alpha, denominator=10**6):
    """Rational threshold with 2N exp(-2n t²/B²) <= alpha.

    The certificate uses exp(-k) <= 2**(-k), so no floating logarithm is trusted.
    """
    loss_bound, alpha = Q(loss_bound), Q(alpha)
    if n < 1 or grid_count < 1 or loss_bound <= 0 or not 0 < alpha < 1:
        raise ValueError("positive n, grid size and loss bound; 0 < alpha < 1 required")
    k = 0
    while Q(2 * grid_count, 1 << k) > alpha:
        k += 1
    t = sqrt_upper(loss_bound**2 * Q(k, 2 * n), denominator)
    assert 2 * n * t**2 >= loss_bound**2 * k
    assert Q(2 * grid_count, 1 << k) <= alpha
    return t, k


def retained_cells(intervals, t, local_error):
    """Return retained grid indices; each returned index denotes its whole closed cell.

    The caller must certify the intervals and the parameter-cell covering radius.
    """
    intervals = tuple((Q(lo), Q(hi)) for lo, hi in intervals)
    t, local_error = Q(t), Q(local_error)
    if not intervals or t < 0 or local_error < 0:
        raise ValueError("nonempty intervals and nonnegative errors required")
    if any(lo > hi for lo, hi in intervals):
        raise ValueError("reversed interval")
    best_upper = min(hi for _, hi in intervals)
    threshold = best_upper + 2 * t + local_error
    kept = tuple(i for i, (lo, _) in enumerate(intervals) if lo <= threshold)
    width = max(hi - lo for lo, hi in intervals)
    return {
        "retained": kept,
        "best_upper": best_upper,
        "threshold": threshold,
        "max_interval_width": width,
        "excess_risk_bound": 4 * t + 3 * local_error + 2 * width,
    }


def squared_distance(x, y):
    return sum((a - b)**2 for a, b in zip(x, y, strict=True))


def segment_distance_squared(x, a, b):
    direction = tuple(v - u for u, v in zip(a, b, strict=True))
    denominator = sum(v**2 for v in direction)
    if not denominator:
        return squared_distance(x, a)
    t = sum((v - u) * d for v, u, d in zip(x, a, direction, strict=True)) / denominator
    t = min(Q(1), max(Q(0), t))
    projection = tuple(u + t * d for u, d in zip(a, direction, strict=True))
    return squared_distance(x, projection)


def simplex_counts(q, denominator):
    if q < 1 or denominator < 1:
        raise ValueError("positive order and denominator required")
    def compositions(total, parts):
        if parts == 1:
            yield (total,)
        else:
            for first in range(total + 1):
                for rest in compositions(total - first, parts - 1):
                    yield (first,) + rest
    return tuple(compositions(denominator, q))


def euclidean_locus_interval(vertices, observations, radius_data, radius_vertices, denominator):
    """A rigorous loss interval using a simplex grid and exact Euclidean barycenters.

    In a single BHV orthant these barycenters are the true weighted Fréchet means.
    The test suite compares this interval to exact continuous segment projection.
    """
    vertices = tuple(tuple(map(Q, x)) for x in vertices)
    observations = tuple(tuple(map(Q, x)) for x in observations)
    R, S = Q(radius_data), Q(radius_vertices)
    if not observations or not vertices or R < 0 or S < 0:
        raise ValueError("nonempty observations/vertices and nonnegative radii required")
    if any(sum(a*a for a in x) > S*S for x in vertices):
        raise ValueError("vertex violates the supplied radius")
    if any(sum(a*a for a in x) > R*R for x in observations):
        raise ValueError("observation violates the supplied radius")
    weights = simplex_counts(len(vertices), denominator)
    approx = [tuple(sum(Q(c, denominator) * v[j] for c, v in zip(w, vertices, strict=True))
                    for j in range(len(vertices[0]))) for w in weights]
    estimate = sum(min(squared_distance(x, z) for z in approx) for x in observations) / len(observations)
    tau = Q(2 * (len(vertices) - 1), denominator)
    rho = S * tau  # Barycenters here are exact; beta = 0.
    error = 2 * (R + S) * rho
    return max(Q(0), estimate - error), min((R + S)**2, estimate + error)


def verify():
    calibrations = 0
    for n, size, alpha in product((1, 11, 1000, 1000000), (1, 3, 101), (Q(1, 20), Q(1, 3))):
        t, k = hoeffding_threshold(n, Q(16), size, alpha)
        assert 2 * n * t*t >= Q(16)**2 * k
        assert Q(2 * size, 1 << k) <= alpha
        calibrations += 1

    points = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)),
              (Q(1, 2), Q(1, 2)), (Q(1, 4), Q(3, 4))]
    intervals_checked = 0
    for a, b, denominator in product(points, points, (3, 8, 31)):
        lo, hi = euclidean_locus_interval((a, b), points, 1, 1, denominator)
        exact = sum(segment_distance_squared(x, a, b) for x in points) / len(points)
        assert lo <= exact <= hi
        intervals_checked += 1

    # Exact barycenter variance-gap check for a finite spatial search.
    vertices = points[:3]
    weights = (Q(1, 2), Q(1, 3), Q(1, 6))
    barycenter = tuple(sum(w*v[j] for w, v in zip(weights, vertices, strict=True)) for j in range(2))
    spatial = [x for x in product((Q(i, 4) for i in range(5)), repeat=2) if sum(a*a for a in x) <= 1]
    energy = lambda z: sum(w*squared_distance(z, v) for w, v in zip(weights, vertices, strict=True))
    best = min(spatial, key=energy)
    gap = energy(best) - energy(barycenter)
    assert squared_distance(best, barycenter) == gap
    assert gap <= 4 * Q(1) * Q(1, 2)

    # Check whole retained cells against exact convex and two-minimum risks.
    parameters = tuple(Q(i, 100) for i in range(101))
    grid = tuple(Q(i, 10) for i in range(11))
    delta, a, t, width = Q(1, 20), Q(1, 10), Q(1, 100), Q(1, 50)
    cell_cases = 0
    for minima in ((Q(3, 10),), (Q(1, 5), Q(4, 5)), (Q(0), Q(1))):
        population = lambda x: min((x-m)**2 for m in minima)
        intervals = []
        for i, g in enumerate(grid):
            empirical = population(g) + (t if i % 2 else -t)
            intervals.append((empirical - width/3, empirical + 2*width/3))
        certificate = retained_cells(intervals, t, a)
        keep = certificate["retained"]
        for minimizer in minima:
            assert any(abs(minimizer-grid[i]) <= delta for i in keep)
        for x in parameters:
            if any(abs(x-grid[i]) <= delta for i in keep):
                assert population(x) <= certificate["excess_risk_bound"]
        cell_cases += 1
    print(f"Full-locus certificates: {calibrations} rational calibrations, "
          f"{intervals_checked} continuous segment/finite-weight interval comparisons, "
          f"one barycenter-gap check, {cell_cases} whole-cell coverage cases passed.")


def demo():
    # Synthetic frequency table, representing n=20000 observations, not a new dataset.
    locations = (Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4))
    counts = (5000, 5000, 5000, 5000)
    grid_vertices = tuple(Q(i, 32) for i in range(33))
    configurations = tuple(product(grid_vertices, repeat=2))
    empirical = [sum(c*segment_distance_squared((x,), (a,), (b,))
                     for x, c in zip(locations, counts, strict=True)) / sum(counts)
                 for a, b in configurations]
    t, k = hoeffding_threshold(sum(counts), 4, len(configurations), Q(1, 20))
    result = retained_cells([(e, e) for e in empirical], t, Q(1, 8))
    print(f"Synthetic one-orthant PC1 example: {len(configurations)} cells; "
          f"{len(result['retained'])} retained; exact threshold t={t} (k={k}); "
          f"excess-risk certificate={result['excess_risk_bound']}.")


if __name__ == "__main__":
    verify()
    demo()
