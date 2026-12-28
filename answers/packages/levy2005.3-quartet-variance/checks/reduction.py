"""Common-weight neighbor joining with exact subtree-error covariance factors."""

from fractions import Fraction as Q
from itertools import combinations


def pair(a, b):
    return (a, b) if a < b else (b, a)


def projected_product_norm(z):
    """Squared pendant-adjusted norm of the pair table with entries z_i z_j."""
    r = len(z)
    if r < 4:
        return Q(0)
    first = sum(z)
    second = sum(x*x for x in z)
    degree = [x*(first-x) for x in z]
    return (
        Q(second**2-sum(x**4 for x in z), 2)
        - Q(sum(x*x for x in degree), r-2)
        + Q(sum(degree)**2, 2*(r-1)*(r-2))
    )


def projected_loss(members, variances, x, y, weight):
    retained = [column for label, column in members.items() if label not in (x, y)]
    error = Q(0)
    for variance, a, b, *other in zip(variances, members[x], members[y], *retained):
        if variance:
            error += variance * projected_product_norm((weight*a+(1-weight)*b, *other))
    return error


def reduction_weight(members, variances, x, y):
    """Minimize the total variance of reduced quartet contrasts."""
    if len(members) < 5:
        return Q(1, 2)
    zero, half, one = [projected_loss(members, variances, x, y, weight)
                       for weight in (0, Q(1, 2), 1)]
    curvature = 2*(one+zero-2*half)
    if curvature == 0:
        return Q(1, 2)
    slope = one-zero-curvature
    return min(Q(1), max(Q(0), -slope/(2*curvature)))


def first_weight(n, m, subsets, variances, x, y):
    """Closed form before any joins."""
    vx = sum(v for r, v in zip(subsets, variances) if x in r and y not in r)
    vy = sum(v for r, v in zip(subsets, variances) if y in r and x not in r)
    if vx + vy == 0:
        return Q(1, 2)
    tau = Q(m-2, n-4)
    return (tau*vx+(1-tau)*vy)/(vx+vy)


def covariance(members, variances, i, j, k, l):
    return sum(variance*a*b*c*d for variance, a, b, c, d
               in zip(variances, members[i], members[j], members[k], members[l]))


def reduce_table(distances, x, y, join, weight):
    """Drop the two old rows and add the common-weight row."""
    retained = {a for edge in distances for a in edge} - {x, y}
    reduced = {edge: value for edge, value in distances.items()
               if x not in edge and y not in edge}
    for a in retained:
        reduced[pair(join, a)] = (
            weight*distances[pair(x, a)] + (1-weight)*distances[pair(y, a)]
        )
    return reduced


def initial_members(n, subsets):
    return {a: [int(a in subset) for subset in subsets] for a in range(n)}


def update_members(members, x, y, join, weight):
    a, b = members.pop(x), members.pop(y)
    members[join] = [weight*s+(1-weight)*t for s, t in zip(a, b)]


def variance_nj(n, m, estimates, covariance_diagonal):
    """Return internal splits and the agglomeration weights, using NJ scores.

    The input dictionaries have all sorted m-subsets as keys.
    The covariance diagonal is for the raw subset estimates.
    """
    if not 2 <= m <= n-2 or n < 5:
        raise ValueError("require n >= 5 and 2 <= m <= n-2")
    subsets = list(combinations(range(n), m))
    if set(subsets) != set(estimates) or set(subsets) != set(covariance_diagonal):
        raise ValueError("one estimate and variance per m-subset are required")
    variances = [Q(covariance_diagonal[subset]) for subset in subsets]
    if any(v < 0 for v in variances):
        raise ValueError("variances must be nonnegative")
    members = initial_members(n, subsets)
    distances = dict.fromkeys(combinations(range(n), 2), Q(0))
    for subset in subsets:
        value = Q(estimates[subset])
        for edge in combinations(subset, 2):
            distances[edge] += value
    clusters = {a: frozenset({a}) for a in range(n)}
    universe = frozenset(clusters)
    splits = set()
    weights = []
    for join in range(n, 2*n-3):
        sums = dict.fromkeys(clusters, Q(0))
        for (a, b), value in distances.items():
            sums[a] += value
            sums[b] += value
        x, y = min(distances, key=lambda edge:
                   ((len(clusters)-2)*distances[edge]-sums[edge[0]]-sums[edge[1]], edge))
        weight = reduction_weight(members, variances, x, y)
        weights.append(weight)
        distances = reduce_table(distances, x, y, join, weight)
        update_members(members, x, y, join, weight)
        clusters[join] = clusters.pop(x) | clusters.pop(y)
        chosen = clusters[join]
        splits.add(frozenset((chosen, universe-chosen)))
    return splits, weights
