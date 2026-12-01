"""Exact weighted PC1 and moment-box certificates on finite metric spiders."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import inf


def summarize(data, rays):
    scores = [Q(0)] * rays
    maxima = [Q(0)] * rays
    active = []
    total = Q(0)
    for j, r, w in data:
        r, w = Q(r), Q(w)
        if not 0 <= j < rays or r < 0 or w < 0:
            raise ValueError("invalid ray, radius, or weight")
        scores[j] += w * r * r
        total += w * r * r
        if w:
            maxima[j] = max(maxima[j], r)
            active.append((j, r))
    return scores, maxima, total, active


def fit(data, rays):
    """Return the optimum and all shortest crossing fits when >=2 scores are positive.

    With a single positive score, return the unique shortest interval containing
    all positive-weight observations, including spine observations on other rays.
    With no positive score return the spine (or the empty-data convention).
    """
    if rays < 2:
        raise ValueError("at least two rays are required")
    scores, maxima, total, active = summarize(data, rays)
    positive = [j for j in range(rays) if scores[j] > 0]
    if not positive:
        return {"loss": Q(0), "fits": [("spine",)], "scores": scores}
    if len(positive) == 1:
        j = positive[0]
        low = min(r for _, r in active)
        return {"loss": Q(0), "fits": [("within", j, low, maxima[j])], "scores": scores}
    # A linear top-two scan obtains the objective. Enumerating all tied output
    # pairs is separate output cost, which can be quadratic in the ray count.
    first = second = Q(-1)
    for s in scores:
        if s >= first:
            second, first = first, s
        elif s > second:
            second = s
    best = first + second
    top = [j for j, s in enumerate(scores) if s == first]
    pairs = combinations(top, 2) if len(top) > 1 else (
        (top[0], j) for j, s in enumerate(scores) if s == second)
    fits = [("cross", i, j, maxima[i], maxima[j]) for i, j in pairs]
    return {"loss": total - best, "fits": fits, "scores": scores}


def distance(x, y):
    return abs(x[1] - y[1]) if x[0] == y[0] else x[1] + y[1]


def cross_loss(data, i, j, a, b):
    if i == j or a < 0 or b < 0:
        raise ValueError("invalid crossing segment")
    return sum((w * (max(r-a, 0)**2 if k == i else
                     max(r-b, 0)**2 if k == j else r*r)
                for k, r, w in data), Q(0))


def within_loss(data, i, a, b):
    if not 0 <= a <= b:
        raise ValueError("invalid interval")
    return sum((w * ((max(a-r, 0)+max(r-b, 0))**2 if k == i else (r+a)**2)
                for k, r, w in data), Q(0))


def top_pair(scores, i, j):
    return i != j and all(scores[k] <= min(scores[i], scores[j])
                         for k in range(len(scores)) if k not in (i, j))


def robust_pair(lo, hi, i, j):
    if len(lo) != len(hi) or any(l > u for l, u in zip(lo, hi)):
        raise ValueError("invalid moment box")
    return i != j and all(hi[k] <= min(lo[i], lo[j])
                         for k in range(len(lo)) if k not in (i, j))


def bootstrap_endpoint_support(data, rays, size=None):
    """Exact support, not probabilities, for empirical bootstrap endpoint vectors."""
    points = [(j, Q(r)) for j, r, _ in data]
    n = len(points) if size is None else size
    support = set()
    for indices in product(range(len(points)), repeat=n):
        resample = [(points[t][0], points[t][1], Q(1)) for t in indices]
        for f in fit(resample, rays)["fits"]:
            v = [Q(0)] * rays
            if f[0] == "cross":
                _, i, j, a, b = f
                v[i], v[j] = a, b
            elif f[0] == "within":
                _, i, _, b = f
                v[i] = b
            support.add(tuple(v))
    return support


def uniform_upper(maximum, count, alpha):
    """Floating display of a model-specific bound; zero count is explicitly infinite."""
    if count < 0 or not 0 < alpha < 1:
        raise ValueError("invalid count or failure probability")
    return inf if count == 0 else float(maximum) / alpha**(1/count)
