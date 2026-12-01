#!/usr/bin/env python3
"""Exact weighted proportional-LS search on a tropical segment.

Fraction arithmetic only. The independent verifier recomputes every affine cell
and certifies the entire interval, not a sample of points. No external packages.
"""
from fractions import Fraction as F
from dataclasses import dataclass


def vector(x):
    return tuple(F(a) for a in x)


def validate(u, v, y, w, normalized):
    if not (len(u) == len(v) == len(y) == len(w)) or not u:
        raise ValueError("nonempty equally sized vectors required")
    if min(u) <= 0 or min(v) <= 0 or min(y) < 0 or min(w) < 0 or sum(w) <= 0:
        raise ValueError("positive endpoints, nonnegative data/weights, positive weight sum required")
    if normalized and max(u) != max(v):
        raise ValueError("normalized mode requires equal endpoint diameters")


def path(u, v, t, normalized=True):
    offset = max(F(0), t) if normalized else F(0)
    return tuple(max(a + t, b) - offset for a, b in zip(u, v))


def profile(y, w, z):
    C = sum(a * b * b for a, b in zip(w, y))
    P = sum(a * b * c for a, b, c in zip(w, y, z))
    Q = sum(a * c * c for a, c in zip(w, z))
    return C - P * P / Q, P / Q


def coeffs(y, w, slope, intercept):
    return (sum(wi * yi * ai for wi, yi, ai in zip(w, y, slope)),
            sum(wi * yi * bi for wi, yi, bi in zip(w, y, intercept)),
            sum(wi * ai * ai for wi, ai in zip(w, slope)),
            sum(wi * ai * bi for wi, ai, bi in zip(w, slope, intercept)),
            sum(wi * bi * bi for wi, bi in zip(w, intercept)))


def ratio(c, t):
    a, b, c2, d, e = c
    return (a * t + b) ** 2 / (c2 * t * t + 2 * d * t + e)


@dataclass(frozen=True)
class Cell:
    left: F
    right: F
    coefficients: tuple


@dataclass(frozen=True)
class Certificate:
    parameter: F
    loss: F
    scale: F
    score: F
    cells: tuple
    normalized: bool
    coordinate_updates: int


def solve(u, v, y, w=None, normalized=True):
    """O(m log m) arithmetic/comparisons; input/output size may affect bit cost."""
    u, v, y = map(vector, (u, v, y))
    w = vector(w if w is not None else [1] * len(u))
    validate(u, v, y, w, normalized)
    thresholds = tuple(b - a for a, b in zip(u, v))
    lo, hi = min(thresholds), max(thresholds)
    C = sum(wi * yi * yi for wi, yi in zip(w, y))
    if lo == hi:
        z = path(u, v, lo, normalized)
        loss, alpha = profile(y, w, z)
        return Certificate(lo, loss, alpha, C - loss, (), normalized, 0)
    events = {}
    for i, t in enumerate(thresholds):
        events.setdefault(t, []).append(i)
    if normalized:
        events.setdefault(F(0), [])
    knots = sorted(events)
    slope = [F(0)] * len(u)
    intercept = list(v)
    a, b, c, d, e = coeffs(y, w, slope, intercept)
    cells = []
    best_t, best_score = None, None
    updates = 0
    # At each knot, process all coincident switches before evaluating its right cell.
    for left, right in zip(knots, knots[1:]):
        for i in events[left]:
            ai, ui, vi, wi, yi = slope[i], u[i], v[i], w[i], y[i]
            a += wi * yi
            b += wi * yi * (ui - vi)
            c += wi * (2 * ai + 1)
            d += wi * ((ai + 1) * ui - ai * vi)
            e += wi * (ui * ui - vi * vi)
            slope[i] += 1
            intercept[i] = ui
            updates += 1
        if normalized and left == 0:
            a -= sum(wi * yi for wi, yi in zip(w, y))
            c += sum(wi * (1 - 2 * ai) for wi, ai in zip(w, slope))
            d -= sum(wi * bi for wi, bi in zip(w, intercept))
            slope = [ai - 1 for ai in slope]
            updates += len(u)
        cs = (a, b, c, d, e)
        cells.append(Cell(left, right, cs))
        candidates = [left, right]
        k = a * d - b * c
        ell = a * e - b * d
        if k:
            critical = -ell / k
            if left <= critical <= right:
                candidates.append(critical)
        for t in candidates:
            score = ratio(cs, t)
            if best_score is None or score > best_score or (score == best_score and t < best_t):
                best_t, best_score = t, score
    z = path(u, v, best_t, normalized)
    loss, alpha = profile(y, w, z)
    assert C - loss == best_score
    return Certificate(best_t, loss, alpha, best_score, tuple(cells), normalized, updates)


def nonnegative_quadratic(A, B, C, left, right):
    """Exact nonnegativity over the entire real interval."""
    test = [left, right]
    if A > 0:
        vertex = -B / (2 * A)
        if left < vertex < right:
            test.append(vertex)
    return all(A * t * t + B * t + C >= 0 for t in test)


def verify(u, v, y, w, cert):
    """Independent O(m^2) replay using directly recomputed affine pieces."""
    try:
        u, v, y, w = map(vector, (u, v, y, w))
        validate(u, v, y, w, cert.normalized)
        ts = tuple(b - a for a, b in zip(u, v))
        lo, hi = min(ts), max(ts)
        if not lo <= cert.parameter <= hi:
            return False
        loss, alpha = profile(y, w, path(u, v, cert.parameter, cert.normalized))
        C = sum(wi * yi * yi for wi, yi in zip(w, y))
        if (loss, alpha, C - loss) != (cert.loss, cert.scale, cert.score):
            return False
        if lo == hi:
            return not cert.cells
        expected = sorted(set(ts) | ({F(0)} if cert.normalized else set()))
        if [(x.left, x.right) for x in cert.cells] != list(zip(expected, expected[1:])):
            return False
        for cell in cert.cells:
            left, right = cell.left, cell.right
            middle = (left + right) / 2
            sigma = int(cert.normalized and middle > 0)
            slope = [F(int(t < middle) - sigma) for t in ts]
            intercept = [ui if t < middle else vi for ui, vi, t in zip(u, v, ts)]
            endpoint_vectors = [(endpoint, path(u, v, endpoint, cert.normalized))
                                for endpoint in (left, right)]
            for i in range(len(u)):
                if left < ts[i] < right:
                    return False
                for endpoint, endpoint_vector in endpoint_vectors:
                    if slope[i] * endpoint + intercept[i] != endpoint_vector[i]:
                        return False
            cs = coeffs(y, w, slope, intercept)
            if cs != cell.coefficients:
                return False
            a, b, c, d, e = cs
            K = cert.score
            if not nonnegative_quadratic(K * c - a * a, 2 * K * d - 2 * a * b,
                                         K * e - b * b, left, right):
                return False
        return True
    except (ValueError, ZeroDivisionError, TypeError):
        return False


if __name__ == "__main__":
    # Four-taxon, positive, same-topology endpoints; optimum is strictly interior.
    u = vector([2, 5, 5, 5, 5, 3])
    v = vector([3, 5, 5, 5, 5, 2])
    y = vector([2, 4, 4, 4, 4, 2])
    w = vector([1] * 6)
    ans = solve(u, v, y, w)
    assert verify(u, v, y, w, ans)
    print("parameter:", ans.parameter, "loss:", ans.loss, "scale:", ans.scale)
    print("fitted tree:", [str(x) for x in path(u, v, ans.parameter)])
