"""Out-of-sample landmark placement, in spatial coordinates of curvature -1."""

from itertools import product
from math import acosh, asinh, hypot

import numpy as np


def height(x):
    return hypot(1.0, *x)


def move_origin(x, p):
    """Lorentz boost sending p to the origin; its inverse uses -p."""
    return x + p * (np.dot(p, x) / (1.0 + height(p)) - height(x))


def distance(x, y):
    cosine = height(x) * height(y) - np.dot(x, y)
    return acosh(max(1.0, cosine))


class LandmarkPanel:
    def __init__(self, anchors):
        points = np.asarray(anchors, dtype=float)
        if points.ndim != 2 or points.shape[1] == 0 or points.shape[0] <= points.shape[1]:
            raise ValueError("a d-dimensional panel needs at least d+1 points")
        if not np.isfinite(points).all():
            raise ValueError("anchor coordinates must be finite")
        self.origin = points[0].copy()
        rows = np.stack([move_origin(x, self.origin) for x in points[1:]])
        u, values, vh = np.linalg.svd(rows, full_matrices=False)
        if values[-1] <= np.finfo(float).eps * max(rows.shape) * values[0]:
            raise ValueError("anchors do not resolve the embedding dimension at working precision")
        inverse = (vh.T / values) @ u.T
        temporal = np.array([height(x) for x in rows])
        self.matrix = np.column_stack((inverse @ temporal, -inverse))
        self.sigma_min = values[-1]

    def estimate(self, distances):
        obs = np.asarray(distances, dtype=float)
        if obs.shape != (self.matrix.shape[1],) or np.any(obs < 0) or not np.isfinite(obs).all():
            raise ValueError("one finite nonnegative distance per anchor is required")
        with np.errstate(over="raise", invalid="raise"):
            local = self.matrix @ np.cosh(obs)
            return move_origin(local, -self.origin)

    def error_radius(self, distances, errors):
        """Hyperbolic radius if |observed_i - model_i| ≤ errors_i for all i.

        Computes the exact box-to-spatial-norm amplification of the transformed
        error bounds by inspecting sign vertices. This is intended for small panels.
        """
        obs = np.asarray(distances, dtype=float)
        eps = np.asarray(errors, dtype=float)
        if obs.shape != (self.matrix.shape[1],) or eps.shape != obs.shape:
            raise ValueError("a distance and error bound are needed at each anchor")
        if np.any(eps < 0) or np.any(obs < 0) or not np.isfinite([obs, eps]).all():
            raise ValueError("distances and error bounds must be finite and nonnegative")
        with np.errstate(over="raise", invalid="raise"):
            # cosh(r+e)-cosh(r) is the larger one-sided increase, for r,e ≥ 0.
            slack = 2 * np.sinh(obs + 0.5 * eps) * np.sinh(0.5 * eps)
            weighted = self.matrix * slack
            worst = max(np.linalg.norm(weighted @ sign)
                        for sign in product((-1, 1), repeat=len(obs)))
        return 2 * asinh(worst / 2)


def hull_coordinates(anchor_distances, query_distances):
    """Return (anchor i, anchor j, coordinate from i, effective height).

    Anchor distances must be an additive tree matrix. With exact query
    distances, the segment coordinate denotes the gate in the spanned subtree.
    """
    y = np.asarray(query_distances, dtype=float)
    d = np.asarray(anchor_distances, dtype=float)
    if y.ndim != 1 or len(y) < 2 or d.shape != (len(y), len(y)):
        raise ValueError("at least two anchors and a square anchor matrix are required")
    if not np.isfinite(d).all() or not np.isfinite(y).all() or (y < 0).any() or (d < 0).any():
        raise ValueError("distances must be finite and nonnegative")
    h, i, j = min(((y[i] + y[j] - d[i,j]) / 2, i, j)
                  for i in range(len(y)) for j in range(i))
    s = np.clip((y[i] - y[j] + d[i,j]) / 2, 0, d[i,j])
    return i, j, s, max(0.0, h)
