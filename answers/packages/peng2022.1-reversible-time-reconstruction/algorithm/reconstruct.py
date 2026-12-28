#!/usr/bin/env python3
"""Exact-population reconstruction for a normalized reversible MSC model.

Arrays are probabilities, not raw counts. Off-model or ill-conditioned inputs are
rejected with ValueError; no empirical smoothing or PSD projection is performed.
Floating-point tolerances are numerical checks, not statistical confidence limits.
"""
from __future__ import annotations

from dataclasses import dataclass
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import brentq


@dataclass
class Reconstruction:
    pi: np.ndarray
    Q: np.ndarray
    theta: float
    ages: np.ndarray
    residual: float


def pair_probability(pi, Q, theta, age):
    """Exact spectral/resolvent population pair probabilities."""
    pi, Q = np.asarray(pi, float), np.asarray(Q, float)
    return np.diag(pi) @ expm(2 * age * Q) @ np.linalg.inv(np.eye(len(pi)) - theta * Q)


def _checked_pairs(pairs, tol):
    if not np.isfinite(tol) or tol < 0:
        raise ValueError("The numerical tolerance must be finite and nonnegative.")
    pairs = np.asarray(pairs, float)
    if (pairs.ndim != 3 or pairs.shape[0] == 0 or pairs.shape[1] != pairs.shape[2]
            or pairs.shape[1] < 2):
        raise ValueError("Expected an array of square pair-probability matrices.")
    if not np.isfinite(pairs).all() or np.min(pairs) < -tol:
        raise ValueError("Pair probabilities must be finite and nonnegative.")
    pi = pairs[0].sum(axis=1)
    if np.min(pi) <= tol or abs(pi.sum() - 1) > tol:
        raise ValueError("A positive stationary distribution of total mass one is required.")
    invsqrt = 1 / np.sqrt(pi)
    whitened = []
    logs = []
    for P in pairs:
        if (np.max(abs(P - P.T)) > tol or np.max(abs(P.sum(axis=1) - pi)) > tol):
            raise ValueError("Pair matrices must be symmetric with identical stationary marginals.")
        A = invsqrt[:, None] * P * invsqrt[None, :]
        ev, V = eigh(A)
        if ev.min() <= tol:
            raise ValueError("A whitened pair matrix is singular or numerically ill-conditioned.")
        whitened.append(A)
        logs.append((V * np.log(ev)) @ V.T)
    return pi, np.array(whitened), np.array(logs)


def reconstruct_reversible(pairs, *, tol=1e-8):
    """Recover unknown normalized Q, theta and every supplied pair's MRCA age.

    Requires at least two unequal pair ages and at least two distinct positive
    decay rates. Repeated eigenspaces are permitted. F81 requires a triple and
    is handled by reconstruct_f81. Runtime: O(m k^3) for m pairs and k states,
    plus one bracketed scalar root solve. Exact-population scope only.
    """
    pi, As, logs = _checked_pairs(pairs, tol)
    if len(As) < 2:
        raise ValueError("Unknown Q requires two unequal pair ages.")
    candidates = [(-np.dot(pi, np.diag(H - logs[0])), H - logs[0]) for H in logs[1:]]
    denom, H = max(candidates, key=lambda item: abs(item[0]))
    if abs(denom) <= tol:
        raise ValueError("No numerically distinct pair ages; unknown-Q reconstruction is unavailable.")
    S = H / denom
    vals, U = eigh(S)
    if abs(vals[-1]) > tol or vals[-2] >= -tol or np.max(abs(S @ np.sqrt(pi))) > tol:
        raise ValueError("Reconstructed generator lacks the required simple stationary zero mode.")
    Q = S * np.sqrt(pi)[None, :] / np.sqrt(pi)[:, None]
    offdiag = Q.copy()
    np.fill_diagonal(offdiag, 0)
    if offdiag.min() < -tol or np.max(abs(Q.sum(axis=1))) > tol:
        raise ValueError("Reconstructed matrix is not a rate generator.")
    rates = -vals[:-1]
    ia, ib = int(np.argmin(rates)), int(np.argmax(rates))
    a, b = rates[ia], rates[ib]
    if b - a <= tol * max(1, b):
        raise ValueError("One nonzero decay rate: F81 pair data leave a population/time fibre; supply a triple.")
    coords = np.array([U.T @ A @ U for A in As])
    diagonal = np.array([np.diag(C) for C in coords])
    if max(np.max(abs(C - np.diag(np.diag(C)))) for C in coords) > tol:
        raise ValueError("Observed matrices do not share the reconstructed spectral decomposition.")
    da, db = diagonal[0, ia], diagonal[0, ib]
    if not (0 < da < 1 and 0 < db < 1):
        raise ValueError("Nonstationary modes must lie strictly between zero and one.")
    target = np.log(db) - (b / a) * np.log(da)
    upper = (1 / da - 1) / a
    g = lambda th: (b / a) * np.log1p(a * th) - np.log1p(b * th) - target
    upper_error = g(upper)
    if target <= 0 or upper_error < -tol:
        raise ValueError("Spectral contrast has no positive population solution with nonnegative age.")
    if upper_error <= 0:
        # At a zero age the solution is the endpoint. Verify the full model below.
        theta = float(upper)
    else:
        theta = float(brentq(g, 0.0, upper, xtol=1e-13, rtol=1e-13))
    ages = -(np.log(diagonal[:, ia]) + np.log1p(theta * a)) / (2 * a)
    if ages.min() < -tol:
        raise ValueError("A reconstructed age is negative.")
    ages = np.maximum(ages, 0.0)
    predictions = [pair_probability(pi, Q, theta, age) for age in ages]
    residual = float(np.max(abs(np.asarray(predictions) - np.asarray(pairs))))
    if residual > tol:
        raise ValueError("Pair data fail the full reconstructed model check.")
    return Reconstruction(pi, Q, theta, ages, residual)


def reconstruct_f81(pair12, pair13, triple123, *, tol=1e-8):
    """Closed inverse for an F81 triple ((1,2),3), including equal pair ages.

    pair12 and pair13 must be the corresponding marginals of triple123.
    A nonzero third contrast is required (automatic for >=3 positive states).
    This checks moments and pair probabilities; it is not a full empirical fit.
    """
    pi, _, _ = _checked_pairs([pair12, pair13], tol)
    T = np.asarray(triple123, float)
    k = len(pi)
    if T.shape != (k, k, k) or not np.isfinite(T).all() or T.min() < -tol:
        raise ValueError("Expected a finite nonnegative k-by-k-by-k probability tensor.")
    if (abs(T.sum() - 1) > tol or np.max(abs(T.sum(axis=2) - pair12)) > tol
            or np.max(abs(T.sum(axis=1) - pair13)) > tol
            or np.max(abs(T.sum(axis=0) - pair13)) > tol):
        raise ValueError("Triple and supplied pair marginals disagree with the cherry ordering.")
    i = int(np.argmin(pi))
    f = np.eye(k)[i] - pi[i]
    m2, m3 = np.dot(pi, f**2), np.dot(pi, f**3)
    if abs(m3) <= tol:
        raise ValueError("No usable third indicator contrast; binary symmetric case is excluded.")
    x = float(f @ pair12 @ f / m2)
    y = float(f @ pair13 @ f / m2)
    m = float(np.einsum("abc,a,b,c->", T, f, f, f) / m3)
    if min(x, y, m) <= 0:
        raise ValueError("The three normalized moments must be positive.")
    R = x * y**2 / m**2
    if R <= 1:
        raise ValueError("A positive population requires R > 1.")
    z = 2 * (R - 1 + np.sqrt(R * (R - 1)))
    lam = 1 / (1 - np.dot(pi, pi))
    theta = z / lam
    ages = -(np.log([x, y]) + np.log1p(z)) / (2 * lam)
    if ages.min() < -tol or ages[0] > ages[1] + tol:
        raise ValueError("The supplied cherry ordering or nonnegative-age condition fails.")
    ages = np.maximum(ages, 0.0)
    Q = lam * (np.tile(pi, (k, 1)) - np.eye(k))
    residual = float(max(np.max(abs(pair_probability(pi, Q, theta, age) - P))
                         for age, P in zip(ages, [pair12, pair13])))
    if residual > tol:
        raise ValueError("Pair marginals are not explained by the recovered F81 model.")
    return Reconstruction(pi, Q, float(theta), ages, residual)


if __name__ == "__main__":
    pi = np.array([.1, .2, .3, .4])
    exchange = np.array([[0, 1, 2, 3], [1, 0, 4, 2], [2, 4, 0, 1], [3, 2, 1, 0]], float)
    Q = exchange * pi[None, :]
    np.fill_diagonal(Q, -Q.sum(axis=1))
    Q /= -np.dot(pi, np.diag(Q))
    ans = reconstruct_reversible([pair_probability(pi, Q, .7, t) for t in [.3, .9]])
    print({"theta": ans.theta, "ages": ans.ages.tolist(), "residual": ans.residual})
