"""Numerical site-score covariance for fixed JC69 fitting histories."""
from collections.abc import Callable
from dataclasses import dataclass
from itertools import product

import numpy as np
from scipy.optimize import minimize, root

Array = np.ndarray
Messages = Callable[[Array], Array]


@dataclass(frozen=True)
class Fit:
    """A one- or three-length fit and its incoming likelihood vectors."""

    messages: Messages
    initial: Array


def jc(lengths, order=0):
    """Transition matrices or their first two branch-length derivatives."""
    same = np.eye(4) - 0.25
    decay = np.exp(-4 * np.asarray(lengths)[..., None, None] / 3)
    tangents = decay * same * (-4 / 3) ** order
    return 0.25 + tangents if order == 0 else tangents


def partials(lengths, messages):
    return np.einsum("bac,bsc->bsa", jc(lengths), messages)


def likelihood(lengths, messages):
    return partials(lengths, messages).prod(axis=0).mean(axis=-1)


def site_score(lengths, messages):
    """One row per full alignment pattern, with no local-pattern resampling."""
    incoming = partials(lengths, messages)
    incoming_derivative = np.einsum("bac,bsc->bsa", jc(lengths, 1), messages)
    per_site = incoming.prod(axis=0).mean(axis=-1)
    if np.any(per_site <= 0):
        raise ValueError("log likelihood requires positive pattern probabilities")
    score = np.empty((per_site.size, len(lengths)))
    for branch in range(len(lengths)):
        other = np.delete(incoming, branch, axis=0).prod(axis=0)
        score[:, branch] = (other * incoming_derivative[branch]).mean(axis=-1) / per_site
    return score


def evaluate_scores(fit, lengths, previous):
    messages = fit.messages(previous)
    if len(lengths) == 3:
        return site_score(lengths, messages)
    moved = np.einsum("ac,sc->sa", jc(lengths[0]), messages[1])
    derivative = np.einsum("ac,sc->sa", jc(lengths[0], 1), messages[1])
    denominator = (messages[0] * moved).mean(axis=-1)
    if np.any(denominator <= 0):
        raise ValueError("log likelihood requires positive pattern probabilities")
    return ((messages[0] * derivative).mean(axis=-1) / denominator)[:, None]


def evaluate_probabilities(fit, lengths, previous):
    messages = fit.messages(previous)
    if len(lengths) == 3:
        return likelihood(lengths, messages)
    moved = np.einsum("ac,sc->sa", jc(lengths[0]), messages[1])
    return (messages[0] * moved).mean(axis=-1)


def fit_history(steps, counts):
    """Fit a caller-supplied history, rejecting non-interior numerical solutions."""
    counts = np.asarray(counts, dtype=float)
    if counts.ndim != 1 or np.any(counts < 0) or not np.all(np.isfinite(counts)):
        raise ValueError("expected finite nonnegative pattern counts")
    if counts.sum() <= 0:
        raise ValueError("alignment is empty")
    frequencies = counts / counts.sum()
    previous = np.empty(0)
    for step in steps:
        def objective(lengths):
            probabilities = evaluate_probabilities(step, lengths, previous)
            return -(frequencies @ np.log(probabilities)), -(
                frequencies @ evaluate_scores(step, lengths, previous)
            )

        lower, upper = 1e-5, 4.0
        result = minimize(
            objective, step.initial, jac=True, bounds=[(lower, upper)] * len(step.initial),
            method="L-BFGS-B", options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 300},
        )
        stationary = root(
            lambda lengths: frequencies @ evaluate_scores(step, lengths, previous),
            result.x, tol=1e-9,
        )
        fitted = stationary.x
        residual = frequencies @ evaluate_scores(step, fitted, previous)
        if (np.linalg.norm(residual, ord=np.inf) > 3e-9
                or np.any(fitted <= lower + 1e-6) or np.any(fitted >= upper - 1e-6)):
            raise ValueError(f"could not verify an interior stationary fit: {stationary.message}")
        previous = np.concatenate((previous, fitted))
    return previous


def jacobian(function, points, step=1e-5):
    """Centered coordinate differences of a vector function."""
    if len(points) == 0:
        return np.empty((len(function(points)), 0))
    shifts = np.eye(len(points)) * step
    return np.column_stack([
        (function(points + shift) - function(points - shift)) / (2 * step)
        for shift in shifts
    ])


def history_influence(steps, estimates, counts, *, propagate=True):
    """Solve the triangular response for all aligned patterns at once."""
    frequencies = counts / np.sum(counts)
    influence = np.empty((len(frequencies), 0))
    offset = 0
    for step in steps:
        stop = offset + len(step.initial)
        lengths, previous = estimates[offset:stop], estimates[:offset]
        scores = evaluate_scores(step, lengths, previous)
        centered = scores - frequencies @ scores
        diagonal = -jacobian(
            lambda z: frequencies @ evaluate_scores(step, z, previous), lengths
        )
        if np.linalg.eigvalsh((diagonal + diagonal.T) / 2)[0] <= 1e-7:
            raise ValueError("singular or indefinite own-block score derivative")
        if propagate and offset:
            upstream = jacobian(
                lambda z: frequencies @ evaluate_scores(step, lengths, z), previous
            )
            centered = centered + influence @ upstream.T
        response = np.linalg.solve(diagonal, centered.T).T
        influence = np.column_stack((influence, response))
        offset = stop
    return influence


def contrast_covariance(rows, counts):
    """Asymptotic covariance for sqrt(n) scale using shared whole-site rows."""
    frequencies = counts / np.sum(counts)
    centered = rows - frequencies @ rows
    return centered.T @ (frequencies[:, None] * centered)


def additivity(distances, distance_rows, differences, counts):
    """The GLS Add statistic in an independent mean-zero contrast basis."""
    contrast = differences @ distances
    covariance = contrast_covariance(distance_rows @ differences.T, counts)
    if np.linalg.eigvalsh(covariance)[0] <= 1e-10:
        raise ValueError("additivity contrasts have singular covariance")
    return float(np.sum(counts) * contrast @ np.linalg.solve(covariance, contrast))


def positivity(distances, distance_rows, quartet, counts):
    """Unconstrained GLS combination of the two equivalent quartet lengths."""
    values = quartet @ distances
    covariance = contrast_covariance(distance_rows @ quartet.T, counts)
    if np.linalg.eigvalsh(covariance)[0] <= 1e-10:
        raise ValueError("positivity contrasts have singular covariance")
    inverse_one = np.linalg.solve(covariance, np.ones(2))
    weights = inverse_one / inverse_one.sum()
    length = weights @ values
    variance = 1.0 / inverse_one.sum() / np.sum(counts)
    return float(length), float(variance), weights


def leaf_messages(patterns):
    """Row-major one-hot conditional likelihoods, per leaf and site pattern."""
    return np.eye(4)[patterns].transpose(1, 0, 2)


def jc_five_tip_patterns():
    """Full iid pattern law on a synthetic five-tip tree with a true cherry."""
    patterns = np.array(tuple(product(range(4), repeat=5)))
    leaves = leaf_messages(patterns)
    internal = partials(np.array([0.18, 0.32]), leaves[:2]).prod(axis=0)
    middle = partials(np.array([0.28, 0.12]), np.stack((internal, leaves[2]))).prod(axis=0)
    last = np.stack((middle, leaves[3], leaves[4]))
    law = likelihood(np.array([0.20, 0.30, 0.42]), last)
    return patterns, leaves, law
