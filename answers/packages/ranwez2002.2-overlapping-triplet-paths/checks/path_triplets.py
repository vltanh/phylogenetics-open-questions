"""Local CFN triplet fits for an ordered leaf panel."""

from dataclasses import dataclass
import math

import numpy as np


@dataclass(frozen=True)
class Result:
    distance: float
    minimum_limb: float


def triplet_limbs(left, right, across):
    """Recover limbs in left, center, right order from the three distances."""
    return (
        (left + across - right) / 2,
        (left + right - across) / 2,
        (right + across - left) / 2,
    )


def relative_probabilities(left, right, across):
    """Class probabilities in (-1,-1), (-1,1), (1,-1), (1,1) order."""
    return np.array([
        (1 + s * left + t * right + s * t * across) / 4
        for s in (-1, 1)
        for t in (-1, 1)
    ])


def ordered_estimate(columns):
    """Fit each overlapping triplet and sum its contribution, or abstain."""
    columns = np.asarray(columns)
    if columns.ndim != 2 or columns.shape[0] == 0 or columns.shape[1] < 3:
        raise ValueError("supply a nonempty alignment with endpoints and at least one helper")
    if not np.all((columns == -1) | (columns == 1)):
        raise ValueError("observations must be signed binary states")
    adjacent = (columns[:, :-1] * columns[:, 1:]).mean(axis=0)
    skip_one = (columns[:, :-2] * columns[:, 2:]).mean(axis=0)
    if np.any(adjacent <= 0) or np.any(skip_one <= 0):
        return None
    close = -np.log(adjacent)
    across = -np.log(skip_one)
    minimum_limb = float(min(
        min(triplet_limbs(left, right, across_distance))
        for left, right, across_distance in zip(close, close[1:], across)
    ))
    if minimum_limb <= 0.0:
        return None
    return Result(float(across.sum() - close[1:-1].sum()), minimum_limb)


def sample_panel(segments, hairs, n, seed):
    """Draw independent abstract CFN columns with terminal hairs of length zero."""
    segments = np.asarray(segments)
    hairs = np.asarray(hairs)
    if len(hairs) != len(segments) + 1 or np.any(segments < 0) or np.any(hairs < 0):
        raise ValueError("invalid path and pendant lengths")
    rng = np.random.default_rng(seed)
    root = rng.choice([-1, 1], n).astype(np.int8)
    switches = np.where(rng.random((n, len(segments))) < (1 - np.exp(-segments)) / 2, -1, 1)
    hidden = np.column_stack((root, root[:, None] * np.cumprod(switches, axis=1)))
    leaf_flips = np.where(rng.random(hidden.shape) < (1 - np.exp(-hairs)) / 2, -1, 1)
    return (hidden * leaf_flips).astype(np.int8)


def lower_bound_kl(gap, shift):
    """Upper bound on one-site information for a fixed observed panel."""
    return (1 - math.exp(-shift)) ** 2 / (math.exp(2 * gap) - math.exp(-2 * shift))
