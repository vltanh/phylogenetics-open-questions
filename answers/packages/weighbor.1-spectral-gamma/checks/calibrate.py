"""Initial-stage Weighbor Add and its empirical JC69 calibration."""
from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class AddCalibration:
    add: float
    lambda_max: float
    gamma: float
    gamma_clipped_at_one: float
    spectrum: tuple[float, ...]


def jc_variance(length):
    return (3 / 16) * (np.expm1(8 * length / 3) + 2 * np.expm1(4 * length / 3))


def nonadditive_covariance(a, b, overlap):
    lower = np.expm1(4 * a / 3) + np.expm1(4 * b / 3)
    upper = np.expm1(8 * a / 3) + np.expm1(8 * b / 3)
    return (3 / 16) * (upper * np.expm1(8 * overlap / 3)
                       + 2 * lower * np.expm1(4 * overlap / 3))


def standardized_spectrum(covariance, v):
    scale = 1 / np.sqrt(v)
    direction = scale / np.linalg.norm(scale)
    projection = np.eye(len(v)) - np.outer(direction, direction)
    standardized = scale[:, None] * covariance * scale[None, :]
    projected = projection @ standardized @ projection
    # The fitted intercept accounts for the first, theoretically zero eigenvalue.
    return np.maximum(np.linalg.eigvalsh((projected + projected.T) / 2)[1:], 0)


def fit_pair(alignment, i, j):
    """Accept a taxon-by-site array encoded with four common nucleotide labels."""
    x = np.asarray(alignment)
    if x.ndim != 2 or len(x) < 4 or x.shape[1] < 2:
        raise ValueError("Require at least four taxa and two aligned sites.")
    if not 0 <= i < len(x) or not 0 <= j < len(x) or i == j:
        raise ValueError("The two candidate taxa must be distinct valid row indices.")
    if not np.issubdtype(x.dtype, np.integer) or np.any((x < 0) | (x > 3)):
        raise ValueError("Encode the four ungapped nucleotides with integers 0 to 3.")
    other = [k for k in range(len(x)) if k not in (i, j)]
    mismatch_i = x[i] != x[other]
    mismatch_j = x[j] != x[other]
    pi, pj = mismatch_i.mean(axis=1), mismatch_j.mean(axis=1)
    phi_i, phi_j = 1 - 4 * pi / 3, 1 - 4 * pj / 3
    phi_ij = 1 - 4 * np.mean(x[i] != x[j]) / 3
    if min(phi_i.min(), phi_j.min(), phi_ij) <= 0:
        raise ValueError("The required JC69 distances must be finite.")
    di, dj = -0.75 * np.log(phi_i), -0.75 * np.log(phi_j)
    dij = -0.75 * np.log(phi_ij)
    ai = np.clip((di + dij - dj) / 2, 0, di)
    aj = np.clip((dj + dij - di) / 2, 0, dj)
    v = nonadditive_covariance(ai, 0, di - ai) + nonadditive_covariance(aj, 0, dj - aj)
    if np.any(v <= 0):
        raise ValueError("The Weighbor nonadditive weights must be positive.")
    delta = di - dj
    weighted_center = np.average(delta, weights=1 / v)
    add = 0.5 * x.shape[1] * np.sum((delta - weighted_center) ** 2 / v)
    influence_i = (mismatch_i - pi[:, None]) / phi_i[:, None]
    influence_j = (mismatch_j - pj[:, None]) / phi_j[:, None]
    contrast = influence_i - influence_j
    covariance = contrast @ contrast.T / x.shape[1]
    spectrum = standardized_spectrum(covariance, v)
    largest = float(spectrum[-1])
    if largest <= 0:
        raise ValueError("The estimated additivity contrast has zero variance.")
    gamma = 1 / largest
    return AddCalibration(float(add), largest, gamma, min(1, gamma), tuple(map(float, spectrum)))
