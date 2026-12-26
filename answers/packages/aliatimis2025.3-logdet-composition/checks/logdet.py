"""Coherent nonstationary MSC logDet frequencies and locus bias correction."""

import numpy as np
from scipy.linalg import expm, solve_sylvester


def root_frequencies(generator, distribution, coalescence):
    """Pair frequencies for two lineages entering a stationary root population."""
    generator = np.asarray(generator, dtype=float)
    distribution = np.asarray(distribution, dtype=float)
    if coalescence <= 0 or not np.allclose(distribution @ generator, 0):
        raise ValueError("use a stationary root distribution and positive root coalescence")
    shifted = generator - (coalescence / 2) * np.eye(len(distribution))
    return solve_sylvester(shifted.T, shifted, -coalescence * np.diag(distribution))


def propagate(distribution, joint, generator, coalescence, duration):
    """Propagate one-lineage composition and two-lineage frequencies down an epoch."""
    distribution = np.asarray(distribution, dtype=float)
    joint = np.asarray(joint, dtype=float)
    generator = np.asarray(generator, dtype=float)
    if coalescence < 0 or duration < 0:
        raise ValueError("nonnegative rates and durations are required")
    q = len(distribution)
    identity = np.eye(q)
    linear = np.zeros((q + q*q, q + q*q))
    linear[:q, :q] = generator.T
    linear[q:, q:] = (
        np.kron(generator.T, identity) + np.kron(identity, generator.T)
        - coalescence * np.eye(q*q)
    )
    for i in range(q):
        linear[q + i*(q+1), i] = coalescence
    evolved = expm(duration * linear) @ np.concatenate((distribution, joint.ravel()))
    return evolved[:q], evolved[q:].reshape(q, q), expm(duration * generator)


def normalized_logdet(joint):
    """Marginal-normalized logDet using the conventional alphabet-size scaling."""
    joint = np.asarray(joint, dtype=float)
    sign, logdet = np.linalg.slogdet(joint)
    row = joint.sum(axis=1)
    column = joint.sum(axis=0)
    if sign != 1 or np.min(row) <= 0 or np.min(column) <= 0:
        raise ValueError("the determinant and all marginal entries must be positive")
    return (-logdet + (np.log(row).sum() + np.log(column).sum()) / 2) / len(joint)


def bias_corrected_loci(loci, floor=1e-7):
    """Return (plugin, leading-bias-corrected); use a zero extension at the cutoff.

    loci has one normalized alphabet-by-alphabet frequency table per independent locus.
    The cutoff should be held fixed strictly inside the true determinant domain.
    """
    loci = np.asarray(loci, dtype=float)
    if loci.ndim != 3 or loci.shape[1] != loci.shape[2] or len(loci) < 2:
        raise ValueError("expected at least two square frequency tables")
    if floor <= 0 or not np.isfinite(loci).all() or (loci < 0).any():
        raise ValueError("expected a positive cutoff and valid frequencies")
    if not np.allclose(loci.sum(axis=(1, 2)), 1):
        raise ValueError("each locus must be normalized to total frequency one")
    mean = loci.mean(axis=0)
    sign, _ = np.linalg.slogdet(mean)
    row = mean.sum(axis=1)
    column = mean.sum(axis=0)
    smallest = np.linalg.svd(mean, compute_uv=False)[-1]
    if sign != 1 or min(smallest, row.min(), column.min()) <= floor:
        return 0., 0.
    centered = loci - mean
    inverse_product = np.linalg.solve(mean, centered)
    curvature = np.einsum('mij,mji->m', inverse_product, inverse_product)
    curvature -= np.sum((centered.sum(axis=2) / row) ** 2, axis=1) / 2
    curvature -= np.sum((centered.sum(axis=1) / column) ** 2, axis=1) / 2
    plugin = normalized_logdet(mean)
    correction = curvature.sum() / (2 * len(mean) * len(loci) * (len(loci)-1))
    return plugin, plugin - correction
