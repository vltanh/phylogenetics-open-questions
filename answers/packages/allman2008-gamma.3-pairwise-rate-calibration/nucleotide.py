"""Moment coordinates for stationary HKY85, T92 and TN93 nucleotide generators."""
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import lsq_linear

NAMED = ("hky85", "t92", "tn93")


def frequencies(counts, model, alphabet):
    pi = counts / np.sum(counts)
    if model in NAMED:
        if set(alphabet) != set("ACGT") or len(alphabet) != 4:
            raise ValueError("HKY85, T92 and TN93 require an alphabet permutation of ACGT")
        if model == "t92":
            gc = pi[alphabet.index("G")] + pi[alphabet.index("C")]
            pi = np.array([gc/2 if x in "GC" else (1-gc)/2 for x in alphabet])
    if np.any(pi <= 0):
        raise ValueError("positive estimated stationary frequencies are required")
    return pi


def contrast_basis(pi, model, alphabet):
    """Orthonormal columns in stationary-whitened coordinates."""
    if model not in NAMED:
        return null_space(np.sqrt(pi)[None, :])
    a, c, g, t = map(alphabet.index, "ACGT")
    pur, pyr = pi[a] + pi[g], pi[c] + pi[t]
    cols = np.zeros((4, 3))
    cols[[a, g], 0] = pyr
    cols[[c, t], 0] = -pur
    cols[[a, g], 1] = [pi[g], -pi[a]]
    cols[[c, t], 2] = [pi[t], -pi[c]]
    cols *= np.sqrt(pi)[:, None]
    return cols / np.linalg.norm(cols, axis=0)


def named_channels(reduced, model):
    values = reduced.diagonal().copy()
    if model == "t92":
        values[1:] = values[1:].mean()
    return values


def integrated_named_generator(decays, pi, model, alphabet):
    """Fit integrated exchangeabilities to three additive contrast lengths."""
    a, c, g, t = map(alphabet.index, "ACGT")
    pur, pyr = pi[a] + pi[g], pi[c] + pi[t]
    design = np.array([[1., 0., 0.], [pyr, pur, 0.], [pur, 0., pyr]])
    if model != "tn93":
        design = np.column_stack((design[:, 0], design[:, 1:].sum(axis=1)))
    # A positive transversion rate connects both nucleotide classes.
    lower = np.zeros(design.shape[1])
    lower[0] = 1e-12
    fit = lsq_linear(design, decays, bounds=(lower, np.inf))
    if not fit.success:
        raise ValueError("nucleotide exchangeability fit did not converge")
    beta, ar, ay = fit.x[0], fit.x[1], fit.x[-1]
    exchange = np.full((4, 4), beta)
    exchange[a, g] = exchange[g, a] = ar
    exchange[c, t] = exchange[t, c] = ay
    q = exchange * pi[None, :]
    np.fill_diagonal(q, 0.)
    np.fill_diagonal(q, -q.sum(axis=1))
    fitted = design @ fit.x
    params = ({"kappa_AG": ar/beta, "kappa_CT": ay/beta}
              if model == "tn93" else {"kappa": ar/beta})
    if model == "t92":
        params["gc_fraction"] = pi[g] + pi[c]
    return q, fitted, params


def named_generator(decays, pi, model, alphabet, reference_channel=None):
    """Normalize a fitted generator and recover lengths in expected substitutions."""
    q, fitted, params = integrated_named_generator(decays, pi, model, alphabet)
    reference = fitted.min() if reference_channel is None else fitted[reference_channel]
    relative = q / reference
    mean_rate = float(-pi @ relative.diagonal())
    return relative/mean_rate, mean_rate, params
