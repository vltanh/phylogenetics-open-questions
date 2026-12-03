"""Exact projection for the collapsed quartet and rational short-edge certificate."""
from fractions import Fraction as Q
from itertools import combinations, product

STATES = tuple(product((1, -1), repeat=3))
PAIRS = tuple(combinations(range(4), 2))
PREFERRED = frozenset((0, 3))


def from_moments(moments, fourth):
    rows = {}
    for s, t, z in STATES:
        x = (1, z, z * t, s)
        rows[s, t, z] = (
            1 + sum(moments[i, j] * x[i] * x[j] for i, j in PAIRS)
            + fourth * s * t
        ) / 8
    return rows


def pure(split, pendant, interior):
    moments = {
        (i, j): pendant[i] * pendant[j] * (
            interior if (i in split) != (j in split) else 1
        )
        for i, j in PAIRS
    }
    fourth = pendant[0] * pendant[1] * pendant[2] * pendant[3]
    return from_moments(moments, fourth)


def folded_table(u, v, w):
    return {
        (s, t, z): (1 + u * (s + t) + w * s * t
                    + z * v * (1 + s) * (1 + t)) / 8
        for s, t, z in STATES
    }


def pair_table(law):
    return {(s, t): law[s, t, 1] + law[s, t, -1]
            for s, t in product((1, -1), repeat=2)}


def collapsed_projection(u, v, w):
    """Return the wrong pure law, its internal fidelity and a safe mutation bound."""
    u, v, w = map(Q, (u, v, w))
    if not 0 < v < u < 1 or not v * v <= w <= u * u:
        raise ValueError("Expected an admissible negatively associated pendant moment triple")
    source = folded_table(u, v, w)
    if min(source.values()) <= 0:
        raise ValueError("The collapsed law requires positive probabilities")
    fitted_cross = v * (1 + u) ** 2 / (1 + 2 * u + w)
    fitted = folded_table(u, fitted_cross, u * u)
    r = fitted_cross / u
    source_uv, fitted_uv = map(pair_table, (source, fitted))
    kappa = min(source_uv[key] / fitted_uv[key] for key in source_uv)
    lam = min(fitted.values())
    omega = (u * u - fitted_cross * fitted_cross) / 4
    far = kappa * lam * lam / 8
    safe = min(kappa * lam * omega / 4, far / (far + 1 / lam))
    return source, fitted, r, safe, kappa, omega
