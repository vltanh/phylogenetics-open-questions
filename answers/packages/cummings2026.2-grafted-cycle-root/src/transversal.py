"""Decode exact quintet probabilities in the fixed-order five-cycle model."""

from fractions import Fraction


def reflect(u):
    """Exchange B with E and C with D, preserving one-based indexing."""
    return tuple(u[i] for i in (0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 13, 14, 15))


def coordinates(u):
    """Affine forms on Table 1 coordinates indexed from 1."""
    return (
        18*(u[10]-u[11]),
        3*u[10]-3*u[11]-3*u[15]+9*u[6]+6*u[8]+3*u[9],
        3*(u[10]+u[15]+u[3]+u[6]+u[8]),
        u[1]+2*u[13]+4*u[15]+2*u[3]-6*u[6]-u[8]-2*u[9],
        3*u[10]-3*u[11]-3*u[15]+12*u[6]+6*u[8],
        3*(u[13]+u[15]-u[6]-u[9]),
        15*(-u[10]+u[11]+u[15]),
        -3*u[10]+3*u[11]+15*u[15],
        15*(u[10]-u[11]+u[15]),
    )


def root_response(probabilities):
    """Return archive index and, for a pendant, sixth-power attenuation.

    Accepts exact rational probabilities in the five-cycle image, ordered by
    the cherry pairs of Table 1. The model promise is essential. This rule
    does not test image membership or threshold empirical probabilities.
    """
    probabilities = tuple(probabilities)
    if any(isinstance(x, float) for x in probabilities):
        raise TypeError("exact rational inputs required")
    u = (0, *map(Fraction, probabilities))
    if len(u) != 16 or sum(u) != 1 or min(u[1:]) <= 0:
        raise ValueError("expected positive probabilities in Table 1 order")
    forward, reverse = u[10]-u[11], u[3]-u[2]
    if forward and reverse:
        raise ValueError("the two contrasts cannot both be nonzero")
    if not forward and not reverse:
        return 6, None
    s, a, b, c, d, f, k, g, w = coordinates(u if forward else reflect(u))
    if s < 0:
        return (1 if forward else 2), w/g
    y = (d-a)/(b-1)
    n = a-y
    t = c+n
    x = (f+n)/t
    residual = n-b*t*x**3
    if residual < 0:
        return (4 if forward else 8), None
    if residual > 0:
        return (5 if forward else 7), None
    return (0 if forward else 3), k/(b*x**3*(t+b**2*x**3*y))
