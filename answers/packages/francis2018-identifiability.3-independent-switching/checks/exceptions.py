"""Exact univariate certificates for two anchored pair profiles.

An input maps each pair to a tuple of lengths, one per uniform resolution.
Polynomials are tuples of rational coefficients in increasing powers.
The output r, P covers every match by x = t**r with P(t) = 0. The constant
certificate 1 excludes a match. A root is only a candidate until all pair
equations have been tested against the same rival fidelity.
"""

from fractions import Fraction as Q
from itertools import zip_longest


def trim(coefficients):
    out = list(coefficients)
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def add(p, q, factor=1):
    return trim(a + factor*b for a, b in zip_longest(p, q, fillvalue=Q(0)))


def product(p, q):
    if not (p and q):
        return ()
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a*b
    return trim(out)


def mean_poly(lengths, scale=1):
    p = [Q(0)] * (1 + scale*max(lengths))
    for d in lengths:
        p[scale*d] += Q(1, len(lengths))
    return tuple(p)


def evaluate(p, t):
    result = Q(0)
    for a in reversed(p):
        result = result*t + a
    return result


def determinant(matrix):
    """Expand by row, sharing partial terms with the same set of columns."""
    partial = {0: (Q(1),)}
    for row in matrix:
        total = {}
        for columns, weight in partial.items():
            for j, p in enumerate(row):
                bit = 1 << j
                if not p or columns & bit:
                    continue
                inversions = (columns >> j).bit_count()
                mask = columns | bit
                total[mask] = add(total.get(mask, ()), product(weight, p), (-1)**inversions)
        partial = {s: w for s, w in total.items() if w}
    return partial.get((1 << len(matrix)) - 1, ())


def eliminate(left, b, d, e):
    """Eliminate y from E x**left = E y**e and y**b = E x**d.

    The high rows substitute q_k = D(X)**(k//b) q_(k%b).
    Use a singleton left profile for a deterministic anchor.
    """
    matrix = [[()] * b for _ in range(b)]
    D = mean_poly(d)
    powers = [(Q(1),)]
    for i in range(b):
        matrix[i][i] = mean_poly(left)
        for length in e:
            m, j = divmod(i + length, b)
            while len(powers) <= m:
                powers.append(product(powers[-1], D))
            matrix[i][j] = add(matrix[i][j], powers[m], Q(-1, len(e)))
    return determinant(matrix)


def anchor(profile):
    for i, lengths in profile.items():
        if lengths and len(set(lengths)) == 1:
            return i, lengths[0]
    raise ValueError("Each profile needs a deterministic pair.")


def certificate(F, G):
    """Compare distinct calibrated histories with positive resolved lengths."""
    if F.keys() != G.keys() or any(not ds or min(ds) <= 0 for M in (F, G) for ds in M.values()):
        raise ValueError("Use the same pairs and positive lengths.")
    i, a = anchor(F)
    j, b = anchor(G)
    d, e = F[j], G[i]
    if len(set(e)) > 1:
        return 1, eliminate((a,), b, d, e) or (Q(1),)
    c = e[0]
    for k in F:
        p = add(mean_poly(F[k], c), mean_poly(G[k], a), -1)
        if p:
            return c, p
    raise ValueError("The scaled length distributions coincide.")


def remainder(p, q):
    if not q:
        raise ZeroDivisionError("Zero polynomial divisor.")
    while len(p) >= len(q):
        shifted = (Q(0),) * (len(p) - len(q)) + q
        p = add(p, shifted, -p[-1]/q[-1])
    return p


def interior_roots(p):
    """Count distinct roots in (0,1) by Sturm variations at the inner limits."""
    if not p:
        raise ValueError("The zero polynomial has no finite root count.")
    derivative = tuple(i*a for i, a in enumerate(p) if i)
    sequence = [p]
    while derivative:
        p, derivative = derivative, tuple(-x for x in remainder(p, derivative))
        sequence.append(p)

    def variation(t, direction):
        signs = []
        for q in sequence:
            sign = 1
            while (value := evaluate(q, t)) == 0:
                q = tuple(i*a for i, a in enumerate(q) if i)
                sign *= direction
            signs.append(sign*value > 0)
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return variation(Q(0), 1) - variation(Q(1), -1)
