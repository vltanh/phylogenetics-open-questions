"""Neyman's symmetric clock triplet: exact membership, conditional tests, and population inversion."""

from fractions import Fraction
from math import comb, factorial, prod, sqrt, log


def cells(u, a, b, outgroup=0):
    """Probability order: all different, odd taxa 0,1,2, all equal."""
    if not 0 <= u <= Fraction(1, 2) or not 0 <= a <= b <= 1 or outgroup not in range(3):
        raise ValueError("invalid compactified clock parameter")
    H = u + (1 - u) * b * b
    D = u + (1 - u) * a * a
    J = u * H + (D - u) * (2 * u + (1 - 2 * u) * b)
    odd = [(H if i == outgroup else D) - J for i in range(3)]
    return tuple([1 - sum(odd) - J] + odd + [J])


def predictive(counts):
    check_counts(counts)
    return Fraction(24 * prod(factorial(c) for c in counts), factorial(sum(counts) + 4))


def check_counts(counts):
    if len(counts) != 5 or any(not isinstance(c, int) or c < 0 for c in counts):
        raise ValueError("five nonnegative integer cell counts are required")


def retains(counts, states, a, b, outgroup, alpha=Fraction(1, 20)):
    """Point membership in the interior confidence region."""
    if not isinstance(states, int) or states < 2 or not 0 < alpha < 1:
        raise ValueError("provide an integer number of states >=2 and 0 < alpha < 1")
    check_counts(counts)
    p = cells(Fraction(1, states), a, b, outgroup)
    if not 0 < a < b < 1:
        return False
    return prod(v**c for v, c in zip(p, counts)) > alpha * predictive(counts)


def conditional_p(counts, outgroup):
    """Exact two-sided fair-split p-value at a prespecified sample size."""
    check_counts(counts)
    if outgroup not in range(3):
        raise ValueError("invalid outgroup")
    x, y = (counts[1 + i] for i in range(3) if i != outgroup)
    n = x + y
    return min(
        Fraction(1), Fraction(2 * sum(comb(n, k) for k in range(min(x, y) + 1)), 2**n)
    )


def topology_possible(counts, outgroup, alpha=Fraction(1, 20)):
    """Necessary condition for any parameters with this outgroup to belong to the joint region."""
    check_counts(counts)
    if outgroup not in range(3) or not 0 < alpha < 1:
        raise ValueError("invalid outgroup or level")
    n = sum(counts)
    if not n:
        return True
    p = [F / n for F in map(Fraction, counts)]
    i, j = [1 + k for k in range(3) if k != outgroup]
    p[i] = p[j] = (p[i] + p[j]) / 2
    return prod(x**c for x, c in zip(p, counts)) > alpha * predictive(counts)


def root_relation(u, H, D):
    return u * H + (D - u) * (2 * u + (1 - 2 * u) * sqrt((H - u) / (1 - u)))


def invert(H, D, J):
    """Continuous population inverse; the returned reciprocal is checked against integer s by the caller."""
    if not 0 < D <= H < 1:
        raise ValueError("outside positive finite-rate interior")
    lo, hi = 0.0, min(0.5, D)
    if not root_relation(hi, H, D) - 1e-14 <= J <= root_relation(lo, H, D) + 1e-14:
        raise ValueError("incompatible moment probabilities")
    for _ in range(80):
        mid = (lo + hi) / 2
        if root_relation(mid, H, D) > J:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    if u <= 0 or D <= u:
        raise ValueError("rate or state-count limit")
    a = sqrt((D - u) / (1 - u))
    b = sqrt((H - u) / (1 - u))
    return 1 / u, -(1 - u) * log(a), log(b) / log(a)


def cad_query(counts, outgroup, alpha=Fraction(1, 20)):
    """A Wolfram Language real quantifier-elimination query for the reciprocal state counts."""
    check_counts(counts)
    if outgroup not in range(3) or not 0 < alpha < 1:
        raise ValueError("invalid outgroup or level")
    threshold = alpha * predictive(counts)
    odd = ["(h-j)" if i == outgroup else "(z-j)" for i in range(3)]
    factors = ["(1-h-2*z+2*j)"] + odd + ["j"]
    likelihood = "*".join(f"{f}^{k}" for f, k in zip(factors, counts) if k) or "1"
    return (
        f"Reduce[0<u<=1/2 && Exists[{{a,b,h,z,j}},0<a<b<1 && "
        f"h==u+(1-u)*b^2 && z==u+(1-u)*a^2 && "
        f"j==u*h+(z-u)*(2*u+(1-2*u)*b) && "
        f"{likelihood}>{threshold.numerator}/{threshold.denominator}],u,Reals]"
    )
