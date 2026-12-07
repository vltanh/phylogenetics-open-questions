"""Evaluate the projection objective on simplex meshes (natural logarithms)."""
from itertools import combinations_with_replacement
from math import inf, log, prod


def compositions(n, d):
    if d == 1:
        yield (n,)
        return
    for a in range(n+1):
        for rest in compositions(n-a, d-1):
            yield (a, *rest)


def product_law(prob):
    return [prod(p if w & (1 << i) else 1-p
                                   for i, p in enumerate(prob)) for w in range(8)]


def projection(weights, mask):
    out = [0] * 8
    for w, value in enumerate(weights):
        out[w & mask] += value
    return out


def kl(q, p):
    return sum(v*log(v/w) for v,w in zip(q,p) if v)


def objective(q, prob, alpha):
    p = product_law(prob)
    return max(kl(projection(q,j),projection(p,j)) /
               sum(a for i,a in enumerate(alpha) if j & (1<<i))
               for j in range(1,8))


def grid_rate(prob, alpha, denominator):
    """Upper bound on I(t) from a rational simplex grid; fixed triple of classes."""
    if len(prob) != 3 or len(alpha) != 3 or not all(0 < x < 1 for x in prob):
        raise ValueError('three interior coverage probabilities and three positive exponents required')
    if min(alpha) <= 0 or denominator < 1:
        raise ValueError('positive exponents and denominator required')
    return min(objective([x/denominator for x in counts]+[0], prob, alpha)
               for counts in compositions(denominator,7))


def grid_threshold(classes, denominator):
    """Lower grid estimate of c*, using one convex simplex problem per class triple."""
    if not classes:
        raise ValueError('at least one (coverage probability, size exponent) pair required')
    best = inf
    for t in combinations_with_replacement(classes, 3):
        p, a = zip(*t)
        best = min(best, grid_rate(p,a,denominator))
    return 1/best
