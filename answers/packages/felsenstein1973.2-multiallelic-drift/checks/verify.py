"""Compare the formulas with the exact Wright–Fisher transition on allele counts."""
from fractions import Fraction as F
from math import factorial, prod
from itertools import combinations_with_replacement


def frequencies_and_weights(p, m):
    k = len(p)
    for draws in combinations_with_replacement(range(k), m):
        counts = [draws.count(i) for i in range(k)]
        ways = factorial(m) // prod(factorial(c) for c in counts)
        weight = ways * prod(q**c for q, c in zip(p, counts))
        yield tuple(F(c, m) for c in counts), weight


def value(p, g):
    return sum(u * v * g[i][j] for i, u in enumerate(p) for j, v in enumerate(p))


def predicted(p, g, m):
    mu = value(p, g)
    effect = [sum(q * x for q, x in zip(p, row)) - mu for row in g]
    d = [[x - mu - effect[i] - effect[j] for j, x in enumerate(row)]
         for i, row in enumerate(g)]
    bias = sum(q * d[i][i] for i, q in enumerate(p))
    va = 2 * sum(q * a**2 for q, a in zip(p, effect))
    vd = value(p, [[x**2 for x in row] for row in d])
    cov = sum(q * a * (d[i][i] - bias) for i, (q, a) in enumerate(zip(p, effect)))
    diag = sum(q * (d[i][i] - bias)**2 for i, q in enumerate(p))
    variance = 2*va/m + 4*cov/m**2 + diag/m**3 + 2*(m-1)*vd/m**3
    return mu + bias/m, variance


def check(p, g, m):
    p = tuple(F(q) for q in p)
    mu = value(p, g)
    expected, variance = predicted(p, g, m)
    generation = dict(frequencies_and_weights(p, m))
    assert sum(generation.values()) == 1
    observed = sum(w*value(q, g) for q, w in generation.items())
    assert observed == expected
    assert sum(w*(value(q, g) - observed)**2 for q, w in generation.items()) == variance
    effects = [sum(q * x for q, x in zip(p, row)) - mu for row in g]
    d = [[x - mu - effects[i] - effects[j] for j, x in enumerate(row)]
         for i, row in enumerate(g)]
    D = sum(q*d[i][i] for i, q in enumerate(p))
    Vc = sum(q*(d[i][i]-D)**2 for i, q in enumerate(p))
    Vd = value(p, [[x*x for x in row] for row in d])
    projection = sum(w*m*(value(q, g) - mu - 2*sum(a*b for a, b in zip(effects, q)))**2
                     for q, w in generation.items())
    assert projection == (D**2 + Vc/m + 2*(1-F(1,m))*Vd)/m
    homo = sum(q * g[i][i] for i, q in enumerate(p))
    for t in (2, 3):
        following = {}
        for parent, weight in generation.items():
            for child, w in frequencies_and_weights(parent, m):
                following[child] = following.get(child, 0) + weight*w
        generation = following
        assert sum(w*value(q, g) for q, w in generation.items()) == (
            homo + (1 - F(1, m))**t * (mu - homo))


if __name__ == "__main__":
    count = 0
    for p, g in [
        (["1"], [[7]]),
        (["1/2", "1/2"], [[0, 1], [1, 0]]),
        (["2/3", "1/3", 0], [[4, 2, -3], [2, -7, 1], [-3, 1, 8]]),
        (["1/6", "1/3", "1/2"], [[0, 2, 1], [2, 0, -1], [1, -1, 2]]),
        (["1/3", "1/6", "1/2"], [[2, 3, 4], [3, 4, 5], [4, 5, 6]]),
        (["1/10", "1/5", "3/10", "2/5"],
         [[1, 2, -3, 5], [2, 8, 4, 0], [-3, 4, 4, 1], [5, 0, 1, 7]]),
    ]:
        for m in range(1, 6):
            check(p, g, m)
            count += 1
    print(f"{count} exact moment, projection error and three-generation checks passed.")
