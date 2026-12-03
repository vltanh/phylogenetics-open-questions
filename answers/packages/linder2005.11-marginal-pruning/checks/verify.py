"""Exact comparison of grouped spectral pruning with two direct calculations."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def histograms(m, r):
    if r == 1:
        return [(m,)]
    return [(a, *rest) for a in range(m + 1) for rest in histograms(m - a, r - 1)]


def coefficients(matrix, row):
    """Coefficients of the product of the row's linear forms."""
    r = len(matrix)
    current = {(0,) * r: Q(1)}
    for a, count in enumerate(row):
        for _ in range(count):
            new = defaultdict(Q)
            for index, value in current.items():
                for b, weight in enumerate(matrix[a]):
                    target = tuple(x + (i == b) for i, x in enumerate(index))
                    new[target] += value * weight
            current = new
    return current


def change_basis(values, profiles, matrices):
    for i, matrix in enumerate(matrices):
        values = {
            h: sum(matrix[h[i]][d] * values[h[:i] + (d,) + h[i+1:]]
                   for d in profiles[i])
            for h in values
        }
    return values


def compressed(parent, observations, pi, basis, inverse, eigenvalues, moments, clipping=False):
    children = [[] for _ in range(len(parent) + 1)]
    for v, u in enumerate(parent, 1):
        children[u].append(v)
    observed = tuple(observations)
    classes = defaultdict(list)
    for j, col in enumerate(zip(*(observations[v] for v in observed))):
        classes[col].append(j)
    columns = list(classes)
    sizes = [len(classes[col]) for col in columns]
    r = len(pi)
    profiles = [histograms(m, r) for m in sizes]
    tuples = list(product(*profiles))
    coeff_basis = [{row: coefficients(basis, row) for row in hs} for hs in profiles]
    coeff_inverse = [{row: coefficients(inverse, row) for row in hs} for hs in profiles]
    sums = {h: sum(a*b for c in h for a, b in zip(c, eigenvalues)) for h in tuples}

    def descend(v):
        values = {
            h: Q(v not in observations or all(
                h[i][col[observed.index(v)]] == sizes[i]
                for i, col in enumerate(columns)))
            for h in tuples
        }
        for u in children[v]:
            spectral = change_basis(descend(u), profiles, coeff_inverse)
            edge = change_basis({h: value*moments[u-1](sums[h])
                                 for h, value in spectral.items()}, profiles, coeff_basis)
            values = {h: val*(max(Q(0), min(Q(1), edge[h])) if clipping else edge[h])
                      for h, val in values.items()}
        return values

    def root_weight(h):
        return prod(Q(factorial(size), prod(factorial(a) for a in c))
                    * prod(q**a for q, a in zip(pi, c))
                    for c, size in zip(h, sizes))

    return sum(root_weight(h)*v for h, v in descend(0).items())


def conditional_site(parent, columns, pi, fidelities):
    def edge(u, a, b):
        return pi[b] + ((a == b) - pi[b])*fidelities[u-1]

    def message(v, a):
        prob = Q(v not in columns or columns[v] == a)
        for u, p in enumerate(parent, 1):
            if p == v:
                prob *= sum(edge(u, a, b)*message(u, b) for b in range(len(pi)))
        return prob

    return sum(q*message(0, a) for a, q in enumerate(pi))


def direct_mixture(parent, observations, pi, supports):
    sites = [dict(zip(observations, col)) for col in zip(*observations.values())]
    return sum(prod(weight for _, weight in choice)
               * prod(conditional_site(parent, col, pi, tuple(x for x, _ in choice))
                      for col in sites)
               for choice in product(*supports))


def direct_polynomial(parent, observations, pi, moment):
    m = len(next(iter(observations.values())))
    seqs = list(product(range(len(pi)), repeat=m))

    def integrated_edge(x, y):
        coefficients = [Q(1)]
        for a, b in zip(x, y):
            nxt = [Q(0)]*(len(coefficients) + 1)
            for j, c in enumerate(coefficients):
                nxt[j] += c*pi[b]
                nxt[j+1] += c*((a == b) - pi[b])
            coefficients = nxt
        return sum(c*moment(j) for j, c in enumerate(coefficients))

    kernel = {(x, y): integrated_edge(x, y) for x, y in product(seqs, repeat=2)}
    subtree = {}
    for v in range(len(parent), -1, -1):
        subtree[v] = {}
        for x in seqs:
            factors = (sum(kernel[x, y]*subtree[u][y] for y in seqs)
                       for u, p in enumerate(parent, 1) if p == v)
            subtree[v][x] = Q(v not in observations or observations[v] == x)*prod(factors)
    return sum(prod(pi[a] for a in x)*subtree[0][x] for x in seqs)


def run():
    parent = (0, 0, 1, 1)
    models = [
        ((Q(1, 3), Q(2, 3)), ((1, 2), (1, -1)), ((Q(1, 3), Q(2, 3)), (Q(1, 3), Q(-1, 3)))),
        ((Q(1, 4),)*4,
         tuple(tuple((-1)**((a & b).bit_count()) for b in range(4)) for a in range(4)),
         tuple(tuple(Q((-1)**((a & b).bit_count()), 4) for b in range(4)) for a in range(4))),
    ]
    supports = [((Q(1, e+3), Q(1, 3)), (Q(e+2, 7), Q(2, 3))) for e in range(4)]
    discrete = [lambda j, s=s: sum(w*x**j for x, w in s) for s in supports]
    checks = 0
    for pi, basis, inverse in models:
        r = len(pi)
        eigs = (0,) + (1,)*(r - 1)
        for codes in product(range(r), repeat=3):
            obs = {2: (codes[0], codes[0], (codes[0]+1) % r),
                   3: (codes[1], codes[1], codes[1]),
                   4: (codes[2], codes[2], 0)}
            expected = direct_mixture(parent, obs, pi, supports)
            actual = compressed(parent, obs, pi, basis, inverse, eigs, discrete)
            assert actual == expected
            gap = Q(1, 10**5)
            perturbed = [lambda j, f=f, e=e: f(j) + (-1)**(j+e)*gap
                         for e, f in enumerate(discrete)]
            approximate = compressed(parent, obs, pi, basis, inverse, eigs, perturbed, clipping=True)
            assert abs(actual-approximate) <= len(parent)*gap
            checks += 1
        obs = {2: (0, 0, 1), 3: (1, 1, 0), 4: (0, 0, 0)}
        jc_moment = lambda j: Q(10)/(10+Q(4, 3)*j)
        assert compressed(parent, obs, pi, basis, inverse, eigs, [jc_moment]*4) == (
            direct_polynomial(parent, obs, pi, jc_moment))
        checks += 1
    print(f"Verified {checks} exact likelihood comparisons and {checks-2} clipping bounds.")


if __name__ == "__main__":
    run()
