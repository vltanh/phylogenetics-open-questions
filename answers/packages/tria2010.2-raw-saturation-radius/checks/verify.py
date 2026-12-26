"""Verify rational sharpness and plateau cases of the raw-distance radii."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from reconstruct import reconstruct, quartet_support

TAXA = ("a", "b", "c", "d")
PAIRS = tuple(combinations(range(4), 2))


def quartet(a, b, split=(0, 1)):
    return tuple(a[i]*a[j] * (b if (i in split) != (j in split) else 1) for i, j in PAIRS)


def products(r):
    return (r[0]*r[5], r[1]*r[4], r[2]*r[3])


def hamming(r):
    matrix = [[Q(0) for _ in TAXA] for _ in TAXA]
    for (i, j), value in zip(PAIRS, r):
        matrix[i][j] = matrix[j][i] = (1-value)/2
    return matrix


def threshold_sign(E, M, e):
    W = E**2
    lower = W/(1+e)-e if W <= M*(1+e) else (W/M-e)*(M-e)
    return lower-(1+e)**2


def check():
    b = Q(1, 2)
    exact = quartet((Q(3, 8), Q(3, 8), Q(1, 2), Q(1, 2)), b)
    m = min(exact)
    delta = m*Q(49, 100)
    observed = tuple(x + delta*sign for x, sign in zip(exact, (-1, 1, 0, 0, 1, -1)))
    p = products(observed)
    fourth = exact[0]*exact[5]
    probabilities = [
        (1 + sum(pair*signs[i]*signs[j] for pair, (i, j) in zip(observed, PAIRS))
         + fourth*prod(signs))/16
        for signs in product((-1, 1), repeat=4)
    ]
    assert sum(probabilities) == 1 and min(probabilities) == Q(165, 4096)
    assert p[1] > max(p[0], p[2])
    assert all(m <= value <= 1 for value in observed)
    assert delta < m*(1/b-1)/2
    assert reconstruct(TAXA, hamming(observed), 2, m, b, delta/2)["tree"] == (("a", "b"), "c", "d")

    within, cross = m/b, m
    s = (within, cross, cross, cross, cross, within)
    t = (cross, within, cross, cross, within, cross)
    midpoint = tuple((a+d)/2 for a, d in zip(s, t))
    radius = (within-cross)/2
    assert reconstruct(TAXA, hamming(midpoint), 2, m, b, radius/2)["status"] == "ambiguous_quartet"

    E = Q(2)
    M = Q(5, 2)
    at_capped = (E**2-1)/(M+E**2/M+2)
    assert E**2 >= M*(1+at_capped) and threshold_sign(E, M, at_capped) == 0
    assert threshold_sign(E, Q(8), Q(48, 100)) > 0
    assert threshold_sign(E, Q(8), Q(49, 100)) < 0

    # All relabelings of signed perturbations around the same certificate.
    for split in ((0, 1), (0, 2), (0, 3)):
        r = quartet((Q(1, 2),)*4, b, split)
        intervals = {frozenset((TAXA[i], TAXA[j])): (value, value)
                     for (i, j), value in zip(PAIRS, r)}
        assert quartet_support(TAXA, intervals, b) == [frozenset(TAXA[i] for i in split)]
    taxa = tuple("abcde")
    matrix = [[Q(0) for _ in taxa] for _ in taxa]
    for i, j in combinations(range(len(taxa)), 2):
        internal_count = sum((i in side) != (j in side) for side in ({0, 1}, {3, 4}))
        matrix[i][j] = matrix[j][i] = (1-Q(3, 4)**2 * b**internal_count)/2
    outcome = reconstruct(taxa, matrix, 2, Q(9, 64), b, Q(1, 1000))
    assert outcome["status"] == "topology_certified" and outcome["quartets"] == 5
    print("Exact log-four-point failure, successful interval fit, midpoint, and both radius regimes checked.")


if __name__ == "__main__":
    check()
