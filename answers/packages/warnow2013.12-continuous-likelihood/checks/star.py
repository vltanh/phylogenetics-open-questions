"""Rational checks for a local resolution of a Jukes–Cantor star."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from independent import PATTERNS, STATES, determinant, joint, quartet_law, renewal


def star():
    pi = (Q(1, 4),) * 4
    arms = (renewal(Q(1, 2), pi),) * 4

    def law(w, split=(0, 1)):
        return quartet_law(split, pi, renewal(1 - w, pi), arms)

    truth, separate = law(Q(0)), law(Q(1))
    assert min(truth.values()) > 0
    moment = sum((separate[x] - truth[x]) ** 2 / truth[x] for x in PATTERNS)
    for m in (2, 5, 11):
        w, k = Q(1, m), m * m
        alternative = law(w)
        assert all(alternative[x] == truth[x] + w * (separate[x] - truth[x])
                   for x in PATTERNS)
        assert sum(alternative[x] ** 2 / truth[x] for x in PATTERNS) == 1 + moment / k
        for i, j in combinations(STATES, 2):
            ratio = Q(1) if i // 2 == j // 2 else (1 - w) ** 3
            assert abs(determinant(joint(alternative, i, j))) == Q(1, 2**14) * ratio
        for competitor in (truth, law(w, (0, 2)), law(w, (0, 3))):
            mag = lambda i, j: abs(determinant(joint(competitor, i, j)))
            assert mag(0, 1) * mag(2, 3) in {
                mag(0, 2) * mag(1, 3), mag(0, 3) * mag(1, 2)
            }


def sampling():
    p = Q(1, 4), Q(1, 2), Q(1, 4)
    q = Q(1, 3), Q(1, 2), Q(1, 6)
    for k in range(1, 7):
        mass_p = mass_q = second = residual = Q(0)
        for word in product(range(len(q)), repeat=k):
            a = prod(p[i] for i in word)
            b = prod(q[i] for i in word)
            counts = Counter(word)
            d = sum((counts[i] - k * r) ** 2 / r for i, r in enumerate(q))
            residual += b * d
            second += b * b / a
            if d <= 2 * k * len(q):
                mass_p += a
                mass_q += b
        assert residual == k * (len(q) - 1)
        assert second == sum(y * y / x for x, y in zip(p, q, strict=True)) ** k
        assert Q(1, 4) <= mass_q**2 <= mass_p * second


if __name__ == "__main__":
    star()
    sampling()
    print("Star mixtures, quartet identities, residuals and second moments verified.")
