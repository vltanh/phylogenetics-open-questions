"""Exact checks for contrast inversion and the two JC69 likelihood witnesses."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random


def pair(a, b):
    return tuple(sorted((a, b)))


def pair_sums(distance, quartet):
    a, b, c, d = quartet
    return (
        distance[a, b] + distance[c, d],
        distance[a, c] + distance[b, d],
        distance[a, d] + distance[b, c],
    )


def ranking(scores):
    assert len(set(scores)) == 3
    return tuple(sorted(range(3), key=scores.__getitem__))


def nj_cherries(distance):
    taxa = tuple(range(5))
    pairs = tuple(combinations(taxa, 2))
    row = {x: sum(distance[pair(x, y)] for y in taxa if x != y) for x in taxa}
    scores = {p: 3 * distance[p] - row[p[0]] - row[p[1]] for p in pairs}
    chosen = min(scores, key=scores.__getitem__)
    assert sum(value == scores[chosen] for value in scores.values()) == 1
    survivors = tuple(x for x in taxa if x not in chosen)
    reduced = {p: distance[p] for p in combinations(survivors, 2)}
    a, b = chosen
    for x in survivors:
        reduced[x, 5] = F(distance[pair(a, x)] + distance[pair(b, x)]
                          - distance[a, b], 2)
    minimum, _, _ = ranking(pair_sums(reduced, (*survivors, 5)))
    other = tuple(x for k, x in enumerate(survivors) if k != 2 - minimum)
    return frozenset((chosen, other))


def matrix(free_entries):
    distance = dict.fromkeys(combinations(range(5), 2), 0)
    distance.update(zip(((1, 3), (1, 4), (2, 3), (2, 4), (3, 4)), free_entries))
    return distance


def check_sparse_summary():
    rng = Random(3005)
    for n in range(4, 13):
        pairs = tuple(combinations(range(n), 2))
        for _ in range(15):
            d = {p: F(rng.randint(-20, 20), rng.randint(1, 12)) for p in pairs}
            a0 = (d[0, 1] + d[0, 2] - d[1, 2]) / 2
            a = [a0] + [d[0, i] - a0 for i in range(1, n)]
            normalized = {p: d[p] - a[p[0]] - a[p[1]] for p in pairs}
            sparse = {}
            for i in range(3, n):
                first, second, third = pair_sums(d, (0, 1, 2, i))
                sparse[1, i] = second - third
                sparse[2, i] = first - third
            for i, j in combinations(range(3, n), 2):
                first, second, _ = pair_sums(d, (0, 1, i, j))
                sparse[i, j] = first - second
            assert len(sparse) == n * (n - 3) // 2
            decoded = dict.fromkeys(pairs, 0)
            for (i, j), contrast in sparse.items():
                decoded[i, j] = contrast if i <= 2 else contrast + sparse[1, j]
            assert decoded == normalized


def scores_and_histogram(distance, patterns):
    c = {(i, j): F(3 if j == 4 else 1, 2 ** (13 + value))
         for (i, j), value in distance.items()}
    H = {x: F(1, 4**5) * (1 + sum(c[p] * f(p, x) for p in c))
         for x in patterns}
    assert sum(H.values()) == 1
    assert min(H.values()) > 0
    assert all(((2**26) * mass).denominator == 1 for mass in H.values())
    for i, j in c:
        agree = sum(mass for x, mass in H.items() if x[i] == x[j])
        assert (4 * agree - 1) / 3 == c[i, j]
    return c, H


def f(p, x):
    return 4 * (x[p[0]] == x[p[1]]) - 1


def internal_correlations(attachment):
    return {(i, j): 1 if attachment[i] == attachment[j] else
            F(1, 2) if 0 in (attachment[i], attachment[j]) else F(1, 4)
            for i, j in combinations(range(5), 2)}


def pattern_ratios(attachment, z, patterns):
    # Joint internal law given uniform root and the two internal JC69 edges.
    def jc(r, x, y):
        return (r if x == y else 0) + (1 - r) / 4

    internal = [(h, jc(F(1, 2), h[0], h[1]) * jc(F(1, 2), h[0], h[2]) / 4)
                for h in product(range(4), repeat=3)]
    factors = 1 + 3 * z, 1 - z
    return {
        x: sum(mass * prod(factors[h[v] != x[i]] for i, v in enumerate(attachment))
               for h, mass in internal)
        for x in patterns
    }


def check_witnesses():
    A = matrix((-3, 2, 1, 3, -2))
    B = matrix((-3, 2, 2, 3, -1))
    quartets = tuple(combinations(range(5), 4))
    assert [ranking(pair_sums(A, q)) for q in quartets] == [
        ranking(pair_sums(B, q)) for q in quartets]
    assert nj_cherries(A) == frozenset(((0, 2), (3, 4)))
    assert nj_cherries(B) == frozenset(((0, 2), (1, 3)))

    patterns = tuple(product(range(4), repeat=5))
    a = (1, 0, 1, 2, 2)
    b = (1, 2, 1, 2, 0)
    z = F(1, 2**24)
    eta_a, eta_b = internal_correlations(a), internal_correlations(b)
    ratio_a, ratio_b = pattern_ratios(a, z, patterns), pattern_ratios(b, z, patterns)
    c_a, hist_a = scores_and_histogram(A, patterns)
    c_b, hist_b = scores_and_histogram(B, patterns)
    for c, expected in ((c_a, 53), (c_b, -43)):
        assert sum((eta_a[p] - eta_b[p]) * c[p] for p in c) == F(expected, 32 * 2**13)

    means = [F(0), F(0)]
    uncertainty = [F(0), F(0)]
    for pattern in patterns:
        u, v = ratio_a[pattern] - 1, ratio_b[pattern] - 1
        assert abs(u) < F(1, 2) and abs(v) < F(1, 2)
        for h, histogram in enumerate((hist_a, hist_b)):
            means[h] += histogram[pattern] * (u - v)
            uncertainty[h] += histogram[pattern] * (u * u + v * v)
    assert means[0] - uncertainty[0] > 0
    assert means[1] + uncertainty[1] < 0


if __name__ == "__main__":
    check_sparse_summary()
    check_witnesses()
    print("Verified 135 sparse contrast reconstructions and two exact 1,024-pattern witnesses.")
