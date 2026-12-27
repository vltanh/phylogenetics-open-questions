"""Exact checks of the two toll families and the Yule variance transfer."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache


@cache
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for i in range(1, n)
                 for left in shapes(i) for right in shapes(n - i))


@cache
def leaves(tree):
    return 1 if tree is None else sum(map(leaves, tree))


@cache
def trees_with_weights(n):
    return tuple((tree, probability(tree)) for tree in shapes(n))


@cache
def probability(tree):
    if tree is None:
        return Q(1)
    left, right = tree
    return probability(left) * probability(right) / (leaves(tree) - 1)


def splits(tree):
    if tree is not None:
        left, right = tree
        yield leaves(tree), leaves(left)
        yield from splits(left)
        yield from splits(right)


def expected(weighted, statistic):
    return sum(weight * statistic(tree) for tree, weight in weighted)


def transfer(n, innovations):
    return innovations.get(n, 0) + 2 * n * sum(
        Q(innovations.get(j, 0), j * (j + 1)) for j in range(2, n)
    )


def check_moments():
    moments = 0
    total_shapes = 0
    for n in range(1, 10):
        weighted = trees_with_weights(n)
        total_shapes += len(weighted)
        assert sum(weight for _, weight in weighted) == 1

        def toll(m, i):
            return Q(i * (m - i), m) - (m % 3)

        mean_tolls = {m: sum(toll(m, i) for i in range(1, m)) / (m - 1)
                      for m in range(2, n + 1)}
        means = {m: transfer(m, mean_tolls) for m in range(1, n + 1)}
        innovations = {}
        for m in range(2, n + 1):
            local = [toll(m, i) + means[i] + means[m - i] - means[m] for i in range(1, m)]
            assert sum(local) == 0
            innovations[m] = sum(value**2 for value in local) / (m - 1)
        expectation = expected(weighted, lambda tree: sum(toll(m, i) for m, i in splits(tree)))
        assert expectation == means[n]
        assert expected(weighted, lambda tree:
                        (sum(toll(m, i) for m, i in splits(tree)) - expectation)**2
                        ) == transfer(n, innovations)
        moments += 2

        for family in ("edge", "quarter"):
            count = Counter()
            second = Counter()
            mixed = Counter()
            for tree, weight in weighted:
                values = Counter()
                for m, i in splits(tree):
                    if m < 4:
                        continue
                    bound = 1 if family == "edge" else m // 4
                    z = Q(2 * bound, m - 1)
                    values[m] += int(min(i, m - i) <= bound) - z
                for m, v in values.items():
                    count[m] += weight * v
                    second[m] += weight * v**2
                    for j, u in values.items():
                        if m < j:
                            mixed[m, j] += weight * u * v
            assert all(value == 0 for value in count.values())
            assert all(value == 0 for value in mixed.values())
            for power in (0, 1, 2):
                variance = Q(0)
                for m, value in second.items():
                    bound = 1 if family == "edge" else m // 4
                    z = Q(2 * bound, m - 1)
                    variance += value * m**power / (z * (1 - z))
                assert variance == transfer(n, {m: m**power for m in range(4, n + 1)})
                moments += 1
    return total_shapes, moments


def check_cutoff():
    identities = 0
    for n in range(4, 11):
        weighted = trees_with_weights(n)
        for cutoff in range(4, n + 1):
            f = {m: m for m in range(4, cutoff + 1)}

            def statistic(tree):
                return sum(f.get(m, 0) for m, _ in splits(tree))

            means = {m: transfer(m, f) for m in range(1, n + 1)}
            s = {m: Q(sum((f.get(m, 0) + means[i] + means[m - i] - means[m])**2
                        for i in range(1, m))) / (m - 1) for m in range(2, n + 1)}
            assert expected(weighted, statistic) == means[n]
            assert expected(weighted, lambda tree: (statistic(tree) - means[n])**2
                            ) == transfer(n, s)
            positive_count = expected(weighted, lambda tree:
                                      sum(m > cutoff and min(i, m - i) == 1
                                          for m, i in splits(tree)))
            assert positive_count == transfer(n, {m: Q(2, m - 1)
                                                  for m in range(cutoff + 1, n + 1)})
            identities += 3
    return identities


def check_third_moment():
    def primitive(u):
        return Q(2, 3) * u**3 - u**2 + u

    mixed = (primitive(Q(1, 4)) - primitive(Q(0))
             - primitive(Q(3, 4)) + primitive(Q(1, 4))
             + primitive(Q(1)) - primitive(Q(3, 4)))
    assert mixed == Q(1, 8)
    return 3 * 3 * mixed / (1 - Q(1, 2))


if __name__ == "__main__":
    total, moments = check_moments()
    print(f"Enumerated {total} weighted Yule shapes, checked {moments} moment identities, "
          f"{check_cutoff()} cutoff identities, and recovered third moment {check_third_moment()}.")
