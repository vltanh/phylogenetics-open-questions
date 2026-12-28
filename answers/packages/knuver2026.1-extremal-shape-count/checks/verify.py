"""Compare the direct and dyadic formulas with independent integer checks."""

from itertools import combinations_with_replacement, product
from math import comb

from count import counts_through, direct_count, dyadic_polynomial, evaluate, max_smaller_sum, splits


def all_shape_scores(limit):
    """One score for each unordered tree shape, retaining equal scores separately."""
    scores = [[], [0]]
    for n in range(2, limit + 1):
        at_n = []
        for b in range(1, n // 2 + 1):
            a = n - b
            pairs = (product(scores[a], scores[b]) if a != b
                     else combinations_with_replacement(scores[b], 2))
            at_n.extend(left + right + b for left, right in pairs)
        scores.append(at_n)
    return scores


def minimum_colless(n):
    distances = [min(n % (1 << j), (-n) % (1 << j)) for j in range(1, n.bit_length())]
    return sum(distances)


def source_partition_check(limit):
    """Theorem 3's Colless/echelon set, using the direct minimum of Colless."""
    coll = [minimum_colless(n) for n in range(limit + 1)]
    for n in range(2, limit + 1):
        expected = {(n - b, b) for b in range(1, n // 2 + 1)
                    if coll[n - b] + coll[b] + n - 2 * b == coll[n]}
        large = 1 << (n.bit_length() - 1)
        if large < n:
            expected.add((large, n - large))
        assert set(splits(n)) == expected, n


def main():
    limit = 1056
    recursive = counts_through(limit)
    published_prefix = [1, 1, 1, 1, 2, 2, 1, 1, 3, 6, 6, 4, 4, 3, 1, 1, 4, 13, 25, 26]
    assert recursive[1:21] == published_prefix
    source_partition_check(512)
    direct_inputs = list(range(1, 55)) + [60, 63, 64, 65, 72, 80, 95, 96]
    for n in direct_inputs:
        assert direct_count(n) == recursive[n], n
    scores = all_shape_scores(17)
    for n in range(1, 18):
        assert max(scores[n]) == max_smaller_sum(n)
        assert scores[n].count(max(scores[n])) == direct_count(n), n

    ray_checks = 0
    for t in range(1, 25):
        for side in (-1, 1):
            base, coefficients = dyadic_polynomial(t, side)
            assert len(coefficients) - 1 == (2 * t - 1 if side == 1 else t - 1)
            for k in range(base, 11):
                shifted = (1 << k) + side * t
                assert evaluate(coefficients, k - base) == recursive[shifted], (t, side, k)
                ray_checks += 1
                if k > base:
                    half = 1 << (k - 1)
                    expected = {tuple(sorted((half + side * i, half + side * j),
                                             reverse=True))
                                for i, j in ((t, 0), *splits(t))}
                    if side == 1:
                        expected.add((1 << k, t))
                    assert set(splits(shifted)) == expected, (t, side, k)

    k = 10**6
    for t, side, expected in [(1, 1, k), (1, -1, 1),
                              (2, 1, k - 1 + comb(k + 1, 3)), (2, -1, k - 1)]:
        base, coefficients = dyadic_polynomial(t, side)
        assert evaluate(coefficients, k - base) == expected
    print(f"{len(direct_inputs)} direct formula cases, {sum(map(len, scores))} shapes, "
          f"511 source split sets, {ray_checks} dyadic cases, and four evaluations at exponent {k}")


if __name__ == "__main__":
    main()
