"""Replay independent exact checks of the profile and conditional calibration."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb
import json
from random import Random

from exact_topology import exact_tests, likelihood, profile, star_point, uniform_tail


def compositions3(m):
    for h in range(m + 1):
        for j in range(m + 1 - h):
            yield h, j, m - h - j


def multiplicity(t):
    i, j, k = t
    return comb(i + j + k, i) * comb(j + k, j)


def binary_triangle_grid(steps):
    for x_num in range(steps + 1):
        for y_num in range(x_num + 1):
            x, y = Q(x_num, steps), Q(y_num, steps)
            yield ((1 + x + 2 * y) / 4, (1 + x - 2 * y) / 4, (1 - x) / 4)


def brute_scores(table, star, m):
    return {
        counts: (
            multiplicity(counts),
            table[max(counts)] / star,
            table[max(counts)] / table[counts[0]],
        )
        for counts in compositions3(m)
    }


def inclusive_brute(scores, component, ratio, m):
    return Q(sum(row[0] for row in scores.values() if row[component] >= ratio), 3**m)


def check(m, n0):
    table = [profile(n0, m, i) for i in range(m + 1)]
    assert all(0 < l <= r for l, r in zip(table, table[1:]))
    star = likelihood(n0, 0, m, star_point(n0, m))
    scores = brute_scores(table, star, m)
    assert sum(row[0] for row in scores.values()) == 3**m

    thresholds_checked = 0
    for component in (1, 2):
        for ratio in {row[component] for row in scores.values()}:
            if component == 1:
                actual = uniform_tail(table, ratio, star=star)
            else:
                actual = uniform_tail(table, ratio, star=None)
            assert actual == inclusive_brute(scores, component, ratio, m)
            thresholds_checked += 1

    probability_checks = 0
    if m <= 10:
        for ratio in {row[2] for row in scores.values()}:
            reference = inclusive_brute(scores, 2, ratio, m)
            for a in (Q(1, 3), Q(2, 5), Q(1, 2), Q(4, 5), Q(1)):
                q = (1 - a) / 2
                selected = [
                    (counts, row[0]) for counts, row in scores.items() if row[2] >= ratio
                ]
                actual = sum(
                    coefficient * a**counts[0] * q**(m - counts[0])
                    for counts, coefficient in selected
                )
                assert actual <= reference
                if a == Q(1, 3):
                    assert actual == reference
                probability_checks += 1
        for component in (1, 2):
            pp = {counts: inclusive_brute(scores, component, row[component], m)
                  for counts, row in scores.items()}
            for alpha in {*pp.values(), Q(0), Q(1, 20), Q(1, 2), Q(1)}:
                size = Q(sum(multiplicity(c) for c, p in pp.items() if p <= alpha), 3**m)
                assert size <= alpha
                probability_checks += 1
    return thresholds_checked, probability_checks


def main():
    profiles_checked = 0
    grid = list(binary_triangle_grid(12))
    for n0 in range(9):
        for m in range(9):
            for i in range(m + 1):
                exact = profile(n0, m, i)
                assert exact >= max(q[0]**n0 * q[1]**i * q[2]**(m-i) for q in grid)
                profiles_checked += len(grid)
    # Every grid point with p0 >= pi >= q is attained as the empirical pooled MLE.
    for constant, favored, other in grid:
        n0, i, o = int(48 * constant), int(48 * favored), int(96 * other)
        assert profile(n0, i + o, i) == constant**n0 * favored**i * other**o
        profiles_checked += 1

    rng = Random(5292000)
    design = [(m, n0) for m in range(13) for n0 in range(13)]
    design += [(rng.randrange(15, 38), rng.randrange(80)) for _ in range(14)]
    checks = [check(m, n0) for m, n0 in design]

    example = (762, 54, 41, 38)
    star, a, b, c = exact_tests(example)
    assert (a, b, c) == (1, b, b)
    expected = {"star": 0.1423027356846549, "12": 1.0,
                "23": 0.09054578515786997, "31": 0.09054578515786997}
    for x, y in zip((star, a, b, c), expected.values()):
        assert abs(float(x) - y) < 1e-15
    table = [profile(762, 133, h) for h in range(134)]
    star_score = likelihood(762, 0, 133, star_point(762, 133))
    brute = brute_scores(table, star_score, 133)
    assert star == inclusive_brute(brute, 1, table[54] / star_score, 133)
    assert b == inclusive_brute(brute, 2, table[54] / table[41], 133)
    assert c == inclusive_brute(brute, 2, table[54] / table[38], 133)
    for idx in permutations(range(3)):
        assert exact_tests((example[0], *(example[1 + i] for i in idx))) == (star, *((a, b, c)[i] for i in idx))
    assert exact_tests((0, 0, 0, 0)) == (1, 1, 1, 1)
    assert exact_tests((10, 0, 0, 0)) == (1, 1, 1, 1)
    assert exact_tests((150, 60, 12, 8))[0] < Q(1, 20)
    assert all(x < Q(1, 20) for x in exact_tests((150, 60, 12, 8))[2:])
    print(json.dumps({
        "profile_grid_checks": profiles_checked,
        "conditional_fibers": len(design),
        "exact_tail_checks": sum(n for n, _ in checks) + 3,
        "size_and_domination_checks": sum(n for _, n in checks),
        "yang_example_p_values": expected,
    }, indent=2))


if __name__ == "__main__":
    main()
