"""Enumerate paired coordinate sequences independently of local.py."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from random import Random

from local import convolution_schedule, decode, table


def schoolbook(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, left in enumerate(a):
        for j, right in enumerate(b):
            out[i + j] += left * right
    return out


def enumerate_paths(n, m, pair, gap, starts):
    result = defaultdict(dict)
    for length in range(1, min(n, m) + 1):
        for xs, ys in product(combinations(range(n), length), combinations(range(m), length)):
            path = tuple(zip(xs, ys))
            if path[0] not in starts:
                continue
            if any(b - a > 1 and d - c > 1 for (a, c), (b, d) in zip(path, path[1:])):
                continue
            value = pair[path[0]]
            for (a, c), (b, d) in zip(path, path[1:]):
                value *= gap(a, c, b, d) * pair[b, d]
            result[path[-1]][path] = value
    return result


def check(n, m, pair, gx, gy, starts, ends, minimum, threshold):
    def gap(u, v, i, j):
        if i - u > 1:
            return gx[i - u]
        if j - v > 1:
            return gy[j - v]
        return 1

    paths = enumerate_paths(n, m, pair, gap, starts)
    totals = table(n, m, pair, gap, starts, minimum)
    assert totals == convolution_schedule(n, m, pair, gx, gy, starts, minimum, schoolbook)
    for (i, j, k), (total, count) in totals.items():
        group = [w for p, w in paths[i, j].items() if min(minimum, len(p)) == k]
        assert (total, count) == (sum(group), len(group))
    means = {v: Q(total, count) for v in ends
             for total, count in [totals[v + (minimum,)]] if count}
    expected = max(means.values(), default=None)
    ans = decode(n, m, pair, gap, starts, ends, minimum, threshold)
    if expected is None or (threshold is not None and expected <= threshold):
        assert ans is None
    else:
        mean, path, weight = ans
        assert mean == expected == means[path[-1]]
        assert len(path) >= minimum and paths[path[-1]][path] == weight >= mean
    return ans


def main():
    exhaustive = 0
    for n, m in product(range(1, 4), repeat=2):
        points = list(product(range(n), range(m)))
        for weights in product((Q(1, 3), Q(2)), repeat=len(points)):
            for k in range(1, min(n, m)+1):
                check(n, m, dict(zip(points, weights)), {2: Q(1, 7)}, {2: Q(4, 3)},
                      set(points), set(points), k, None)
                exhaustive += 1

    rng = Random(29104)
    for _ in range(280):
        n, m = rng.randrange(1, 8), rng.randrange(1, 8)
        points = set(product(range(n), range(m)))
        pair = {v: Q(rng.randrange(7), rng.randrange(1, 5)) for v in points}
        gx = {d: Q(rng.randrange(5), rng.randrange(1, 6)) for d in range(2, n)}
        gy = {d: Q(rng.randrange(5), rng.randrange(1, 6)) for d in range(2, m)}
        starts = {v for v in points if rng.randrange(2)}
        ends = {v for v in points if rng.randrange(2)}
        check(n, m, pair, gx, gy, starts, ends, rng.randrange(1, min(n, m)+1),
              rng.choice((None, Q(1), Q(2))))

    # Ranking the normalized means differs from ranking total or best-path weights.
    points = set(product(range(2), repeat=2))
    pair = dict.fromkeys(points, Q(1))
    pair[0, 0], pair[1, 1] = Q(6), Q(3, 2)
    assert check(2, 2, pair, {}, {}, points, points, 1, None) == (Q(6), ((0, 0),), Q(6))
    assert table(2, 2, pair, lambda *_: Q(1), points, 1)[1, 1, 1] == (Q(21, 2), 2)
    assert pair[0, 0] * pair[1, 1] == 9

    # The returned path lies strictly inside both sequences.
    points = set(product(range(5), repeat=2))
    pair = {v: Q(1, 20) for v in points}
    pair[1, 1] = pair[2, 2] = pair[3, 3] = Q(6)
    gap = {d: Q(1, d**2) for d in range(2, 5)}
    loc = check(5, 5, pair, gap, gap, points, points, 3, Q(1))
    assert loc[1] == ((1, 1), (2, 2), (3, 3))

    # Empty sequence, impossible minimum, all-zero path weights, and a tie.
    assert decode(0, 1, {}, None, set(), set()) is None
    assert decode(1, 1, {(0, 0): 1}, None, {(0, 0)}, {(0, 0)}, 2) is None
    points = {(0, 0), (0, 1)}
    zeros = check(1, 2, dict.fromkeys(points, Q(0)), {}, {}, points, points, 1, None)
    assert zeros == (0, ((0, 0),), 0)

    print(json.dumps({
        "exhaustive_pair_weight_and_minimum_cases": exhaustive,
        "seeded_asymmetric_masks_gap_and_threshold_cases": 280,
        "interior_example_mean": str(loc[0]),
        "interior_example_path_weight": str(loc[2]),
        "edge_and_interior_example_checks": 5,
    }, indent=2))


if __name__ == "__main__":
    main()
