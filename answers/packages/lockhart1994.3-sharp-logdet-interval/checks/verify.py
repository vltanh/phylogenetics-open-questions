"""Exact checks for the stationary trace/count interval and its witnesses."""
from fractions import Fraction as F
from itertools import combinations
import json
from random import Random


def bounds(probabilities, length):
    p = sorted(probabilities)
    if len(p) < 2 or p[0] <= 0 or sum(p) != 1 or length < 0:
        raise ValueError("need a positive probability vector and nonnegative length")
    return (length * 2 / (1 / p[0] + 1 / p[1]),
            length * 2 / (1 / p[-2] + 1 / p[-1]))


def rates(probabilities, directed_flows):
    q = [[f / probabilities[i] for f in row] for i, row in enumerate(directed_flows)]
    for i, row in enumerate(q):
        row[i] = -sum(row)
    return q


def totals(p, q):
    assert all(sum(row) == 0 for row in q)
    assert all(sum(p[i] * q[i][j] for i in range(len(p))) == 0 for j in range(len(p)))
    assert all(q[i][j] >= 0 for i in range(len(p)) for j in range(len(p)) if i != j)
    return (-sum(q[i][i] for i in range(len(p))),
            -sum(p[i] * q[i][i] for i in range(len(p))))


def reversible(p, length, shares):
    flows = [[F(0) for _ in p] for _ in p]
    for (i, j), h in shares.items():
        flows[i][j] = flows[j][i] = length * h / (1 / p[i] + 1 / p[j])
    return rates(p, flows)


def normalized(raw):
    return [F(x, sum(raw)) for x in raw]


def check_endpoints():
    p = normalized([1, 2, 3, 4])
    lo, hi = bounds(p, F(1))
    assert (lo, hi) == (F(2, 15), F(12, 35))
    pairs = list(combinations(range(4), 2))
    strict_counts = []
    for pair, expected in [((0, 1), lo), ((2, 3), hi)]:
        endpoint = reversible(p, F(1), {pair: F(1)})
        assert totals(p, endpoint) == (1, expected)
        shares = {ij: (F(1, 2) if ij == pair else F(0)) + F(1, 12) for ij in pairs}
        strict = reversible(p, F(1), shares)
        assert all(strict[i][j] > 0 for i, j in pairs)
        length, count = totals(p, strict)
        assert length == 1 and lo < count < hi
        strict_counts.append(count)
    assert strict_counts[0] != strict_counts[1]
    return {"example_range_at_D_1": [str(lo), str(hi)],
            "example_distinct_strict_counts": list(map(str, strict_counts))}


def verify():
    report = check_endpoints()
    rng = Random(1994)
    regimes = 0
    nonreversible = 0
    for size in range(2, 10):
        pairs = list(combinations(range(size), 2))
        for _ in range(40):
            p = normalized([rng.randint(1, 20) for _ in range(size)])
            weights = normalized([rng.randint(1, 20) for _ in pairs])
            d = F(rng.randint(1, 20), rng.randint(1, 30))
            q = reversible(p, d, dict(zip(pairs, weights)))
            measured_length, change_count = totals(p, q)
            assert measured_length == d
            expected = d * sum(weight * 2 / (1/p[i] + 1/p[j])
                               for (i, j), weight in zip(pairs, weights))
            lo, hi = bounds(p, d)
            assert change_count == expected and lo <= change_count <= hi
            assert lo == hi or lo < change_count < hi
            directed = [[F(0) for _ in p] for _ in p]
            for _ in range(7):
                cycle = rng.sample(range(size), rng.randint(2, size))
                value = F(rng.randint(1, 20), rng.randint(1, 50))
                for i, j in zip(cycle, cycle[1:] + cycle[:1]):
                    directed[i][j] += value
            if any(directed[i][j] != directed[j][i] for i, j in pairs):
                nonreversible += 1
            length, count = totals(p, rates(p, directed))
            lo, hi = bounds(p, length)
            assert lo <= count <= hi
            regimes += 1
    report.update(reversible_checks=regimes, balanced_flow_checks=regimes,
                  nonreversible_balanced_flows=nonreversible)
    return report


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
