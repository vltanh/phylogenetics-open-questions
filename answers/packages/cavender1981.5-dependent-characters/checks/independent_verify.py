#!/usr/bin/env python3
"""Exact checks from full transition kernels and joint character-pattern laws."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json

from calibrate import calibrate

PATTERNS = tuple(product((0, 1), repeat=4))


def evidence(x):
    a, b, c, d = x
    if a == b and c == d and a != c:
        return 1
    if a == c and b == d and a != b:
        return 2
    if a == d and b == c and a != b:
        return 3
    return 0


def transition(p, rate, parent, child):
    return (1 - rate if parent == child else 0) + rate * (p if child else 1 - p)


def quartet(p, edge):
    return {x: sum((p if a else 1 - p) * transition(p, edge[0], a, b)
                   * transition(p, edge[1], a, x[0]) * transition(p, edge[2], a, x[1])
                   * transition(p, edge[3], b, x[2]) * transition(p, edge[4], b, x[3])
                   for a, b in product((0, 1), repeat=2)) for x in PATTERNS}


@lru_cache(None)
def witness(mode, q):
    t = 2 * q if mode == 0 else q / (1 - q)
    edge = (F(0), F(0), 2 * t, F(0), F(1))
    assert all(0 <= e <= 1 for e in edge)
    raw = quartet(F(1, 2), edge)
    variation = sum(v for x, v in raw.items() if len(set(x)) > 1)
    result = {x: v if mode == 0 else (v / variation if len(set(x)) > 1 else F(0))
              for x, v in raw.items()}
    for x, v in result.items():
        m = (1 - t if x[0] == x[1] else t) / 4 if x[0] == x[2] else F(0)
        expected = m if mode == 0 else (m / ((1 + t) / 2) if len(set(x)) > 1 else F(0))
        assert v == expected
    assert sum(result.values()) == 1 and min(result.values()) >= 0
    assert sum(v for x, v in result.items() if evidence(x) == 2) == q
    assert all(not v or evidence(x) in (0, 2) for x, v in result.items())
    return result


@lru_cache(None)
def joint(mode, b, q, count_items, kind="uniform"):
    counts = dict(count_items)
    assert sum(counts.values()) == 1
    assert sum(d * v for d, v in counts.items()) == b * q
    pattern = witness(mode, q)
    wrong = {x: F(1, 2) for x in PATTERNS if evidence(x) == 2}
    neutral = {x: v / (1 - q) for x, v in pattern.items() if evidence(x) == 0 and v}
    assert sum(wrong.values()) == sum(neutral.values()) == 1
    result = defaultdict(F)
    for d, prob in counts.items():
        if not prob:
            continue
        subsets = tuple(combinations(range(b), d)) if kind == "uniform" else tuple(
            tuple(i for i in range(b) if (i + r) % b < d) for r in range(b))
        for marked in subsets:
            components = [wrong if i in marked else neutral for i in range(b)]
            for xs in product(*(tuple(c) for c in components)):
                mass = prob / len(subsets)
                for c, x in zip(components, xs):
                    mass *= c[x]
                result[xs] += mass
    assert sum(result.values()) == 1 and min(result.values()) > 0
    observed_counts = defaultdict(F)
    for xs, mass in result.items():
        events = [evidence(x) for x in xs]
        assert all(e in (0, 2) for e in events)
        observed_counts[events.count(2)] += mass
    assert dict(observed_counts) == {d: v for d, v in counts.items() if v}
    for i in range(b):
        marginal = {p: sum(v for xs, v in result.items() if xs[i] == p) for p in PATTERNS}
        assert marginal == pattern
    return dict(result)


def chord(f, b, q):
    mu = b * q
    options = []
    for a in range(b + 1):
        for c in range(a, b + 1):
            if a <= mu <= c:
                theta = (mu - a) / (c - a) if a != c else F(0)
                options.append(((1 - theta) * f(a) + theta * f(c), a, c, theta))
    value, a, c, theta = max(options)
    law = defaultdict(F)
    law[a] += 1 - theta
    law[c] += theta
    return value, tuple(sorted(law.items()))


def main():
    site_checks = 0
    for p in (F(0), F(1, 7), F(1, 2), F(9, 10), F(1)):
        edges = list(product((F(0), F(1)), repeat=5))
        edges += [(F(1, 7), F(2, 5), F(3, 4), F(1, 2), F(5, 6)), (F(1, 2),) * 5]
        for edge in edges:
            law = quartet(p, edge)
            wrong = sum(v for x, v in law.items() if evidence(x) in (2, 3))
            variation = sum(v for x, v in law.items() if len(set(x)) > 1)
            assert sum(law.values()) == 1 and min(law.values()) >= 0
            assert wrong <= p * (1 - p) and 3 * wrong <= variation
            site_checks += 1
    laws = 0
    joint_outcomes = 0
    for mode, cap in [(0, F(1, 4)), (1, F(1, 3))]:
        for b in [1, 2, 3, 4]:
            for q in [F(0), cap / 2, cap]:
                for k in range(1, b + 1):
                    value, law = chord(lambda d: F(d >= k), b, q)
                    full = joint(mode, b, q, law)
                    assert value == min(1, b * q / k)
                    actual = sum(v for xs, v in full.items() if max(sum(evidence(x) == 2 for x in xs),
                                 sum(evidence(x) == 3 for x in xs)) >= sum(evidence(x) == 1 for x in xs) + k)
                    assert actual == value
                    laws += 1
                    joint_outcomes += len(full)
        # Actual adaptive full-pattern process; each history chooses its chord anew.
        for k in range(1, 6):
            blocks = [(2, cap), (2, cap)]

            @lru_cache(None)
            def dp(j, s):
                if j == len(blocks):
                    return F(s >= k)
                b, q = blocks[j]
                return chord(lambda d: dp(j + 1, s + d), b, q)[0]

            @lru_cache(None)
            def replay(j, t, a, wrong_b):
                if j == len(blocks):
                    return F(t + k <= max(a, wrong_b))
                b, q = blocks[j]
                _, counts = chord(lambda d: dp(j + 1, a + wrong_b + d), b, q)
                full = joint(mode, b, q, counts)
                return sum(v * replay(j + 1, t + sum(evidence(x) == 1 for x in xs),
                           a + sum(evidence(x) == 2 for x in xs),
                           wrong_b + sum(evidence(x) == 3 for x in xs)) for xs, v in full.items())

            assert replay(0, 0, 0, 0) == dp(0, 0) == calibrate(blocks, k)
        # The cyclic construction realizes a binomial total with dependent neighbors.
        counts = tuple((d, F(comb(4, d)) * cap**d * (1 - cap)**(4 - d)) for d in range(5))
        full = joint(mode, 4, cap, counts, "cyclic")
        neighbor = sum(v for xs, v in full.items() if evidence(xs[0]) == evidence(xs[1]) == 2)
        assert neighbor == cap**2 + cap**2 * (1 - cap)**2 / 2 > cap**2
        # Equal counts and marginals do not imply the same joint law.
        two_point = ((0, 1 - 2 * cap), (2, 2 * cap))
        uniform_law = joint(mode, 4, cap, two_point, "uniform")
        cyclic_law = joint(mode, 4, cap, two_point, "cyclic")
        assert uniform_law != cyclic_law
        neighbor_uniform = sum(v for xs, v in uniform_law.items() if evidence(xs[0]) == evidence(xs[1]) == 2)
        neighbor_cyclic = sum(v for xs, v in cyclic_law.items() if evidence(xs[0]) == evidence(xs[1]) == 2)
        assert neighbor_uniform == cap / 3 and neighbor_cyclic == cap / 2
    print(json.dumps({"status": "PASS", "actual_transition_laws": site_checks,
                      "sharp_full_pattern_laws": laws, "positive_joint_outcomes_checked": joint_outcomes,
                      "adaptive_full_pattern_replays": 10,
                      "binomial_total_dependent_neighbor_laws": 2,
                      "uniform_vs_cyclic_distinct_joint_laws": 2,
                      "adaptive_attainment_sampler": "uniform over every fixed-size subset",
                      "full_pattern_marginals_and_count_distributions": "all exact rational checks passed"}, indent=2))


if __name__ == "__main__":
    main()
