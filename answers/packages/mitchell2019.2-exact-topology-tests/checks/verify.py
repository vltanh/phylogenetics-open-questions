#!/usr/bin/env python3
"""Exact arithmetic checks, not a replacement for the symbolic proof."""
from fractions import Fraction as Q
from collections import defaultdict
from exact_tests import independent_law, profiles, score, states, exact_pvalues


def histogram(law):
    out = defaultdict(Q)
    for x, p in law.items():
        out[score(x, 0)] += p
    return out


def verify():
    counts = {"count_states": 0, "upgrade_comparisons": 0,
              "likelihood_grid_checks": 0, "null_tail_comparisons": 0,
              "pvalue_level_checks": 0, "nonidentical_schedules": 0}
    for n in range(19):
        f = profiles(n)
        assert all(a <= b for a, b in zip(f, f[1:])) and min(f) > 0
        assert sum(w for _, w in states(n)) == 3**n
        for x, _ in states(n):
            counts["count_states"] += 1
            for j in (1, 2):
                if x[j]:
                    y = list(x)
                    y[j] -= 1
                    y[0] += 1
                    assert score(tuple(y), 0) <= score(x, 0)
                    counts["upgrade_comparisons"] += 1
        if n <= 12:
            for k in range(n+1):
                for a in range(20, 61):
                    p = Q(a, 60)
                    assert p**k * ((1-p)/2)**(n-k) <= f[k]
                    counts["likelihood_grid_checks"] += 1

    grid = (Q(0), Q(1, 6), Q(1, 3))
    for n in range(9):
        star = {x: Q(w, 3**n) for x, w in states(n)}
        reference = histogram(star)
        schedules = [[(1-b-c, b, c)]*n for b in grid for c in grid]
        schedules += [[(Q(3, 4), Q(1, 12), Q(1, 6)) if k % 2 else
                        (Q(1, 2), Q(1, 3), Q(1, 6)) for k in range(n)]]
        for schedule in schedules:
            law = independent_law(schedule)
            assert sum(law.values()) == 1
            h = histogram(law)
            running, reference_running = Q(0), Q(0)
            for t in sorted(set(h) | set(reference), reverse=True):
                running += h[t]
                reference_running += reference[t]
                assert running <= reference_running
                counts["null_tail_comparisons"] += 1
        counts["nonidentical_schedules"] += 1
        for target in (0, 1, 2, None):
            dist = defaultdict(Q)
            for x, mass in star.items():
                dist[score(x, target)] += mass
            tail = {}
            running = Q(0)
            for t in sorted(dist, reverse=True):
                running += dist[t]
                tail[t] = running
            for alpha in (Q(0), Q(1, 100), Q(1, 20), Q(1, 10), Q(1, 2), Q(1)):
                size = sum(mass for x, mass in star.items() if tail[score(x, target)] <= alpha)
                assert size <= alpha
                counts["pvalue_level_checks"] += 1
    assert exact_pvalues((0, 0, 0))["hard"] == "1"
    assert exact_pvalues((4, 4, 4))["soft"] == ["1"]*3
    assert exact_pvalues((12, 0, 0))["soft"][0] == "1"
    print(counts)
    return counts


if __name__ == "__main__":
    verify()
