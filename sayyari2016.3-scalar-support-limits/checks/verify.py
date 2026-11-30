#!/usr/bin/env python3
"""Independent exact checks. No sampling estimate is used as a proof certificate."""
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt
import json
import random

from posterior import full_posterior, scalar_bounds, closest_partition, reduction


def direct_posterior(u, rows):
    # Explicitly sum over all three latent gene topologies at each independent locus.
    e = []
    for species in range(3):
        value = Q(1)
        for q in rows:
            gene_prob = [((1+2*u)/3 if g == species else (1-u)/3) for g in range(3)]
            value *= sum(q[g]*gene_prob[g] for g in range(3))
        e.append(value)
    return [v/sum(e) for v in e]


def main():
    counts = {"channel_cases": 0, "vertex_posteriors": 0, "partition_instances": 0,
              "continuous_completions": 0, "mitm_instances": 0,
              "low_support_vertex_posteriors": 0, "low_support_interiors": 0}
    for denominator in range(1, 9):
        for p0 in range(denominator+1):
            for p1 in range(denominator-p0+1):
                q = [Q(p0, denominator), Q(p1, denominator), Q(denominator-p0-p1, denominator)]
                # Real two-outcome channel; posterior at the observed outcome is exactly q.
                assert all(0 <= value <= 1 for value in q)
                assert sum(q) == 1
                assert [value/3 / sum(v/3 for v in q) for value in q] == q
                for u in [Q(1, 7), Q(1, 2), Q(9, 10)]:
                    assert direct_posterior(u, [q]) == full_posterior(u, [q])
                counts["channel_cases"] += 1

    for n in range(1, 6):
        for values in product(range(1, 5), repeat=n):
            P = prod(values)
            C_M = 100*max(values)
            C = prod(C_M+2-a for a in values)
            u = Q(C_M, C_M+3)
            supports = [1-Q(a-1, C_M) for a in values]
            assert min(supports) >= Q(99, 100)
            assert all(s > Q(1, 2) for s in supports)
            best, worst = Q(0), Q(1)
            balanced = False
            for bits in product([0, 1], repeat=n):
                left = prod(a for a, bit in zip(values, bits) if bit)
                right = prod(a for a, bit in zip(values, bits) if not bit)
                rows = [[s, (1-s)*bit, (1-s)*(1-bit)] for s, bit in zip(supports, bits)]
                posterior = direct_posterior(u, rows)[0]
                assert posterior == Q(C, C+left+right)
                assert all(row[0] > max(row[1:]) for row in rows)
                assert (left+right)**2 >= 4*P
                balanced |= left == right
                best, worst = max(best, posterior), min(worst, posterior)
                counts["vertex_posteriors"] += 1
            bounds = scalar_bounds(u, supports)
            assert bounds["maximum"] == best
            assert bounds["minimum"] == worst == Q(C, C+P+1)
            assert direct_posterior(u, bounds["maximum_completion"])[0] == best
            instance = reduction(list(values))
            out = scalar_bounds(instance["signal"], instance["supports"])
            assert (out["maximum"] >= instance["threshold"]) == balanced
            B = isqrt(P)
            if B*B == P:
                assert (best >= Q(C, C+2*B)) == balanced
            counts["partition_instances"] += 1

    for n in range(1, 5):
        for ss in product([Q(1, 3), Q(2, 5), Q(1, 2), Q(3, 4)], repeat=n):
            lo = [max(Q(0), 1-2*v) for v in ss]
            hi = [min(v, 1-v) for v in ss]
            for u in [Q(1, 4), Q(2, 3)]:
                values = []
                for bits in product([0, 1], repeat=n):
                    rows = [[v, l+(h-l)*bit, l+(h-l)*(1-bit)]
                            for v, l, h, bit in zip(ss, lo, hi, bits)]
                    assert all(sum(row) == 1 and min(row) >= 0 and row[0] >= max(row[1:])
                               for row in rows)
                    values.append(direct_posterior(u, rows)[0])
                    counts["low_support_vertex_posteriors"] += 1
                bounds = scalar_bounds(u, ss)
                assert bounds["minimum"] == min(values)
                assert bounds["maximum"] == max(values)
                assert direct_posterior(u, bounds["minimum_completion"])[0] == min(values)
                assert direct_posterior(u, bounds["maximum_completion"])[0] == max(values)
                rows = [[v, l+(h-l)/3, l+2*(h-l)/3] for v, l, h in zip(ss, lo, hi)]
                value = direct_posterior(u, rows)[0]
                assert min(values) <= value <= max(values)
                counts["low_support_interiors"] += 1

    for n in range(1, 5):
        for values in product([Q(1), Q(3, 2), Q(3)], repeat=n):
            all_sums = [prod(a if bit else 1 for a, bit in zip(values, bits)) +
                        prod(1 if bit else a for a, bit in zip(values, bits))
                        for bits in product([0, 1], repeat=n)]
            P = prod(values)
            for xs in product([Q(0), Q(1, 3), Q(1, 2), Q(1)], repeat=n):
                left = prod(1+(a-1)*x for a, x in zip(values, xs))
                right = prod(1+(a-1)*(1-x) for a, x in zip(values, xs))
                assert left*right >= P
                assert min(all_sums) <= left+right <= P+1
                counts["continuous_completions"] += 1

    rng = random.Random(201603)
    for n in range(0, 13):
        for _ in range(8):
            ratios = [1+Q(rng.randrange(20), rng.randrange(1, 12)) for _ in range(n)]
            P = prod(ratios)
            expected = min((z+P/z for z, _ in __import__("posterior").subset_products(ratios)),
                           default=Q(2))
            left, right, mask = closest_partition(ratios)
            assert left+right == expected
            assert left*right == P
            assert left == prod(a for i, a in enumerate(ratios) if mask & (1 << i))
            counts["mitm_instances"] += 1

    # Demonstrate that identical scalar reports really can have different exact posteriors.
    u, supports = Q(1, 2), [Q(3, 4), Q(3, 4)]
    aligned = [[supports[0], Q(1, 4), 0], [supports[1], Q(1, 4), 0]]
    split = [[supports[0], Q(1, 4), 0], [supports[1], 0, Q(1, 4)]]
    assert direct_posterior(u, aligned)[0] == Q(169, 234)
    assert direct_posterior(u, split)[0] == Q(169, 225)
    counts["example_posteriors"] = ["169/234", "169/225"]
    print(json.dumps({"result": "PASS", "checks": counts,
                      "lean_compiled": False}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
