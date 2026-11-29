#!/usr/bin/env python3
"""Independent finite checks. Does not invoke Lean or approximate proof status."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import random

from calculator import (anchor_probability, forward, forward_rational_fast,
                        recovery_constant, recover, residual_certificate, weight)


def canon(blocks):
    return tuple(sorted(blocks))


@lru_cache(maxsize=None)
def actual_root_clade_probability(blocks, target):
    """Enumerate actual unordered Kingman mergers of labelled lineage blocks.

    All pairs are equally likely at each step. Stop when the target clade
    appears or a block crosses its boundary. No root-survival formula is
    used here.
    """
    if target in blocks:
        return F(1)
    if any(b & target and b & ~target for b in blocks):
        return F(0)
    if len(blocks) <= 1:
        return F(0)
    total = F(0)
    for i, j in combinations(range(len(blocks)), 2):
        merged = [b for k, b in enumerate(blocks) if k not in (i, j)]
        merged.append(blocks[i] | blocks[j])
        total += actual_root_clade_probability(canon(merged), target)
    return total / F(len(blocks) * (len(blocks) - 1), 2)


def all_bits(r):
    return product((0, 1), repeat=r)


def probability(x, b):
    answer = F(1)
    for p, bit in zip(x, b):
        answer *= p if bit else 1 - p
    return answer


def direct(x, s):
    r = len(x)
    q0 = F(0)
    q = [F(0)] * r
    for b in all_bits(r):
        mass = probability(x, b)
        w = weight(r + s + sum(b))
        q0 += mass * w
        for i in range(r):
            q[i] += mass * b[i] * w
    return q0, q


def main():
    counts = {"actual_root_clade_checks": 0, "actual_tree_mixture_checks": 0,
              "vertex_slope_checks": 0, "rational_forward_checks": 0,
              "global_inverse_checks": 0, "boundary_ratio_checks": 0,
              "numerical_roundtrips": 0}
    for k in range(2, 9):
        blocks = tuple(1 << i for i in range(k))
        full = (1 << k) - 1
        for focal in range(k):
            assert actual_root_clade_probability(blocks, full ^ (1 << focal)) == weight(k)
            counts["actual_root_clade_checks"] += 1
    for r in range(1, 4):
        for s in (1, 2):
            x = [F(i + 1, r + 2) for i in range(r)]
            q0, q = direct(x, s)
            n = 2 * r + s
            full = (1 << n) - 1
            actual = [F(0)] * (r + 1)
            for b in all_bits(r):
                blocks = []
                for i, bit in enumerate(b):
                    a, c = 1 << (2 * i), 1 << (2 * i + 1)
                    blocks.extend([a, c] if bit else [a | c])
                blocks.extend(1 << (2 * r + k) for k in range(s))
                for j, omitted in enumerate([2 * r] + [2 * i for i in range(r)]):
                    actual[j] += probability(x, b) * actual_root_clade_probability(
                        canon(blocks), full ^ (1 << omitted))
                    counts["actual_tree_mixture_checks"] += 1
            assert actual == [q0] + q
    for r in range(1, 6):
        for s in (1, 2):
            c = recovery_constant(r, s)
            for I in all_bits(r):
                for b in all_bits(r):
                    for j in range(r):
                        if b[j]:
                            continue
                        bplus = list(b)
                        bplus[j] = 1
                        old = sum(u * v for u, v in zip(I, b)) * weight(r + s + sum(b))
                        new = sum(u * v for u, v in zip(I, bplus)) * weight(r + s + sum(bplus))
                        assert new - old >= c if I[j] else new - old <= 0
                        counts["vertex_slope_checks"] += 1
    rng = random.Random(20110806)
    for r in range(1, 8):
        for s in (1, 2, 4):
            for _ in range(30):
                x = [F(rng.randrange(11), 10) for _ in range(r)]
                y = [F(rng.randrange(11), 10) for _ in range(r)]
                q0, qx = direct(x, s)
                qy = forward_rational_fast(y, s)
                assert qx == forward(x, s) == forward_rational_fast(x, s)
                assert q0 == anchor_probability(x, s)
                counts["rational_forward_checks"] += 1
                assert sum(abs(a-b) for a, b in zip(qx, qy)) >= \
                    recovery_constant(r, s) * sum(abs(a-b) for a, b in zip(x, y))
                assert sum(abs(a-b) for a, b in zip(x, y)) <= residual_certificate(y, qx, s)
                counts["global_inverse_checks"] += 1
                for i, p in enumerate(x):
                    ratio = qx[i] / q0
                    assert (ratio == 0) == (p == 0)
                    assert (ratio == 1) == (p == 1)
                    counts["boundary_ratio_checks"] += 1
    examples = []
    for r in (1, 2, 4, 8, 12, 16):
        x = [F(2 + (5 * i) % 13, 17) for i in range(r)]
        q = forward_rational_fast(x, 1)
        fit = recover([float(p) for p in q], 1)
        error = sum(abs(float(a)-b) for a, b in zip(x, fit["split_probabilities"]))
        assert error < 1e-6
        assert error <= fit["numerical_l1_inverse_bound"] + 1e-10
        examples.append({"r": r, "l1_split_error": error,
                         "l1_clade_residual": fit["l1_residual"],
                         "numerical_inverse_bound": fit["numerical_l1_inverse_bound"]})
        counts["numerical_roundtrips"] += 1
    report = {"status": "passed", "counts": counts, "root_dp_cache": actual_root_clade_probability.cache_info()._asdict(),
              "roundtrips": examples,
              "scope": "Finite computational checks, independent of uncompiled Lean drafts; no kernel verification."}
    destination = Path(__file__).with_name("exact-check-results.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
