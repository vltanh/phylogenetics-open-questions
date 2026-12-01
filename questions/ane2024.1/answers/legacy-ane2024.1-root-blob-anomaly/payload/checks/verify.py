#!/usr/bin/env python3
"""Exact independent four-label enumeration. No third-party dependencies.

This checks the finite-allocation formula, not all possible phylogenetic networks.
All fractions below are exact; the deterministic list of cases is reproducible.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random


def kernel(a, r):
    """P(A1 A2 | B1 B2), given the four attachment indices a.

    r[i] = 1 - exp(-t_i). The core is a star with one population edge per
    attachment. Any occupancy 3+1 or 4 is exchangeable on at least three
    lineages and gives probability 1/3. Otherwise each occupied pair can
    resolve the quartet before the four lineages reach the root.
    """
    counts = Counter(a)
    if max(counts.values()) >= 3:
        return F(1, 3)
    pairs = [i for i, n in counts.items() if n == 2]
    if not pairs:
        return F(1, 3)
    survive = F(1)
    for i in pairs:
        survive *= 1 - r[i]
    # With occupancy 2+2, either both pairs are matching or both are discordant.
    matching = a[0] == a[1] or a[2] == a[3]
    return (F(1) if matching else F(0)) * (1 - survive) + survive / 3


def enumerate_cf(r, g, d):
    return sum((g[i] * g[j] * d[k] * d[l] * kernel((i, j, k, l), r)
                for i, j, k, l in product(range(len(r)), repeat=4)), F(0))


def moments(r, g, d):
    A = sum((x * y * y for x, y in zip(r, g)), F(0))
    B = sum((x * y * y for x, y in zip(r, d)), F(0))
    C = sum((x * y * z for x, y, z in zip(r, g, d)), F(0))
    L = sum((x * (y - z) ** 2 for x, y, z in zip(r, g, d)), F(0))
    return A, B, C, L


def check(r, g, d):
    assert sum(g) == sum(d) == 1
    assert all(0 <= x <= 1 for x in r + g + d)
    A, B, C, L = moments(r, g, d)
    q = enumerate_cf(r, g, d)
    closed = F(1, 3) + F(2, 3) * (L - A * B + C * C)
    certified = F(1, 3) + F(2, 3) * ((1 - A) * L + (C - A) ** 2)
    assert q == closed == certified, (r, g, d, q, closed, certified)
    assert F(1, 3) <= q <= 1
    return q


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for x in range(n + 1):
            for rest in compositions(n - x, k - 1):
                yield (x,) + rest


def main():
    counts = {}
    for m in (1, 2, 3):
        vecs = [tuple(F(x, 3) for x in a) for a in compositions(3, m)]
        count = 0
        for r in product((F(0), F(1, 2), F(1)), repeat=m):
            for g, d in product(vecs, repeat=2):
                check(r, g, d)
                count += 1
        counts[str(m)] = count
    rng = random.Random(20261129)
    for m in (4, 5, 6, 8):
        for _ in range(12):
            r = tuple(F(rng.randrange(11), 10) for _ in range(m))
            gi = [rng.randrange(1, 9) for _ in range(m)]
            di = [rng.randrange(1, 9) for _ in range(m)]
            g = tuple(F(x, sum(gi)) for x in gi)
            d = tuple(F(x, sum(di)) for x in di)
            check(r, g, d)
        counts[str(m)] = 12
    r = (F(1, 2), F(2, 3), F(3, 4))
    g = (F(1, 2), F(1, 3), F(1, 6))
    d = (F(1, 6), F(1, 3), F(1, 2))
    q = check(r, g, d)
    report = {
        "method": "exact rational four-label enumeration versus grouped moment and square formulas",
        "cases_by_attachments": counts,
        "total_cases": sum(counts.values()),
        "three_attachment_witness": {
            "r": list(map(str, r)), "gamma": list(map(str, g)), "delta": list(map(str, d)),
            "cf": str(q), "excess_over_one_third": str(q - F(1, 3))
        },
        "lean_compiled": False,
        "scope": "Finite-allocation polynomial identity; not exhaustive over networks or all probabilities."
    }
    dest = Path(__file__).with_name("results.json")
    dest.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
