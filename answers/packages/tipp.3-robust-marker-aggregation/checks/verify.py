#!/usr/bin/env python3
"""Independent finite exact checks; these supplement, not replace, the proofs."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from aggregate import conditional_profiles, decode, marker_paths


def powerset(xs):
    xs = tuple(xs)
    return [frozenset(c) for k in range(len(xs) + 1) for c in combinations(xs, k)]


def cut_size(supports, A):
    return sum(bool(set(s) & A) and bool(set(s) - A) for s in supports)


def projectively_equal(x, y):
    return all(x[i] * y[j] == y[i] * x[j] for i in range(len(x)) for j in range(len(x)))


def distance(supports, x, y):
    p = conditional_profiles(supports, dict(enumerate(x)))
    q = conditional_profiles(supports, dict(enumerate(y)))
    return sum(a != b for a, b in zip(p, q))


checks = 0
taxa = tuple(range(3))
possible = powerset(taxa)
cuts = [A for A in possible if A and len(A) < len(taxa)]
vectors = list(product((1, 2, 3), repeat=len(taxa)))
for selected in powerset(range(len(possible))):
    supports = [possible[i] for i in selected]
    lam = min(cut_size(supports, A) for A in cuts)
    for A in cuts:
        assert distance(supports, (1, 1, 1), tuple(2 if i in A else 1 for i in taxa)) == cut_size(supports, A)
        checks += 1
    for x in vectors:
        for y in vectors:
            if not projectively_equal(x, y):
                assert distance(supports, x, y) >= lam
                checks += 1
    for t in taxa[1:]:
        local = min(cut_size(supports, A) for A in cuts if (0 in A) != (t in A))
        assert marker_paths(taxa, supports, t, 0, local + 1) is None
        if local:
            assert len(marker_paths(taxa, supports, t, 0, local)) == local
        checks += 1

# Independent exhaustive error/erasure ambiguity at each small Hamming distance.
# A binary alphabet suffices for the midpoint construction, while the Lean proof
# covers every alphabet and any finite marker set.
for m in range(6):
    u = (0,) * m
    sets = powerset(range(m))
    for d in range(m + 1):
        v = (1,) * d + (0,) * (m - d)
        for r in range(3):
            for e in range(3):
                exists = False
                for E in sets:
                    if len(E) > e:
                        continue
                    for z in product((0, 1), repeat=m):
                        du = sum(u[i] != z[i] for i in range(m) if i not in E)
                        dv = sum(v[i] != z[i] for i in range(m) if i not in E)
                        if max(du, dv) <= r:
                            exists = True
                            break
                    if exists:
                        break
                assert exists == (d <= 2 * r + e)
                checks += 1

# Repeated supports are separate genes. Known calibration is heterogeneous.
rng = Random(20261129)
for n in range(2, 7):
    taxa = tuple(range(n))
    base = list(combinations(taxa, 2))
    for copies in (1, 2, 3):
        supports = base * copies
        lam = (n - 1) * copies
        weights = {t: Fraction(rng.randrange(1, 13)) for t in taxa}
        eff = [{t: Fraction(rng.randrange(1, 9), rng.randrange(1, 9)) for t in s} for s in supports]
        truth = {t: w / sum(weights.values()) for t, w in weights.items()}
        for r in range((lam - 1) // 2 + 1):
            for e in range(lam - 2 * r):
                for _ in range(4):
                    order = list(range(len(supports)))
                    rng.shuffle(order)
                    erased = frozenset(order[:e])
                    bad = order[e:e + r]
                    profiles = conditional_profiles(supports, weights, eff)
                    for g in erased:
                        profiles[g] = None
                    for g in bad:
                        vals = {t: Fraction(rng.randrange(1, 50)) for t in supports[g]}
                        tot = sum(vals.values())
                        profiles[g] = {t: v / tot for t, v in vals.items()}
                    answer, certificates = decode(taxa, supports, profiles, r, erased, eff)
                    assert answer == truth
                    for t, c in certificates.items():
                        used = [g for p in c["paths"] for g, _, _ in p]
                        assert len(set(used)) == len(used)
                        assert not (set(used) & erased)
                    checks += 1

print(f"PASS: {checks:,} exact cut, distance, ambiguity, flow, calibration and decoding checks")
