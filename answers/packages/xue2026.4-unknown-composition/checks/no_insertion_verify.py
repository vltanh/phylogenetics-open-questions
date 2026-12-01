#!/usr/bin/env python3
"""Independent exact checks of the zero-insertion classification.

Build the actual joint law of the two descendant symbol counts by convolving
three-outcome ancestor laws.  No symbolic moment formula is used to construct
the laws.  Finite checks supplement the source-reviewed general proof draft;
they do not constitute Lean kernel verification.
"""
from collections import defaultdict
from fractions import Fraction as Q
import json

import sympy as sp


def law(M, a, beta, p, d):
    out = {(0, 0): Q(1)}
    for i in range(M):
        one = (beta - d) * p + (d if i < a else 0)
        step = {(0, 0): 1 - beta, (1, 0): beta - one, (0, 1): one}
        nxt = defaultdict(Q)
        for (x, y), mass in out.items():
            for (u, v), prob in step.items():
                nxt[x + u, y + v] += mass * prob
        out = {key: value for key, value in nxt.items() if value}
    assert all(value >= 0 for value in out.values())
    assert sum(out.values()) == 1
    return out


def cumulants(dist):
    f1 = sum(mass * y for (_, y), mass in dist.items())
    f2 = sum(mass * y * (y - 1) for (_, y), mass in dist.items())
    f3 = sum(mass * y * (y - 1) * (y - 2) for (_, y), mass in dist.items())
    return f1, f2 - f1**2, f3 - 3 * f2 * f1 + 2 * f1**3


def predicted_fibre(M, beta, lhs, rhs):
    a, p, d = lhs
    b, q, e = rhs
    if 0 < a < M:
        return d == e and a == b and (p == q or d == beta)
    return b in (0, M) and M * (beta - d) * p + a * d == M * (beta - e) * q + b * e


def main():
    M, a, beta, p, d = sp.symbols("M a beta p d")
    r0 = (beta - d) * p
    r1 = r0 + d
    u = a * r1 + (M - a) * r0
    k2 = -(a * r1**2 + (M - a) * r0**2)
    k3 = 2 * (a * r1**3 + (M - a) * r0**3)
    V = -M * k2 - u**2
    T = M**2 * k3 / 2 + 3 * M * u * k2 + 2 * u**3
    identities = [V - a * (M - a) * d**2,
                  T - V * (M - 2 * a) * d,
                  T**2 + 4 * V**3 - (M * V * d)**2]
    assert all(sp.expand(expr) == 0 for expr in identities)

    distributions = comparisons = inverses = nontrivial_collisions = 0
    for m in range(1, 6):
        for bta in (Q(1, 2), Q(1)):
            cases = []
            for count in range(m + 1):
                for reset in (Q(0), Q(1, 3), Q(1, 2), Q(2, 3), Q(1)):
                    for decay in (bta / 4, bta / 2, bta):
                        params = (count, reset, decay)
                        dist = law(m, count, bta, reset, decay)
                        obs = cumulants(dist)
                        mean, second, third = obs
                        spread = -m * second - mean**2
                        skew = Q(m**2, 2) * third + 3 * m * mean * second + 2 * mean**3
                        assert spread == count * (m - count) * decay**2
                        assert skew == spread * (m - 2 * count) * decay
                        assert skew**2 + 4 * spread**3 == (m * spread * decay)**2
                        if 0 < count < m:
                            root = sp.sqrt(sp.Rational(skew**2 + 4 * spread**3))
                            recovered_d = root / sp.Rational(m * spread)
                            recovered_a = (m - sp.Rational(skew) /
                                           (sp.Rational(spread) * recovered_d)) / 2
                            assert recovered_d == decay
                            assert recovered_a == count
                            if decay != bta:
                                recovered_p = (sp.Rational(mean) - recovered_a * recovered_d) / (
                                    m * (sp.Rational(bta) - recovered_d))
                                assert recovered_p == reset
                            inverses += 1
                        cases.append((params, dist, obs))
                        distributions += 1
            for i, (left, ldist, lobs) in enumerate(cases):
                for right, rdist, robs in cases[i:]:
                    expected = predicted_fibre(m, bta, left, right)
                    assert (lobs == robs) == expected, (m, bta, left, right)
                    # The classified moment fibres are also exactly the full
                    # joint-count-law fibres in these independent checks.
                    assert (ldist == rdist) == expected, (m, bta, left, right)
                    nontrivial_collisions += expected and left != right
                    comparisons += 1

    # A monochromatic root can be confused with the opposite root, even at
    # positive substitution; the identified effective one-probability is 1/2.
    assert law(3, 0, Q(1), Q(2, 3), Q(1, 4)) == law(3, 3, Q(1), Q(1, 3), Q(1, 4))
    # With no substitution, reset composition is unused even for mixed roots.
    assert law(4, 2, Q(3, 4), Q(0), Q(3, 4)) == law(4, 2, Q(3, 4), Q(1), Q(3, 4))
    print(json.dumps({"symbolic_identities": len(identities),
                      "exact_joint_count_laws": distributions,
                      "exact_fibre_comparisons": comparisons,
                      "mixed_root_inverses": inverses,
                      "nontrivial_equal_laws": nontrivial_collisions,
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
