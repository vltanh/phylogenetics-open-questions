#!/usr/bin/env python3
"""Independent exhaustive checks, not substitutes for the universal proofs."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from random import Random

from certified_align import Weights, jc_pip, render_alignment, solve, suffix_products


def paths(m, n):
    if m == n == 0:
        yield ""
    if m and n:
        for p in paths(m - 1, n - 1):
            yield "M" + p
    if m:
        for p in paths(m - 1, n):
            yield "X" + p
    if n:
        for p in paths(m, n - 1):
            yield "Y" + p


def raw_score(w, path, i=0, j=0):
    score = Q(1)
    for step in path:
        if step == "M":
            score *= w.pair[i][j]
            i, j = i + 1, j + 1
        elif step == "X":
            score *= w.left[i]
            i += 1
        else:
            score *= w.right[j]
            j += 1
    return score


def brute(w):
    profile = defaultdict(lambda: Q(0))
    count = 0
    for p in paths(len(w.left), len(w.right)):
        count += 1
        profile[len(p)] = max(profile[len(p)], raw_score(w, p) / factorial(len(p)))
    return dict(profile), count


def recursive_frontier(w, horizon):
    m, n = len(w.left), len(w.right)
    d = suffix_products(w)

    @lru_cache(None)
    def f(h, k, i, j):
        if i == m and j == n:
            return Q(0)
        if h == 0:
            r = max(m - i, n - j)
            return d[i][j] * Q(factorial(k), factorial(k + r))
        options = []
        if i < m and j < n:
            options.append(w.pair[i][j] * f(h - 1, k + 1, i + 1, j + 1) / (k + 1))
        if i < m:
            options.append(w.left[i] * f(h - 1, k + 1, i + 1, j) / (k + 1))
        if j < n:
            options.append(w.right[j] * f(h - 1, k + 1, i, j + 1) / (k + 1))
        return max(options)

    return f(horizon, 0, 0, 0)


def main():
    literal_paths = 0
    family_instances = 0
    for n in range(2, 7):
        x, y = "C" + "A" * (n - 1), "T" * (n - 1) + "C"
        R = Q(2 * factorial(2 * n - 1), factorial(n))
        w = jc_pip(x, y, Q(8, R + 3), Q(1, 2), (R - 1) / (R + 3))
        profile, count = brute(w)
        literal_paths += count
        common = Q(1, R + 3) ** (2 * n)
        expected = {k: common * (R if k == 2 * n - 1 else 1) / factorial(k)
                    for k in range(n, 2 * n + 1)}
        assert profile == expected
        assert solve(w)["score"] == max(profile.values())
        family_instances += 1

    for R in (Q(21), Q(40), Q(100), Q(10000)):
        w = jc_pip("CAA", "TTC", 8 / (R + 3), Q(1, 2), (R - 1) / (R + 3))
        profile, count = brute(w)
        literal_paths += count
        assert profile[4] < profile[3] < profile[5] and profile[6] < profile[5]
        assert profile[5] / profile[3] == R / 20
        assert solve(w)["length"] == 5
        family_instances += 1

    # Long delayed peaks check the literal DP, not enumeration of all paths.
    for patience in range(1, 16):
        n = patience + 2
        R = Q(2 * factorial(2 * n - 1), factorial(n))
        w = jc_pip("C" + "A" * (n - 1), "T" * (n - 1) + "C",
                   8 / (R + 3), Q(1, 2), (R - 1) / (R + 3))
        full, safe = solve(w, certified=False), solve(w)
        f = full["profile"]
        assert all(f[k + 1] < f[k] for k in range(n, n + patience))
        assert f[n + patience + 1] == 2 * f[n]
        assert safe["score"] == full["score"] and safe["length"] == 2 * n - 1
        family_instances += 1

    # Keep rho fixed; these weights still satisfy the exact special family.
    prescribed_instances = 0
    for rho in (Q(1, 10), Q(1), Q(3), Q(12)):
        for r in (Q(10), Q(20), Q(100)):
            d, z = r / (r + 1), 1 - rho / (r * (r + 1))
            R, g = 4 * r * (r + 1) / rho - 3, rho / (4 * (r + 1))
            w = jc_pip("CAA", "TTC", rho, d, z)
            assert w.left[0] == g and w.pair[0][2] == R * g**2
            assert w.pair[0][0] == g**2
            got = solve(w, certified=False)["profile"]
            assert got[5] / got[3] == R / 20
            prescribed_instances += 1

    rng = Random(20261129)
    generic_instances = frontier_equalities = suffix_inequalities = 0
    for m in range(5):
        for n in range(5):
            for trial in range(8):
                w = Weights(tuple(tuple(Q(rng.randrange(0, 21), rng.randrange(1, 9))
                                        for _ in range(n)) for _ in range(m)),
                            tuple(Q(rng.randrange(0, 21), rng.randrange(1, 9)) for _ in range(m)),
                            tuple(Q(rng.randrange(0, 21), rng.randrange(1, 9)) for _ in range(n)))
                expected, count = brute(w)
                literal_paths += count
                full = solve(w, certified=False)
                assert full["profile"] == expected
                for strict in (False, True):
                    safe = solve(w, preserve_all=strict)
                    assert safe["score"] == max(expected.values())
                    assert raw_score(w, safe["path"]) / factorial(safe["length"]) == safe["score"]
                for h, bound in full["bounds"].items():
                    assert bound == recursive_frontier(w, h)
                    assert all(v <= bound for k, v in expected.items() if k > h)
                    frontier_equalities += 1
                # Every literal suffix and starting offset, including zero weights.
                d = suffix_products(w)
                for i in range(m + 1):
                    for j in range(n + 1):
                        for p in paths(m - i, n - j):
                            raw = raw_score(w, p, i, j)
                            assert raw <= d[i][j]
                            for k in (0, 1, m + n):
                                r = max(m - i, n - j)
                                assert raw * Q(factorial(k), factorial(k + len(p))) <= \
                                    d[i][j] * Q(factorial(k), factorial(k + r))
                                suffix_inequalities += 1
                generic_instances += 1

    print(f"PASS: {literal_paths} literal complete paths; {family_instances} family instances; "
          f"{prescribed_instances} fixed-rho instances; {generic_instances} general weight matrices; "
          f"{frontier_equalities} frontier identities; {suffix_inequalities} exact suffix inequalities")
    witness = solve(jc_pip("CAA", "TTC", Q(8, 43), Q(1, 2), Q(39, 43)))
    print("Witness:", witness)
    print("Alignment:", render_alignment("CAA", "TTC", witness["path"]))


if __name__ == "__main__":
    main()
