#!/usr/bin/env python3
"""Exact diagnostics for the new estimates. This is not a Lean/kernel check."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import random
import subprocess
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]


def convolve(a, b):
    out = defaultdict(F)
    for (x, y), p in a.items():
        for (u, v), q in b.items():
            out[x + u, y + v] += p * q
    return dict(out)


def block_law(L, S, q, pi):
    paired = {(x, y): q * (p if x == y else 0) + (1 - q) * p * pi[y]
              for x, p in pi.items() for y in pi}
    left = {(x, 0): p for x, p in pi.items()}
    right = {(0, x): p for x, p in pi.items()}
    law = {(0, 0): F(1)}
    for _ in range(S):
        law = convolve(law, paired)
    for _ in range(L - S):
        law = convolve(convolve(law, left), right)
    return law


def moment_checks():
    examples = [({-1: F(1, 2), 1: F(1, 2)}, 5),
                ({-3: F(1, 36), -1: F(1, 4), 0: F(4, 9),
                  1: F(1, 4), 3: F(1, 36)}, 3)]
    cases = 0
    for pi, largest in examples:
        assert sum(pi.values()) == 1
        assert sum(x * p for x, p in pi.items()) == 0
        assert sum(x * x * p for x, p in pi.items()) == 1
        k4 = sum(x**4 * p for x, p in pi.items())
        C = max(F(3), k4)
        for L in range(1, largest + 1):
            for S in range(L + 1):
                for q in [F(0), F(1, 3), F(1)]:
                    law = block_law(L, S, q, pi)
                    assert sum(law.values()) == 1
                    expectation = sum(x * y * p for (x, y), p in law.items())
                    second = sum((x * y)**2 * p for (x, y), p in law.items())
                    fourth = sum(x**4 * p for (x, y), p in law.items())
                    assert expectation == S * q
                    assert fourth == L * k4 + 3 * L * (L - 1)
                    assert second - expectation**2 <= C * L**2
                    cases += 1
    return cases


def pgf_checks():
    z, A = sp.symbols('z A', positive=True)
    lineage = (A + (1 - A) * z) / (1 + A - A * z)
    source = 1 / (1 + A - A * z)
    cases = 0
    for j in range(0, 6):
        for immortal in [0, 1]:
            pgf = lineage**j * source**immortal
            mean = sp.diff(pgf, z).subs(z, 1)
            var = sp.diff(pgf, z, 2).subs(z, 1) + mean - mean**2
            assert sp.simplify(mean - (j + immortal * A)) == 0
            assert sp.simplify(var - (2 * j * A + immortal * (A*A + A))) == 0
            cases += 1
    return cases


def family_map(n, rng, H=1):
    """An order-preserving birth-family record; original survival is independent data."""
    counts, originals, delta = [], [], 0
    for i in range(1, n + 1):
        steps = [k for k in [0, 1, 2] if -H <= delta + k - 1 <= H]
        k = rng.choice(steps)
        survives = k > 0 and bool(rng.randrange(2))
        originals.append(sum(counts) + 1 if survives else None)
        counts.append(k)
        delta += k - 1
    prefix = [0]
    for k in counts:
        prefix.append(prefix[-1] + k)
    return prefix, originals


def sandwich_checks():
    rng = random.Random(20261129)
    cases = 0
    for _ in range(500):
        N, L, H, B = 24, 4, 1, 2
        fa, ra = family_map(N, rng, H)
        fb, rb = family_map(N, rng, H)
        used = []
        for i in range(B):
            s, e = (2 * i + 1) * L, (2 * i + 2) * L
            for j in [s - H, s + H, e - H, e + H]:
                assert abs(fa[j] - j) <= H and abs(fb[j] - j) <= H
            shared = {j for j in range(1, N + 1) if ra[j - 1] is not None and rb[j - 1] is not None}
            inner = {j for j in shared if s + H < j <= e - H}
            outer = {j for j in shared if s - H < j <= e + H}
            actual = {j for j in shared if s < ra[j - 1] <= e and s < rb[j - 1] <= e}
            assert inner <= actual <= outer
            used.append(outer)
            cases += 1
        assert used[0].isdisjoint(used[1])
    return cases


def budget_checks():
    cases = 0
    for n, C, D, eps, delta in product([2, 3, 8], [3, 5], [1, 7],
                                      [F(1), F(1, 2)], [F(1), F(1, 3)]):
        B = ceil(F(16 * C * n*n, 1) / (delta * eps**2))
        L = ceil(F(2**21 * n*n * B*B * D, 1) / (delta * eps**2))
        H = int(eps * L / 16)
        R, s = eps * L / 8, eps / 2
        assert 2 * D <= H < F(L, 2)
        assert D <= B * L
        assert (2 * H + R) / L + s < eps
        terms = [F(3 * n * D, B * L), F(512 * n*n * B*B * L * D, H*H),
                 F(n*n * B * L, 1) / R**2, F(C * n*n, B) / s**2]
        assert all(t <= delta / 4 for t in terms)
        assert sum(terms) <= delta
        cases += 1
    return cases


def finite_probability_checks():
    law = [F(1, 6), F(1, 3), F(1, 2)]
    cases = 0
    for values in product(range(-2, 3), repeat=3):
        mean = sum(p*x for p, x in zip(law, values))
        var = sum(p*(x-mean)**2 for p, x in zip(law, values))
        for radius in [F(1, 2), F(1), F(2)]:
            tail = sum(p for p, x in zip(law, values) if abs(x-mean) >= radius)
            assert tail <= var / radius**2
            cases += 1
    return cases


def main():
    counts = {'prefix_pgf': pgf_checks(), 'block_laws': moment_checks(),
              'homology_sandwiches': sandwich_checks(), 'parameter_budgets': budget_checks(),
              'finite_chebyshev': finite_probability_checks()}
    subprocess.run(['python', str(ROOT/'lean/scripts/build_submission.py'), '--check'], check=True)
    print(counts)
    print('Exact diagnostics passed. No Lean compilation, kernel, comparator, or CTMC simulation claimed.')


if __name__ == '__main__':
    main()
