#!/usr/bin/env python3
"""Independent exact checks; no Monte Carlo is used to establish a theorem.

The check computes first and second moments by a Markov reward recursion on
actual unordered coloured descendant-mass states. Pre-divergence state laws
are computed as exact sums of exponentials by solving the triangular forward
system. This route does not use the tagged-pair moment formula.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import importlib.util
import math
import random


@lru_cache(None)
def reward_moments(n, m, state):
    k = len(state)
    if k == 1:
        return F(0), F(0)
    rate = F(k * (k - 1), 2)
    unresolved = F(n * m - sum(a * b for a, b in state), n * m)
    e, e2 = F(0), F(0)
    for i in range(k):
        for j in range(i):
            a, b = state[i]
            c, d = state[j]
            child = tuple(sorted([v for h, v in enumerate(state) if h not in (i, j)]
                                 + [(a + c, b + d)]))
            m1, m2 = reward_moments(n, m, child)
            e += m1 / rate
            e2 += m2 / rate
    return unresolved / rate + e, 2 * unresolved ** 2 / rate ** 2 + 2 * unresolved * e / rate + e2


def branch_law(n, x):
    """Law of the mass partition at time tau when x=exp(-tau), exactly."""
    start = (1,) * n
    polynomials = {start: {n * (n - 1) // 2: F(1)}}
    for k in range(n, 1, -1):
        for state in [s for s in polynomials if len(s) == k]:
            exits = defaultdict(int)
            for i in range(k):
                for j in range(i):
                    child = tuple(sorted([v for h, v in enumerate(state) if h not in (i, j)]
                                         + [state[i] + state[j]]))
                    exits[child] += 1
            rchild = (k - 1) * (k - 2) // 2
            for child, multiplicity in exits.items():
                dest = polynomials.setdefault(child, {})
                for lam, c in polynomials[state].items():
                    assert lam != rchild
                    v = c * multiplicity / (rchild - lam)
                    dest[lam] = dest.get(lam, F(0)) + v
                    dest[rchild] = dest.get(rchild, F(0)) - v
    law = {s: sum(c * x ** lam for lam, c in coeff.items())
           for s, coeff in polynomials.items()}
    assert sum(law.values()) == 1 and all(v >= 0 for v in law.values())
    return law


def formula(n, m, x):
    shared = 2 - F(2, 3) * x
    disjoint = 2 - F(4, 3) * x + F(5, 9) * x * x
    return (2 + (n + m - 2) * shared + (n - 1) * (m - 1) * disjoint) / (n * m)


def branch_moments(n, m, x):
    result = [F(0), F(0)]
    for a, pa in branch_law(n, x).items():
        for b, pb in branch_law(m, x).items():
            state = tuple(sorted([(z, 0) for z in a] + [(0, z) for z in b]))
            r = reward_moments(n, m, state)
            for k in range(2):
                result[k] += pa * pb * r[k]
    return tuple(result)


def bern_law(ps):
    weights = [F(1)]
    for p in ps:
        new = [F(0)] * (len(weights) + 1)
        for k, w in enumerate(weights):
            new[k] += w * (1 - p)
            new[k + 1] += w * p
        weights = new
    return weights


def main():
    cases = 0
    for n in range(1, 6):
        for m in range(1, 6):
            for x in [F(0), F(1, 3), F(1, 2), F(1)]:
                e, e2 = branch_moments(n, m, x)
                assert e == 1
                assert e2 == formula(n, m, x), (n, m, x, e2, formula(n, m, x))
                assert 1 <= e2 <= 2
                cases += 1
    for q in range(8):
        ps = [F(1, 8)] * (2 * q + 1)
        weights = bern_law(ps)
        assert sum(weights[q+1:]) <= F(1, 2) ** (q + 1)
        assert sum(w * 4 ** k for k, w in enumerate(weights)) == F(11, 8) ** (2 * q + 1)
    module_path = Path(__file__).resolve().parents[1] / "prototype/imac.py"
    spec = importlib.util.spec_from_file_location("imac", module_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # Structural simulator checks; stochastic averages are deliberately not theorem tests.
    rng = random.Random(1701)
    for n, m in [(1, 1), (2, 3), (8, 13), (100, 50)]:
        for tau in [0, 0.4, 10]:
            value, events = module.locus_excess(n, m, tau, rng)
            assert value >= 0 and math.isfinite(value) and events == n + m - 1
    print(f"PASS: {cases} exact pre/post-divergence moment laws; 8 Bernoulli confidence laws; 12 simulator structural cases.")
    print(f"Memoized coloured-mass states: {reward_moments.cache_info().currsize}")


if __name__ == "__main__":
    main()
