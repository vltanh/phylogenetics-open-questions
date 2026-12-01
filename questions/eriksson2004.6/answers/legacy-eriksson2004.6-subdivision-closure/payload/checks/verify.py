#!/usr/bin/env python3
"""Independent exact checks of powers, subdivision marginals, and constructive error budgets.

Uses only Python's standard library. These finite checks do not certify the
universal closure theorem or Lean elaboration.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path


def kernel(a, b):
    a, b = F(a), F(b)
    return ((1 - a, a), (b, 1 - b))


IDENTITY = kernel(0, 0)


def spectral(p, t):
    return kernel(p * (1 - t), (1 - p) * (1 - t))


def multiply(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def power(A, m):
    result = IDENTITY
    while m:
        if m & 1:
            result = multiply(result, A)
        A = multiply(A, A)
        m //= 2
    return result


def normal_form(A):
    a, b = A[0][1], A[1][0]
    return (F(1, 2) if a + b == 0 else a / (a + b), 1 - a - b)


def stochastic(A):
    return all(0 <= value <= 1 for row in A for value in row) and all(sum(row) == 1 for row in A)


def row_error(A, B):
    return max(abs(A[0][1] - B[0][1]), abs(A[1][0] - B[1][0]))


def positive_grid(r, target, epsilon):
    assert 0 < r < 1 and 0 <= target <= 1 and 1 - r < epsilon
    m, value = 1, r
    while abs(value - target) >= epsilon:
        m += 1
        value *= r
    return m


def signed_grid(r, target, epsilon):
    assert 0 < r < 1 and -1 <= target <= 1 and 3 * (1 - r) < epsilon
    magnitude = abs(target)
    n = positive_grid(r * r, magnitude, epsilon - (1 - r))
    return 2 * n + (1 if target < 0 else 0)


def approximate(p, targets, epsilon, family, base=None):
    if family == "positive":
        r = 1 - min(epsilon / 4, F(1, 4))
        A = spectral(p, r)
        lengths = [positive_grid(r, t, epsilon) for t in targets]
    elif family == "symmetric":
        assert p == F(1, 2)
        r = 1 - min(epsilon / 8, F(1, 4))
        A = spectral(p, -r)
        lengths = [signed_grid(r, t, epsilon) for t in targets]
    else:
        assert family == "discrete" and -1 < base < 0
        A = spectral(p, base)
        lengths = []
        for t in targets:
            m, value = 1, base
            while (abs(value) >= epsilon if t == 0 else value != t):
                m += 1
                value *= base
                assert m < 100000, "Malformed discrete target"
            lengths.append(m)
    assert stochastic(A)
    for t, m in zip(targets, lengths):
        assert m >= 1 and row_error(power(A, m), spectral(p, t)) < epsilon
    return A, lengths


def path_marginal(A, m, start, end):
    if m == 0:
        return F(start == end)
    total = F(0)
    for hidden in product(range(2), repeat=m - 1):
        labels = (start, *hidden, end)
        weight = F(1)
        for i in range(m):
            weight *= A[labels[i]][labels[i + 1]]
        total += weight
    return total


def joint(parents, matrices, root):
    assert len(parents) == len(matrices)
    assert all(0 <= p <= e for e, p in enumerate(parents))
    out = {}
    for states in product(range(2), repeat=len(parents) + 1):
        weight = root[states[0]]
        for e, parent in enumerate(parents):
            weight *= matrices[e][states[parent]][states[e + 1]]
        out[states] = weight
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return out


def marginal(distribution, vertices):
    out = {}
    for states, weight in distribution.items():
        image = tuple(states[v] for v in vertices)
        out[image] = out.get(image, F(0)) + weight
    return out


def tv(P, Q):
    assert P.keys() == Q.keys()
    return sum(abs(P[x] - Q[x]) for x in P) / 2


def main():
    bases = [kernel(F(a, 4), F(b, 4)) for a, b in product(range(5), repeat=2)]
    power_checks = path_checks = construction_checks = tree_checks = conditional_checks = 0
    largest_subdivision_length = 0
    for A in bases:
        p, t = normal_form(A)
        assert stochastic(A) and A == spectral(p, t)
        for m in range(9):
            assert power(A, m) == spectral(p, t ** m)
            power_checks += 1
        for m in range(1, 7):
            for i, j in product(range(2), repeat=2):
                assert path_marginal(A, m, i, j) == power(A, m)[i][j]
                path_checks += 1

    examples = [
        (F(0), [F(0), F(1, 4), F(2, 3), F(1)], "positive", None),
        (F(1, 3), [F(0), F(1, 4), F(2, 3), F(1)], "positive", None),
        (F(1), [F(0), F(1, 4), F(2, 3), F(1)], "positive", None),
        (F(1, 2), [F(-1), F(-1, 3), F(0), F(1)], "symmetric", None),
        (F(1, 2), [F(1, 5), F(-4, 5), F(1, 2), F(-1, 8)], "symmetric", None),
        (F(1, 3), [F(-1, 2), F(1, 4), F(-1, 8), F(0)], "discrete", F(-1, 2)),
        (F(2, 5), [F(-1, 3), F(1, 9), F(1, 81), F(0)], "discrete", F(-1, 3)),
    ]
    for p, targets, family, base in examples:
        for epsilon in [F(1, 10), F(1, 25)]:
            A, lengths = approximate(p, targets, epsilon, family, base)
            construction_checks += len(targets)
            largest_subdivision_length = max(largest_subdivision_length, *lengths)
            target_matrices = [spectral(p, t) for t in targets]
            approx_matrices = [power(A, m) for m in lengths]
            for parents in [(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 2, 3)]:
                for root in [(F(1, 2), F(1, 2)), (F(1, 3), F(2, 3))]:
                    P = joint(parents, target_matrices, root)
                    Q = joint(parents, approx_matrices, root)
                    bound = sum(row_error(M, N) for M, N in zip(target_matrices, approx_matrices))
                    assert tv(P, Q) <= bound < len(parents) * epsilon
                    leaves = tuple(v for v in range(1, len(parents) + 1) if v not in parents)
                    assert tv(marginal(P, leaves), marginal(Q, leaves)) <= tv(P, Q)
                    tree_checks += 1
                    for e, parent in enumerate(parents):
                        for i, j in product(range(2), repeat=2):
                            parent_mass = sum(w for s, w in P.items() if s[parent] == i)
                            pair_mass = sum(w for s, w in P.items() if (s[parent], s[e + 1]) == (i, j))
                            assert pair_mass == parent_mass * target_matrices[e][i][j]
                            assert parent_mass * abs(target_matrices[e][i][j] - approx_matrices[e][i][j]) <= 4 * tv(P, Q)
                            conditional_checks += 1

    obstruction = [spectral(F(1, 3), F(-1, 4)), spectral(F(1, 3), F(1, 2))]
    assert multiply(*obstruction) == multiply(*reversed(obstruction))
    assert all(value > 0 for A in obstruction for row in A for value in row)
    assert F(1, 2) > F(1, 2) ** 2
    P = joint((0, 0), obstruction, (F(1, 2), F(1, 2)))
    assert min(P.values()) > 0
    assert all(sum(w for s, w in P.items() if s[0] == i) == F(1, 2) for i in range(2))
    result = {
        "status": "passed",
        "arithmetic": "exact rational arithmetic",
        "normal_forms_and_power_checks": power_checks,
        "literal_hidden_path_checks": path_checks,
        "constructive_coordinate_checks": construction_checks,
        "tree_and_leaf_tv_checks": tree_checks,
        "conditional_recovery_checks": conditional_checks,
        "largest_subdivision_length": largest_subdivision_length,
        "positive_commuting_star_obstruction_checked": True,
        "lean_compiled": False,
        "scope": "Finite independent checks, not a proof of universal closure or Lean elaboration",
    }
    (Path(__file__).resolve().parent / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
