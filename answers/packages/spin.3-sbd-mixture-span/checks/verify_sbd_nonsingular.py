"""Independent rational witnesses for the nonsingular SBD star bridge.

The Lean proof uses annihilators of polynomial curves. This checker instead
constructs explicit Lagrange coefficients and reconstructs every pattern
coordinate from actual positive, nonsingular stationary star distributions.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
import json


def determinant(matrix):
    a = [list(row) for row in matrix]
    out = F(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return F(0)
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            out = -out
        d = a[i][i]
        out *= d
        for j in range(i + 1, len(a)):
            ratio = a[j][i] / d
            a[j] = [x - ratio * y for x, y in zip(a[j], a[i])]
    return out


def regularize(matrix, t):
    return [[(1-t)*v + t*int(a == b) for b, v in enumerate(row)]
            for a, row in enumerate(matrix)]


def star(pi, matrices):
    k, n = len(pi), len(matrices)
    return {x: sum(pi[r] * prod(matrices[i][r][x[i]] for i in range(n))
                   for r in range(k)) for x in product(range(k), repeat=n)}


def kernels(pi):
    k = len(pi)
    refresh = [list(pi) for _ in pi]
    result = [refresh]
    # A signed centered rank-one perturbation preserves row sums and pi.
    v = [F(-1)] + [F(int(j == 1)) for j in range(1, k)]
    u = [F(int(j == 0)) - pi[0] for j in range(k)]
    epsilon = min(pi) / 4
    result.append([[pi[b] + epsilon*u[a]*v[b] for b in range(k)]
                   for a in range(k)])
    if k >= 3:
        # Balanced directed cycle gives a genuinely nonreversible kernel.
        flux = [[F(0) for _ in pi] for _ in pi]
        for a, b in [(0, 1), (1, 2), (2, 0)]:
            flux[a][b], flux[b][a] = F(1), F(-1)
        epsilon = min(pi)**2 / 4
        result.append([[pi[b] + epsilon*flux[a][b]/pi[a] for b in range(k)]
                       for a in range(k)])
    if pi == [F(1, 2), F(1, 2)]:
        # Its regularization is singular at t=1/3, which must be excluded.
        result.append([[F(1, 4), F(3, 4)], [F(3, 4), F(1, 4)]])
    return result


def main():
    assertions = 0

    def check(condition):
        nonlocal assertions
        assertions += 1
        assert condition

    def good(pi, matrix, nonsingular=False):
        k = len(pi)
        check(all(v > 0 for row in matrix for v in row))
        check(all(sum(row) == 1 for row in matrix))
        check(all(sum(pi[a]*matrix[a][b] for a in range(k)) == pi[b]
                  for b in range(k)))
        if nonsingular:
            check(determinant(matrix) != 0)

    cases = []
    distributions = 0
    skipped_roots = 0
    for weights in [(1, 1), (1, 2), (1, 1, 1), (1, 2, 3), (1, 1, 1, 1), (1, 2, 3, 4)]:
        pi = [F(w, sum(weights)) for w in weights]
        choices = kernels(pi)
        for matrix in choices:
            good(pi, matrix)
        for n in range(5):
            for offset in range(len(choices)):
                matrices = [choices[(i+offset) % len(choices)] for i in range(n)]
                target = star(pi, matrices)
                times = []
                skipped = 0
                j = 1
                while len(times) <= n:
                    t = F(1, j+1)
                    j += 1
                    family = [regularize(m, t) for m in matrices]
                    if any(determinant(m) == 0 for m in family):
                        skipped += 1
                        continue
                    for m in family:
                        good(pi, m, nonsingular=True)
                    times.append(t)
                coefficients = [prod(-u/(t-u) for u in times if u != t) for t in times]
                check(sum(coefficients) == 1)
                laws = [star(pi, [regularize(m, t) for m in matrices]) for t in times]
                distributions += len(laws)
                for law in laws:
                    check(all(v > 0 for v in law.values()))
                    check(sum(law.values()) == 1)
                for x, value in target.items():
                    check(sum(c*law[x] for c, law in zip(coefficients, laws)) == value)
                skipped_roots += skipped
                cases.append({"weights": weights, "taxa": n, "offset": offset,
                              "interpolation_points": len(times), "excluded_roots": skipped})
    check(skipped_roots > 0)
    print(json.dumps({"status": "passed", "exact_assertions": assertions,
                      "positive_nonsingular_star_laws": distributions,
                      "reconstructed_star_laws": len(cases),
                      "excluded_singular_parameters": skipped_roots,
                      "cases": cases}, indent=2))


if __name__ == "__main__":
    main()
