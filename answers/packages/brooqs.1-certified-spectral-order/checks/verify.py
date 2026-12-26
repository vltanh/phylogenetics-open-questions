"""Exact rational certificates for BROOQS's population spectral orders."""
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, product
from math import comb, prod
import json
import re
from pathlib import Path


def matrix(gamma, survival):
    """Sum one-lineage MSC quartet laws over the two parental trees."""
    n = len(survival) + 2
    rows = [[Q(0) for _ in range(n)] for _ in range(n)]
    for weight, order in ((gamma, list(range(n))),
                          (1 - gamma, list(range(1, n)) + [0])):
        for a, b, c, d in combinations(order, 4):
            minor = prod(survival[b - 1:c - 1]) / 3
            major = 1 - 2 * minor
            for i, j in combinations((a, b, c, d), 2):
                rows[i][j] += weight * (major if (i, j) in ((a, b), (c, d)) else minor)
                rows[j][i] = rows[i][j]
    assert all(sum(row) == comb(n - 1, 3) for row in rows)
    return rows


def inertia_above(square, threshold):
    """Positive pivots in LDL^T, which count eigenvalues above threshold."""
    n = len(square)
    work = [[square[i][j] - (threshold if i == j else 0)
             for j in range(n)] for i in range(n)]
    positive = 0
    for k in range(n):
        pivot = work[k][k]
        assert pivot != 0
        positive += pivot > 0
        for i in range(k + 1, n):
            for j in range(i, n):
                work[j][i] -= work[i][k] * work[j][k] / pivot
    return positive


def wedge(p, q):
    return p[0] * q[1] - p[1] * q[0]


def cyclic_order(points):
    def half(p):
        return int(p[1] < 0 or (p[1] == 0 and p[0] < 0))

    def compare(i, j):
        p, q = points[i], points[j]
        if half(p) != half(q):
            return half(p) - half(q)
        cross = wedge(p, q)
        assert cross != 0
        return -1 if cross > 0 else 1

    result = sorted(range(len(points)), key=cmp_to_key(compare))
    start = result.index(0)
    result = result[start:] + result[:start]
    return result


def check_certificate(item):
    gamma = Q(item["gamma"])
    survivals = [Q(x) for x in item["survivals"]]
    assert 0 < gamma < 1 and all(0 < x < 1 for x in survivals)
    F = matrix(gamma, survivals)
    n = len(F)
    rho = comb(n - 1, 3)
    epsilon = Q(item["error"])
    radius = Q(item["radius"])
    centers = [Q(x) for x in item["eigenvalues"]]
    intervals = [(center - radius, center + radius) for center in centers]
    assert epsilon > 0 and radius > 0 and len(intervals) == 3
    assert len(centers) == 3
    for k, (low, high) in enumerate(intervals):
        assert inertia_above(F, low) == k + 2
        assert inertia_above(F, high) == k + 1
        assert high < (rho if k == 0 else intervals[k - 1][0])

    vectors = [[Q(entry) for entry in col] for col in item["vectors"]]
    assert len(vectors) == 2
    for k, (vector, center) in enumerate(zip(vectors, centers)):
        assert len(vector) == n
        separation = min((rho if k == 0 else intervals[k - 1][0]) - center,
                         center - intervals[k + 1][1])
        assert separation > 0
        norm_error = abs(sum(x * x for x in vector) - 1)
        residual = [sum(a * b for a, b in zip(row, vector)) - center * x
                    for row, x in zip(F, vector)]
        # Orthogonal projection onto the other eigenvectors has norm at most
        # residual norm / separation. Normalize the component on this axis.
        allowed = epsilon - norm_error
        assert allowed > 0
        assert 4 * sum(x * x for x in residual) < (allowed * separation) ** 2

    points = list(zip(*vectors))
    assert all(x * x + y * y < 4 for x, y in points)
    order = cyclic_order(points)
    assert order == item["oriented_order"]
    for i, j in zip(order, order[1:] + order[:1]):
        assert wedge(points[i], points[j]) > 8 * epsilon
    undirected = min(order, order[:1] + order[:0:-1])
    assert undirected == item["reported_order"]

    # The sign of this boundary wedge distinguishes the 19/20 examples.
    sign_lo, sign_hi = map(Q, item["last_true_wedge"])
    last = wedge(points[-2], points[-1])
    if order[1] > order[-1]:
        last = -last
    assert sign_lo < last - 6 * epsilon < last + 6 * epsilon < sign_hi
    if n == 5:
        assert gamma == 1 - Q(1, 10**6)
        assert survivals == [Q(1, 10), 1-Q(1, 10**8), 1-Q(1, 10**13)]
        assert undirected == list(range(n))
    else:
        assert gamma == Q(4999, 5000) and n in (19, 20)
        assert survivals == [Q(1, 10**5) if i in {n-8, n-6, n-3} else 1-Q(1, 10**6)
                             for i in range(n-2)]
        assert undirected == (list(range(19)) if n == 19 else list(range(17)) + [19, 17, 18])
        limits = (180, 181) if n == 19 else (-54, Q(-539, 10))
        assert [sign_lo, sign_hi] == [v / Q(10**9) for v in limits]
        assert intervals[1][0] - intervals[2][1] > 3
        assert all(wedge(points[i], points[j]) > Q(1, 10**8) + 6 * epsilon
                   for i, j in zip(order, order[1:] + order[:1]))
        check_lean_trial(F, undirected)
    return undirected


def check_lean_trial(F, order):
    """Check the integer tables with rational Laplacian and Gram products."""
    n = len(F)
    text = (Path(__file__).resolve().parents[1] /
            f"lean/CycleSpectral/Trial{n}.lean").read_text()
    data = text.split('def trial : Table := table', 1)[1].split('def orderN', 1)[0]
    w = json.loads(data)
    a, b = (864, 867) if n == 19 else (1025, 1028)
    M = 10**20
    R = 10**6
    assert len(w) == n and all(len(row) == n for row in w)
    assert all(type(x) is int for row in w for x in row)
    values = [int(x) for x in re.findall(r'def eigen[₁₂] : ℕ := (\d+)', text)]
    assert len(values) == 2
    assert 1 < Q(values[0], M) < 699 and 701 < Q(values[1], M) < b - 1
    Lw = [[sum(z * (v[i] - x) for z, x in zip(row, v))
            for i, row in enumerate(F)] for v in w]

    def dot(x, y):
        return sum(i*j for i, j in zip(x, y))

    N = [[dot(x, y) for y in w] for x in w]
    G = [[dot(x, y) for y in Lw] for x in w]
    for x, indices, sign in ((250, range(1, n), 1), (700, range(2), -1),
                             (700, range(2, n), 1), (a, range(3), -1), (b, range(3, n), 1)):
        for i in indices:
            off = sum(abs(G[i][j] - x*N[i][j]) for j in indices if j != i)
            assert off < sign*(G[i][i] - x*N[i][i])
    for k, t in enumerate(values, 1):
        assert abs(N[k][k]-M**2) <= M*R
        assert sum((y - Q(t, M)*x)**2 for x, y in zip(w[k], Lw[k])) <= R**2
    points = list(zip(w[1], w[2]))
    seq = order[n-4:] + order[:n-4]
    for k, i in enumerate(seq):
        assert (points[i][1] < -10*R if k < n-2 else points[i][1] > 10*R)
        assert wedge(points[i], points[seq[(k+1) % n]]) * 10**8 > 2*M**2
    lo, hi = (180001, 180999) if n == 19 else (-53999, -53901)
    assert lo*M**2 < wedge(points[-2], points[-1])*10**12 < hi*M**2


def check_pentagon():
    """Cross-check the cyclic tridiagonal identity with asymmetric survivals."""
    values = (Q(1, 10**6), Q(1, 3), Q(1, 2), Q(4, 5), 1 - Q(1, 10**6))
    for g, a, b, c in product(values, repeat=4):
        F = matrix(g, [a, b, c])
        k = [g*(1-a)*(3+b), (1-g)*(1-b)*(3+c), 0, g*(1-b)*(3+a), (1-g)*(1-c)*(3+b)]
        assert all(k[i] == F[i][(i+1) % 5] + F[(i-1) % 5][(i+2) % 5] -
                   F[(i-1) % 5][(i+1) % 5] - F[i][(i+2) % 5] for i in range(5))
        T = [[Q(0)]*5 for _ in range(5)]
        for i in range(5):
            T[i][i] = Q(2, 3)*(k[i-1] + k[i])
            T[i][(i+1) % 5] = T[(i+1) % 5][i] = k[i]
        mean = [sum(row) / 5 for row in T]
        for i, j in product(range(5), repeat=2):
            ptp = T[i][j] - mean[i] - mean[j] + sum(mean) / 5
            assert 4*(i == j) - F[i][j] == (5+sum(k)/6)*((i == j) - Q(1, 5)) - ptp


def check_small_formulas():
    for length in (2, 3):
        for g, a, b in product([Q(1, 5), Q(1, 2), Q(4, 5)], repeat=3):
            if length == 2:
                F = matrix(g, [1 - a, 1 - b])
                assert F[0][1] - F[0][2] == g * a
                assert F[0][3] - F[0][2] == (1 - g) * b
                for j in range(1, 4):
                    k, l = sorted(set(range(1, 4)) - {j})
                    assert F[0][j] == F[k][l]
            elif g == Q(1, 2):
                F = matrix(g, [1 - a, 1 - b, 1 - a])
                R = [[6 * (F[i][j] - (i != j)) for j in range(5)] for i in range(5)]
                u, v = a * (4 - b), b * (4 - a)
                expected = [[0, u, -u, -u, u], [u, 0, 2*v, -v, -u-v],
                            [-u, 2*v, 0, 4*a-4*b, -v],
                            [-u, -v, 4*a-4*b, 0, 2*v], [u, -u-v, -v, 2*v, 0]]
                assert R == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this checker with Python assertions enabled.")
    check_small_formulas()
    check_pentagon()
    print("Exact four-cycle and pentagon identities passed.")
    records = json.loads(Path(__file__).with_name("certificates.json").read_text())
    assert sorted(len(row["survivals"]) + 2 for row in records) == [5, 19, 20]
    for item in records:
        result = check_certificate(item)
        print(item["name"], result, "last true edge wedge", item["last_true_wedge"])
