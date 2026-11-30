"""Independent literal matrices, exact small NNLS optima, numerical spectra."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import json
import numpy as np
from weighting import (pairs, split_product, transpose_product, inverse_product,
                       inverse_transpose_product, certificate)


def literal_A(n):
    return [[int((i < p <= j) != (i < q <= j)) for i, j in pairs(n)]
            for p, q in pairs(n)]


def literal_C(n):
    c = [[0 for _ in range(n)] for _ in range(n)]
    for i in range(n):
        c[i][i] = 1
        c[i][(i+1) % n] = -1 if i+1 < n else 1
    return c


def product(a, x):
    return [sum(t*u for t, u in zip(row, x)) for row in a]


def solve(a, b):
    n = len(b)
    m = [[Q(x) for x in row] + [Q(y)] for row, y in zip(a, b)]
    for i in range(n):
        p = next((j for j in range(i, n) if m[j][i]), None)
        if p is None:
            return None
        m[i], m[p] = m[p], m[i]
        pivot = m[i][i]
        m[i] = [x / pivot for x in m[i]]
        for j in range(n):
            if j != i:
                factor = m[j][i]
                m[j] = [x-factor*y for x, y in zip(m[j], m[i])]
    return [row[-1] for row in m]


def exact_nnls(n, d):
    """Uncapped exhaustive reference for SMALL checks; not the proposed algorithm."""
    a = literal_A(n)
    m = len(a)
    for mask in range(1 << m):
        active = [i for i in range(m) if mask >> i & 1]
        gram = [[sum(row[i]*row[j] for row in a) for j in active] for i in active]
        rhs = [sum(row[i]*dk for row, dk in zip(a, d)) for i in active]
        ans = solve(gram, rhs)
        if ans is None or any(x < 0 for x in ans):
            continue
        w = [Q(0)] * m
        for i, x in zip(active, ans):
            w[i] = x
        residual = [x-y for x, y in zip(product(a, w), d)]
        grad = product(list(zip(*a)), residual)
        if all(g >= 0 and g*x == 0 for g, x in zip(grad, w)):
            return w
    raise AssertionError("invertible NNLS has an optimum")


def run():
    rng = Random(20261129)
    totals = {"exact_matrix_entries": 0, "matrix_product_vectors": 0,
              "spectral_coordinates": 0, "nnls_fixtures": 0,
              "certified_candidates": 0, "screened_coordinates": 0}
    for n in range(2, 17):
        ids = pairs(n)
        m = len(ids)
        a = np.array(literal_A(n), dtype=np.int64)
        c = literal_C(n)
        twice_b = np.array([[c[i][p]*c[j][q]-c[i][q]*c[j][p]
                             for p, q in ids] for i, j in ids], dtype=np.int64)
        assert np.array_equal(twice_b @ a, 2*np.eye(m, dtype=np.int64))
        assert np.array_equal(a @ twice_b, 2*np.eye(m, dtype=np.int64))
        totals["exact_matrix_entries"] += 2*m*m
        for _ in range(3):
            v = [Q(rng.randint(-9, 9), rng.randint(1, 5)) for _ in ids]
            assert split_product(n, v) == product(a.tolist(), v)
            assert transpose_product(n, v) == product(a.T.tolist(), v)
            bvec = [t/2 for t in product(twice_b.tolist(), v)]
            assert inverse_product(n, v) == bvec
            assert inverse_transpose_product(n, v) == [t/2 for t in product(twice_b.T.tolist(), v)]
            assert inverse_product(n, split_product(n, v)) == v
            totals["matrix_product_vectors"] += 5
        singular = np.linalg.svd(a.astype(float), compute_uv=False)
        small = [2*np.sin((2*k+1)*np.pi/(2*n)) for k in range(n)]
        expected = sorted([2/(small[k]*small[l]) for k, l in ids], reverse=True)
        assert np.allclose(singular, expected, rtol=2e-12, atol=2e-12)
        alpha = 1-np.cos(np.pi/n)
        beta = 1+np.cos(np.pi/n) if n % 2 == 0 else 2*np.cos(np.pi/n)
        assert np.isclose(singular[0]/singular[-1], beta/alpha, rtol=2e-12)
        totals["spectral_coordinates"] += m
    for n in [2, 3, 4]:
        m = len(pairs(n))
        for _ in range(12):
            d = [Q(rng.randint(0, 12), rng.randint(1, 3)) for _ in range(m)]
            opt = exact_nnls(n, d)
            fopt = sum((x-y)**2 for x, y in zip(split_product(n, opt), d))/2
            candidates = [[max(Q(0), x) for x in inverse_product(n, d)],
                          [Q(0)]*m, opt,
                          [w+Q(rng.randint(0, 3), 10) for w in opt]]
            for w in candidates:
                cert = certificate(n, d, w)
                assert transpose_product(n, cert["dual"]) == cert["dual_gradient"]
                assert all(x >= 0 for x in cert["dual_gradient"])
                assert cert["objective"] - fopt <= cert["gap"]
                assert sum((x-y)**2 for x, y in zip(w, opt)) <= 8*cert["gap"]
                assert sum((x-y)**2 for x, y in zip(split_product(n, w), split_product(n, opt))) <= 2*cert["gap"]
                for s in cert["screened_zero_splits"]:
                    assert opt[pairs(n).index(s)] == 0
                totals["certified_candidates"] += 1
                totals["screened_coordinates"] += len(cert["screened_zero_splits"])
            assert certificate(n, d, opt)["gap"] == 0
            totals["nnls_fixtures"] += 1
    return totals


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
