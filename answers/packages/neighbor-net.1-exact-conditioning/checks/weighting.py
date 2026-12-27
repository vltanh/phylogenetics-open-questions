"""Exact circular-split products and NNLS certificates; standard library only.

Coordinates are (i,j), 0 <= i < j < n, with interval side (i,j].
All public computations use rational arithmetic.  The reference routines
certify an existing candidate; they do not claim a faster NNLS optimizer.
"""
from fractions import Fraction as Q
from itertools import combinations


def pairs(n):
    return list(combinations(range(n), 2))


def _check(n, v):
    if n < 2 or len(v) != n * (n - 1) // 2:
        raise ValueError("n >= 2 and one coordinate per unordered taxon pair required")
    return [Q(x) for x in v]


def _prefix(matrix):
    n = len(matrix)
    p = [[Q(0) for _ in range(n + 1)] for _ in range(n + 1)]
    for i in range(n):
        for j in range(n):
            p[i + 1][j + 1] = matrix[i][j] + p[i][j + 1] + p[i + 1][j] - p[i][j]
    return p


def _rect(p, i, j, k, ell):
    """Sum in half-open rectangle [i,j) x [k,ell)."""
    return p[j][ell] - p[i][ell] - p[j][k] + p[i][k]


def split_product(n, weights):
    """A @ weights, using two rectangle sums per pair: O(n^2) arithmetic."""
    weights = _check(n, weights)
    w = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (i, j), value in zip(pairs(n), weights):
        w[i][j] = value
    prefix = _prefix(w)
    return [_rect(prefix, 0, p, p, q) + _rect(prefix, p, q, q, n)
            for p, q in pairs(n)]


def transpose_product(n, values):
    """A.T @ values in O(n^2) arithmetic."""
    values = _check(n, values)
    x = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (i, j), value in zip(pairs(n), values):
        x[i][j] = x[j][i] = value
    prefix = _prefix(x)
    return [_rect(prefix, i + 1, j + 1, 0, i + 1)
            + _rect(prefix, i + 1, j + 1, j + 1, n)
            for i, j in pairs(n)]


def inverse_product(n, distances):
    """B @ distances, the sparse four-point inverse, in O(n^2)."""
    distances = _check(n, distances)
    d = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (i, j), value in zip(pairs(n), distances):
        d[i][j] = d[j][i] = value
    return [(d[i][j] + d[(i + 1) % n][(j + 1) % n]
             - d[i][(j + 1) % n] - d[(i + 1) % n][j]) / 2
            for i, j in pairs(n)]


def inverse_transpose_product(n, values):
    """B.T @ values: four sparse updates per split, including coincidences."""
    values = _check(n, values)
    indices = pairs(n)
    out = {p: Q(0) for p in indices}
    for (i, j), value in zip(indices, values):
        for p, q, sign in [(i, j, 1), ((i + 1) % n, (j + 1) % n, 1),
                           (i, (j + 1) % n, -1), ((i + 1) % n, j, -1)]:
            if p != q:
                out[tuple(sorted((p, q)))] += sign * value / 2
    return [out[p] for p in indices]


def certificate(n, distances, weights):
    """Return an exact dual-feasible gap and safe zero-coordinate certificates.

The squared coefficient-error bound 8*gap uses the universal ||B||_2 <= 2.
The sharp constant in the paper improves it to 2*beta_n^2*gap.
Input floats, if used, denote their exact binary rational values; for exact
decimal semantics pass decimal strings or Fraction values.
"""
    distances, weights = _check(n, distances), _check(n, weights)
    if any(w < 0 for w in weights):
        raise ValueError("candidate split weights must be nonnegative")
    fitted = split_product(n, weights)
    residual = [a - d for a, d in zip(fitted, distances)]
    gradient = transpose_product(n, residual)
    s = [max(g, Q(0)) for g in gradient]
    dual = inverse_transpose_product(n, s)
    remainder = [r - y for r, y in zip(residual, dual)]
    gap = sum(t*t for t in remainder) / 2 + sum(w*t for w, t in zip(weights, s))
    assert gap >= 0
    screened = [(i, j) for (i, j), t in zip(pairs(n), s)
                if t > 0 and t*t > 2 * gap * (j-i) * (n-j+i)]
    return {"gap": gap, "objective": sum(r*r for r in residual) / 2,
            "dual": dual, "dual_gradient": s,
            "squared_fitted_error_bound": 2*gap,
            "squared_weight_error_bound": 8*gap,
            "screened_zero_splits": screened}


if __name__ == "__main__":
    import json
    example_d = [3, 5, 4, 4, 6, 3]
    candidate = [max(Q(0), x) for x in inverse_product(4, example_d)]
    result = certificate(4, example_d, candidate)
    print(json.dumps({"n": 4, "distances": example_d,
                      "candidate": [str(x) for x in candidate],
                      **{k: str(v) if isinstance(v, Q) else
                         [str(x) for x in v] for k, v in result.items()}}, indent=2))
