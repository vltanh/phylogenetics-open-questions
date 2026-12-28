from fractions import Fraction as F
from itertools import product
from math import isclose
from neighbour import (
    mm,
    heat,
    forward,
    cells,
    directed,
    hamming,
    moment_atoms,
    annihilator,
)


def explicit(initial, U, K):
    L = mm(U, K)
    n = len(K)
    out = [F(0)] * 5
    for r, h, x, y, z in product(range(n), repeat=5):
        cell = (
            4 if x == y == z else 1 if y == z else 2 if x == z else 3 if x == y else 0
        )
        out[cell] += initial[r] * L[r][x] * U[r][h] * K[h][y] * K[h][z]
    return tuple(out)


def kernels():
    for m in (2, 3, 4):
        for M in (2, 3):
            R = [[F(i + j + 1) for j in range(m)] for i in range(m)]
            K = [[v / sum(row) for v in row] for row in R]
            U = K
            for _ in range(M):
                U = mm(U, K)
            for i in range(m):
                pi = [int(j == i) for j in range(m)]
                p = forward(pi, U, K)
                assert p == explicit(pi, U, K)
                B = mm(U, K)
                gap = sum(
                    U[i][h] * sum((K[h][v] - B[i][v]) ** 2 for v in range(m))
                    for h in range(m)
                )
                assert gap == p[1] - p[2] > 0
    print("18 exact direct-kernel and conditional-variance checks")


def examples():
    R = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    p, bound = directed(R, [1, 0, 0], 2.0, 0.6)
    assert sum(p) > 1 - 1e-11 and p[1] > p[2] and bound < 1e-12
    print(
        "directed three-cycle",
        tuple(round(x, 8) for x in p),
        "analytic truncation bound",
        format(bound, ".3g"),
    )
    factors = [(2, 1.0), (3, 1.5)]
    sites = list(product(range(2), range(3)))
    # Coordinate k is exponential decay; its total jump rate is k*(m-1)/m.
    rate = 1.5
    block = [
        [
            float((a != x) + (b != y) == 1) * (0.5 / rate)
            for x, y in sites
        ]
        for a, b in sites
    ]
    p, bnd = directed(block, [1] + [0] * 5, 1.2, 0.4, rate)
    assert max(abs(x - y) for x, y in zip(p, hamming(factors, 1.2, 0.4))) < 2e-12
    print("mixed-alphabet product triples", tuple(round(x, 8) for x in p))
    fs = [(2, F(1, 2)), (3, F(1, 2)), (4, F(1, 4))]
    atoms = moment_atoms(fs)
    r = len(atoms)
    m = [sum(w * x**j for x, w in atoms.items()) for j in range(2 * r + 1)]
    P = annihilator(m)
    assert P is not None and len(P) == r + 1 and annihilator(m[:-1]) is None
    assert all(sum(c * x**j for j, c in enumerate(P)) == 0 for x in atoms)
    print(
        "moment rank",
        r,
        "from",
        len(m),
        "exact observations with coincident subset rates",
    )


def graphs():
    vertices = list(product(range(4), repeat=2))
    conn = [
        {(1, 0), (2, 0), (3, 0), (0, 1), (0, 2), (0, 3)},
        {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)},
    ]
    outputs = []
    for S in conn:
        A = [
            [int(((j - i) % 4, (z - y) % 4) in S) for j, z in vertices]
            for i, y in vertices
        ]
        sq = mm(A, A)
        assert all(
            sq[i][j] == 2 + 4 * (i == j) for i, j in product(range(16), repeat=2)
        )
        local = [i for i in range(16) if A[0][i]]
        triangles = (
            sum(A[i][j] * A[j][k] * A[i][k] for i, j, k in product(local, repeat=3))
            // 6
        )
        outputs.append(
            (
                triangles,
                directed(
                    [[v / 6 for v in row] for row in A], [1] + [0] * 15, 1.0, 0.55
                )[0],
            )
        )
    assert outputs[0][0] == 2 and outputs[1][0] == 0
    assert all(
        isclose(x, y, abs_tol=1e-14) for x, y in zip(outputs[0][1], outputs[1][1])
    )
    print("nonisomorphic 16-state walks with identical five-cell distributions")


if __name__ == "__main__":
    kernels()
    examples()
    graphs()
