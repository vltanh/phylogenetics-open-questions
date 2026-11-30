from fractions import Fraction as F
from itertools import combinations
import random

c = [4, 4, 4, -8, -8, -8, 13, -1]
u = [
    [0, 0, 0, -2, -1, -1], [0, 0, 0, -1, -2, -1],
    [0, 0, 0, -1, -1, -2], [0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2],
]
b = [
    [600, 600, 600, 200, 400, 400], [600, 600, 600, 400, 200, 400],
    [600, 600, 600, 400, 400, 200], [600, 600, 600, 399, 599, 599],
    [600, 600, 600, 599, 399, 599], [600, 600, 600, 599, 599, 399],
    [600, 600, 600, 598, 599, 599], [600, 600, 600, 599, 599, 199],
]
b = [[F(x, 200) for x in row] for row in b]


def d(a, b):
    z = [x - y for x, y in zip(a, b)]
    return max(z) - min(z)


def quad(t):
    return sum(c[i] * c[j] * d(t[i], t[j]) for i in range(8) for j in range(8))


assert sum(c) == 0 and quad(u) == 4 and quad(b) == F(171, 100)
q = F(199, 200)
Q = sum(c[i] * c[j] * q ** d(u[i], u[j]) for i in range(8) for j in range(8))
assert Q == 2 * (q - 1) * (8 * q * q + 199 * q - 205) < 0
edges = list(combinations(range(4), 2))
for row in b:
    E = dict(zip(edges, row))
    assert min(row) > 0 and max(row) == 3
    for i, j, k in combinations(range(4), 3):
        triple = sorted([E[i, j], E[i, k], E[j, k]])
        assert triple[0] < triple[1] == triple[2]

rng = random.Random(641)
metrics = 0
comparisons = 0
for n in range(2, 31):
    for trial in range(10):
        D = [[F(0) if i == j else None for j in range(n)] for i in range(n)]
        for i, j in combinations(range(n), 2):
            D[i][j] = D[j][i] = F(rng.randint(1, 100), 7)
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    D[i][j] = min(D[i][j], D[i][k] + D[k][j])
        R = max(map(max, D))
        H = [[(R + 1) * (k + 1) + D[i][k] / 2 for k in range(n)] for i in range(n)]
        common = max(row[-1] for row in H)
        H = [[x - row[-1] + common for x in row] for row in H]
        T = [[row[j - 1] for i, j in combinations(range(n + 1), 2)] for row in H]
        for row in H:
            assert row[0] > 0 and all(x < y for x, y in zip(row, row[1:])) and row[-1] == common
        for i in range(n):
            for j in range(n):
                assert d(T[i], T[j]) == D[i][j]
                comparisons += 1
        metrics += 1

print({
    'raw_CND_quadratic': str(quad(u)),
    'binary_CND_quadratic': str(quad(b)),
    'Laplace_q': str(q),
    'kernel_quadratic': str(Q),
    'independent_metric_embeddings': metrics,
    'exact_pair_checks': comparisons,
})
