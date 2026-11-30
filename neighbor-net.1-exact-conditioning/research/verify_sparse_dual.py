"""Exact finite checks for the parked dual-coordinate route; no Lean invocation."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import json


def mv(a, x):
    return [sum(v * w for v, w in zip(row, x)) for row in a]


def run():
    rng = Random(20261129)
    counts = {"orders": 0, "coordinate_steps": 0, "matrix_entries": 0}
    for n in range(2, 13):
        pairs = list(combinations(range(n), 2))
        m = len(pairs)
        c = [[0] * n for _ in range(n)]
        for i in range(n):
            c[i][i] = 1
            c[i][(i + 1) % n] = -1 if i + 1 < n else 1
        b = [[Q(c[i][p] * c[j][q] - c[i][q] * c[j][p], 2)
              for p, q in pairs] for i, j in pairs]
        l = [[sum(c[i][k] * c[j][k] for k in range(n))
              for j in range(n)] for i in range(n)]
        h = [[sum(b[i][k] * b[j][k] for k in range(m))
              for j in range(m)] for i in range(m)]
        for a, (i, j) in enumerate(pairs):
            assert sum(x != 0 for x in b[a]) <= 4
            assert sum(x != 0 for x in h[a]) <= 9
            adjacent = j == i + 1 or (i == 0 and j == n - 1)
            expected = Q(1) if n == 2 or not adjacent else Q(3, 4)
            assert h[a][a] == expected
            for z, (p, q) in enumerate(pairs):
                assert h[a][z] == Q(l[i][p] * l[j][q] - l[i][q] * l[j][p], 4)
                counts["matrix_entries"] += 1
        d = [Q(rng.randrange(-5, 15), rng.randrange(1, 6)) for _ in pairs]
        linear = mv(b, d)
        s = [Q(rng.randrange(4), 3) for _ in pairs]
        w = [x + y for x, y in zip(linear, mv(h, s))]

        def objective(v):
            return sum(x * y for x, y in zip(v, mv(h, v))) / 2 + sum(
                x * y for x, y in zip(linear, v))

        for step in range(20):
            i = step % m
            old = objective(s)
            new_value = max(Q(0), s[i] - w[i] / h[i][i])
            delta = new_value - s[i]
            s[i] = new_value
            w = [value + delta * h[j][i] for j, value in enumerate(w)]
            assert w == [x + y for x, y in zip(linear, mv(h, s))]
            assert s[i] >= 0 and w[i] >= 0 and s[i] * w[i] == 0
            assert old - objective(s) >= h[i][i] * delta * delta / 2
            counts["coordinate_steps"] += 1
        counts["orders"] += 1
    return counts


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
