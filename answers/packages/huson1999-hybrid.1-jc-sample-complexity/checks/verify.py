"""Exact checks of the caterpillar offsets and reset-channel inequalities."""

from fractions import Fraction
from itertools import product
from random import Random


def position(n, leaf):
    return min(max(leaf - 1, 0), n - 3)


def pendant(n, leaf):
    return 3 if leaf < 2 or leaf >= n - 2 else 1


def distance(n, a, b):
    if a == b:
        return 0
    return pendant(n, a) + abs(position(n, a) - position(n, b)) + pendant(n, b)


def check_row_offsets():
    rng = Random(631)
    for n in range(8, 301):
        assert max(distance(n, i, j) for i in range(n) for j in (0, n - 1)) == n + 3
        assert distance(n, 0, 1) == distance(n, n - 2, n - 1) == 6
        assert distance(n, 2, 3) == distance(n, n - 4, n - 3) == 3
        assert all(distance(n, i, j) == position(n, j) + offset
                   for i, offset in enumerate([4, 4, 1, 0])
                   for j in range(4, n - 2))
        scale = 17
        curve = [rng.randrange(scale + 1) for _ in range(n + 4)]
        curve[0] = 0
        for end in ([0, 1, 2, 3], [n - 1, n - 2, n - 3, n - 4]):
            rows = [sum(curve[distance(n, i, j)] for j in range(n)) for i in end]
            assert max(rows) - min(rows) <= 10 * scale
            assert abs(rows[0] + rows[1] - rows[2] - rows[3]) <= 20 * scale


def check_reset():
    rng = Random(361)
    states = list(product(range(4), repeat=2))
    for _ in range(60):
        pi = [rng.randrange(7) for _ in range(4)]
        pi[0] += 1
        pi = [Fraction(x, sum(pi)) for x in pi]
        attenuation = Fraction(rng.randrange(10), 10)

        def transition(x, y):
            return attenuation * (x == y) + (1 - attenuation) / 4

        f = {x: rng.randrange(-5, 6) for x in states}
        g = {x: rng.randrange(-5, 6) for x in states}
        joint = {(x, y): pi[x[0]] * pi[x[1]] *
                 transition(x[0], y[0]) * transition(x[1], y[1])
                 for x in states for y in states}
        ef = sum(weight * f[x] for (x, y), weight in joint.items())
        eg = sum(weight * g[y] for (x, y), weight in joint.items())
        vf = sum(weight * (f[x] - ef) ** 2 for (x, y), weight in joint.items())
        vg = sum(weight * (g[y] - eg) ** 2 for (x, y), weight in joint.items())
        cov = sum(weight * (f[x] - ef) * (g[y] - eg)
                  for (x, y), weight in joint.items())
        assert cov ** 2 <= attenuation * vf * vg


if __name__ == "__main__":
    check_row_offsets()
    check_reset()
    print("Checked 293 caterpillar sizes and 60 exact two-site reset-channel witnesses.")
