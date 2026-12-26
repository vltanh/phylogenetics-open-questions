"""Exact stationary pair likelihood for a binary fragment example."""

from fractions import Fraction as F
from functools import cache

RHO, R = F(1, 2), F(1, 3)
SURVIVE, DEAD = F(1, 4), F(2, 3)
U = RHO * DEAD
START = (1 - RHO) * (1 - U)
B = RHO * SURVIVE * (1 - U)
W = RHO * (1 - SURVIVE - DEAD) * (1 - U)
ODD = F(3, 8)
CLASSES = ((1, F(1, 3)), (2, F(2, 3)))
CUT = RHO * (1 - R) / (R + RHO * (1 - R))


def marginal(n):
    """Equilibrium probability of one specified binary word of length n."""
    if n == 0:
        return 1 - RHO
    return (1 - RHO) * RHO * (1 - R) * (R + RHO * (1 - R)) ** (n - 1) / 2**n


def drop_bound(n, limit):
    """Upper bound on conditional mass lost by suppressing long survivors."""
    if limit < 0:
        raise ValueError("Use a nonnegative cutoff")
    if n <= limit:
        return F(0)
    return SURVIVE * (1 - CUT)**limit * (1 + CUT * (n - limit - 1))


@cache
def tile(x, y, speed):
    """Independent binary sites for the residual lengths except the pair."""
    if len(x) == 2:
        modes = ((1, 4, 0, 1), (1, -1, 1, -3), (1, -1, -1, -3), (1, -2, 0, 5))
        pair = zip(modes[int(x, 2)], modes[int(y, 2)], (4, 22, 2, 44),
                   (0, 5, 7, 16), strict=True)
        return sum(F(a * b, d * 2**(rate * speed)) for a, b, d, rate in pair)
    stay = (1 + F(1, 2**(2 * speed))) / 2
    ans = F(1)
    for a, b in zip(x, y, strict=True):
        ans *= stay if a == b else 1 - stay
    return ans


def likelihood(x, y, limit=None):
    """Joint probability, with optional maximum length for surviving fragments."""
    if set(x + y) - {"0", "1"}:
        raise ValueError("Use binary strings")
    n, m = len(x), len(y)
    limit = min(n, m) if limit is None else min(n, m, limit)
    if limit < 0:
        raise ValueError("Use a nonnegative cutoff")
    if n == 0 or m == 0:
        z = max(n, m)
        return START if not z else START * U * (1 - R) * (R + U * (1 - R))**(z - 1) / 2**z

    def grid():
        return [[F(0)] * (m + 1) for _ in range(n + 1)]

    f, g, fx, gy, fxy = (grid() for _ in range(5))
    lengths = [F(0)] + [(1 - R) * R**(k - 1) / 2**k for k in range(1, limit + 1)]
    rows = [{}, {}, {}]
    for i in range(n + 1):
        row = rows[i % 3] = {}
        inner = rows[(i - 2) % 3]
        for j in range(m + 1):
            if i:
                fx[i][j] = ((1 - R) * f[i - 1][j] + R * fx[i - 1][j]) / 2
            if j:
                gy[i][j] = ((1 - R) * g[i][j - 1] + R * gy[i][j - 1]) / 2
                fxy[i][j] = ((1 - R) * fx[i][j - 1] + R * fxy[i][j - 1]) / 2
            matched = F(0)
            for k in range(1, min(i, j, limit) + 1):
                mix = F(0)
                for c, weight in CLASSES:
                    if k < 4:
                        a, b = x[i-k:i], y[j-k:j]
                        forward, reverse = tile(a, b, c), tile(a, b[::-1], c)
                    else:
                        left, right = x[i-k:i-k+2], x[i-2:i]
                        first, last = y[j-k:j-k+2], y[j-2:j]
                        u, v = inner[j-2, k-4, c] if k > 4 else (1, 1)
                        forward = tile(left, first, c) * u * tile(right, last, c)
                        reverse = tile(left, last[::-1], c) * v * tile(right, first[::-1], c)
                    row[j, k, c] = (forward, reverse)
                    mix += weight * ((1 - ODD) * forward + ODD * reverse)
                matched += f[i-k][j-k] * lengths[k] * mix
            base = START if i == j == 0 else 0
            g[i][j] = base + U * gy[i][j] + B * matched + W * fxy[i][j]
            f[i][j] = g[i][j] + U * fx[i][j]
    return f[n][m]
