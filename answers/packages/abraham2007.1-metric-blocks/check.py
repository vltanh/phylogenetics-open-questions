"""Exact checks of the additive table, representative choice and fibre joins."""

from fractions import Fraction as F
from itertools import combinations, product


def table(s, entry):
    return {(a, b): entry(a, b) for a, b in product(s, repeat=2)}


def check(s, u, d, stretch):
    for a, b in product(s, repeat=2):
        assert d[a, b] <= u[a, b] <= stretch * d[a, b]
        assert u[a, b] == u[b, a]
    for a, b, c, e in product(s, repeat=4):
        assert u[a, b] + u[c, e] <= max(u[a, c] + u[b, e], u[a, e] + u[b, c])


def additive(s, d, beta):
    z = s[0]
    g = table(s, lambda a, b: d[z, a] + d[z, b] - d[a, b])
    q = g.copy()
    for c in s:
        for a, b in product(s, repeat=2):
            q[a, b] = max(q[a, b], min(q[a, c], q[c, b]))
    error = beta * max(d[a, b] for a, b in product(s, repeat=2))
    assert all(g[p] <= q[p] <= g[p] + error for p in g)
    return table(s, lambda a, b: d[z, a] + d[z, b] - q[a, b] + error * (a != b))


def pack(s, d, delta, ratio):
    f = {i: i for i in s}
    radius = F(0)
    while True:
        t = sorted(set(f.values()))
        assert len(t) >= 2
        cut = max(delta, ratio * radius)
        pair = next(((a, b) for a, b in combinations(t, 2) if d[a, b] < cut), None)
        if pair is None:
            return f, t
        i, j = pair
        f = {a: j if v == i else v for a, v in f.items()}
        radius += cut
        for a, b in product(s, repeat=2):
            if f[a] == f[b]:
                assert d[a, b] < radius
            else:
                assert d[a, f[a]] + d[b, f[b]] < radius


def construct(s, d, beta, ratio, spread, visits):
    if len(s) == 1:
        return {(s[0], s[0]): F(0)}
    diameter = max(d[p] for p in combinations(s, 2))
    f, t = pack(s, d, diameter / spread, ratio)
    visits.append((len(s), len(t)))
    base = additive(t, d, beta)
    cost = 1 + beta * spread
    check(t, base, d, cost)
    pieces = {}
    for i in t:
        fibre = [j for j in s if f[j] == i]
        pieces.update(construct(fibre, d, beta, ratio, spread, visits))

    def join(a, b):
        i, j = f[a], f[b]
        if i == j:
            return pieces[a, b]
        return pieces[a, i] + base[i, j] + pieces[b, j]

    u = table(s, join)
    check(s, u, d, cost * ratio / (ratio - 2))
    return u


def example(points, x, ratio):
    s = list(range(len(points)))
    n = len(s)
    h = (n - 1).bit_length()
    assert 2**h >= n
    beta = x ** (n - 1)
    eps = beta / (3 * h)
    path = table(s, lambda a, b: abs(points[a] - points[b]))
    scale = min(path[p] for p in combinations(s, 2))

    def noise(a, b):
        return eps * scale * min(abs(a-b), n-abs(a-b)) / n

    d = table(s, lambda a, b: path[a, b] + noise(a, b))
    witness = table(s, lambda a, b: (1 + eps) * path[a, b])
    for subset in combinations(s, 4):
        check(subset, witness, d, 1 + eps)
    visits = []
    u = construct(s, d, beta, ratio, (ratio + 1) ** (n-2), visits)
    if x == 0:
        check(s, additive(s, d, beta), d, F(1))
    else:
        assert ratio == 1 / x - 1
        check(s, u, d, (1 - x*x) / (1 - 3*x))
    return visits


if __name__ == "__main__":
    t = F(1, 10**9)
    nested = [F(0), t, t+t*t, F(1), 1+t, 1+t+t*t]
    flat = [F(i) for i in range(6)]
    for x in [F(0), F(1, 12)]:
        assert example(flat, x, F(11)) == [(6, 6)]
        trace = example(nested, x, F(11))
        assert trace == [(6, 2), (3, 2), (2, 2), (3, 2), (2, 2)]
    print("Exact distance bounds and four-point inequalities passed.")
