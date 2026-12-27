"""Exact finite checks for ordered report and segment likelihoods."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def forward(w, b, rows):
    alpha = w
    for x in rows:
        u = [a * e for a, e in zip(alpha, x, strict=True)]
        s = sum(u)
        alpha = [b * a + (1 - b) * v * s for a, v in zip(u, w)]
    return sum(alpha)


def direct(w, b, rows):
    if not rows:
        return Q(1)
    total = Q(0)
    for path in product(range(len(w)), repeat=len(rows)):
        mass = w[path[0]]
        for i, j in zip(path, path[1:]):
            mass *= b * (i == j) + (1 - b) * w[j]
        total += mass * prod(row[i] for row, i in zip(rows, path))
    return total


def quartet(pattern, order, base, size):
    """Fair root, redraw from the uniform distribution on each edge."""
    def p(i, j):
        return base * (i == j) + (1 - base) / size

    a, b, c, d = (pattern[i] for i in order)
    return sum(p(x, a) * p(x, b) * p(x, y) * p(y, c) * p(y, d)
               for x, y in product(range(size), repeat=2)) / size


def trees():
    weights = (Q(1, 3), Q(2, 3))
    decays = (Q(4, 5), Q(1, 2))
    reports = (("X", (2, 2, 3, 3)), ("Y", (0, 0, 1, 1)),
               ("Y", (1, 1, 0, 0)), ("X", (1, 1, 1, 1)))
    scores = {}
    for tree in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
        rows = [[] for _ in reports]
        for base in decays:
            g = {y: quartet(y, tree, base, 2) for y in product(range(2), repeat=4)}
            q = g[(0,) * 4] + g[(1,) * 4]
            assert sum(g.values()) == 1
            assert sum(v for y, v in g.items() if len(set(y)) > 1) + q == 1
            for u in range(4):
                for v in range(u):
                    k = 2 if tree.index(u) // 2 == tree.index(v) // 2 else 3
                    assert sum(p for y, p in g.items() if y[u] != y[v]) == (1 - base**k) / 2
            for row, (tag, x) in zip(rows, reports):
                row.append(q * quartet(x, tree, Q(3, 4), 20) if tag == "X" else g[x])
        for b in (Q(0), Q(3, 5), Q(1)):
            s = forward(weights, b, rows)
            assert s == direct(weights, b, rows)
            assert forward((Q(1),), b, [[r[0]] for r in rows]) == prod(r[0] for r in rows)
            if b == 0:
                assert s == prod(sum(v * x for v, x in zip(weights, r)) for r in rows)
            if b == Q(3, 5):
                scores[tree] = s
    assert all(scores[(0, 1, 2, 3)] > v for t, v in scores.items() if t != (0, 1, 2, 3))
    print("Quartet likelihoods at fixed parameters", scores)


def annotated():
    w = (Q(2, 5), Q(3, 5))
    b = Q(2, 3)
    decays = (Q(4, 5), Q(1, 3))
    rows = [[(1 - a**c) / 2 for a in decays] for c in (1, 3, 0, 1)]
    assert forward(w, b, [rows[1]]) > forward(w, b, [rows[0]])
    total = 0
    for word in product((0, 1), repeat=len(rows)):
        data = [[x if bit else 1 - x for x in r] for bit, r in zip(word, rows)]
        f = forward(w, b, data)
        assert f == direct(w, b, data)
        total += f
    assert total == 1


def sharp(k):
    z = [Q(i + 1, 4 * k + 2) for i in range(2 * k)]
    c = [1 / prod(x - y for y in z if y != x) for x in z]
    assert sum(c) == 0
    laws = []
    for i in range(2):
        w = [v / sum(c[i::2]) for v in c[i::2]]
        assert min(w) > 0 and sum(w) == 1
        laws.append((w, z[i::2]))
    for b in (Q(0), Q(5, 8), Q(1)):
        results = []
        for w, p in laws:
            fail = [1 - x for x in p]
            n = 2 * k - 1
            runs = [direct(w, b, [p] * j) for j in range(n + 1)]
            lag = sum(direct(w, b, [p, r, p]) for r in (p, fail))
            m = runs[1]
            if b:
                assert (lag - m * m) / (runs[2] - m * m) == b
                row = runs
                for j in range(1, n + 1):
                    assert row[1] == sum(a * x**j for a, x in zip(w, p))
                    row = [(v - (1 - b) * row[1] * runs[t]) / b
                           for t, v in enumerate(row[1:])]
            else:
                assert runs[n] == m**n
            data = {}
            for size in range(n):
                layer = {word: forward(w, b, [p if x else fail for x in word])
                         for word in product((0, 1), repeat=size)}
                assert sum(layer.values()) == 1
                data.update(layer)
            results.append((data, runs[n]))
        assert results[0][0] == results[1][0]
        assert (results[0][1] == results[1][1]) == (b == 0)


def partitions(x):
    if not x:
        yield ()
    for j in range(1, len(x) + 1):
        for rest in partitions(x[j:]):
            yield (x[:j],) + rest


def segments(x, rho):
    # A synthetic segment law with empty, short and long strings.
    laws = ({"": Q(1, 4), "a": Q(1, 4), "b": Q(1, 4), "ab": Q(1, 4)},
            {"": Q(1, 2), "a": Q(1, 8), "b": Q(1, 8), "ba": Q(1, 4)})
    w = (Q(1, 3), Q(2, 3))

    def factors(u):
        return [v * law.get(u, 0) for v, law in zip(w, laws)]

    e = sum(factors(""))
    q = (1 - rho) * e
    delta = 1 - q
    if not x:
        assert rho * e / delta == sum(rho * (1 - rho)**n * e**(n + 1) for n in range(6)) + (
            rho * e * q**6 / delta)
        return
    best = [Q(1)]
    marginal = [1 / delta]
    for t in range(1, len(x) + 1):
        edges = [(i, (rho if i == 0 else 1 - rho) * f)
                 for i in range(t) for f in factors(x[i:t])]
        best.append(max(best[i] * f for i, f in edges))
        marginal.append(sum(marginal[i] * f / delta for i, f in edges))
    target, total = Q(0), Q(0)
    for blocks in partitions(x):
        m = len(blocks)
        masses = [rho * (1 - rho)**(m - 1) * prod(path)
                  for path in product(*(factors(u) for u in blocks))]
        target = max(target, max(masses))
        total += sum(masses) / delta**(m + 1)
        bounded = sum(rho * (1 - rho)**(m + sum(gap) - 1) * e**sum(gap)
                      * prod(sum(factors(u)) for u in blocks)
                      for gap in product(range(3), repeat=m + 1))
        assert bounded == sum(masses) * ((1 - q**3) / delta)**(m + 1)
    assert best[-1] == target and marginal[-1] == total


if __name__ == "__main__":
    trees()
    annotated()
    for k in range(2, 5):
        sharp(k)
    for r in (Q(1, 5), Q(2, 3), Q(1)):
        for s in ("", "a", "ab", "bab", "abaa"):
            segments(s, r)
    print("Run inversion, short words, segmentation and empty blocks agree.")
