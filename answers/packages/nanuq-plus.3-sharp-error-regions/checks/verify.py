"""Exact tests for paired panels, tied modes and locus-level uncertainty."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from pathlib import Path
import json
from panels import family, summary, radius, fits

states = []
for a in range(7):
    for b in range(7 - a):
        x = [F(a, 6), F(b, 6), F(6 - a - b, 6)]
        for t in range(3):
            if x[t] == max(x):
                states.append((t, x))
for (i, x), (j, y) in combinations_with_replacement(states, 2):
    table = [[int(36 * (x[a] * x[b] + y[a] * y[b])) for b in range(3)] for a in range(3)]
    n, q, d = summary(table)
    assert n == 72
    assert sum(d) == 1 - sum(F(table[a][a], n) for a in range(3))
    true_error = 1 - (x[i] + y[j]) / 2
    assert sum(d) / 2 <= true_error <= sum(d)
    for a in range(3):
        p = F((a == i) + (a == j), 2)
        miss = ((1 - x[a]) * (i == a) + (1 - y[a]) * (j == a)) / 2
        extra = (x[a] * (i != a) + y[a] * (j != a)) / 2
        assert p == q[a] + miss - extra
        assert miss / 3 + extra / 2 <= d[a]
        assert q[a] - 2 * d[a] <= p <= q[a] + 3 * d[a]
        assert 3 * miss <= 2 * p
        if 2 * d[a] <= q[a]:
            assert (q[a] + 3 * d[a]) * miss <= 3 * d[a] * p


def joint(biases):
    def pair(t):
        return t, 1 - t, F(0)
    states = [(w / 2, pair(t)) for w, t in biases] + [(F(1, 2), (0, 0, 1))]
    assert sum(w for w, x in states) == 1
    assert all(x.count(max(x)) == 1 for _, x in states)
    p = [sum(w for w, x in states if x[k] == max(x)) for k in range(3)]
    err = sum(w * (1 - max(x)) for w, x in states)
    table = [[sum(w * x[a] * x[b] for w, x in states) for a in range(3)] for b in range(3)]
    return p, err, table


p, e, t = joint([(F(1, 2), F(1, 4)), (F(1, 2), F(3, 4))])
q, f, u = joint([(F(25, 41), F(3, 10)), (F(16, 41), F(13, 16))])
assert t == u and e == F(1, 8) and f == F(21, 164)
assert p == [F(1, 4), F(1, 4), F(1, 2)] and q == [F(8, 41), F(25, 82), F(1, 2)]
for n, m, delta in product([1, 2, 7, 1000], [1, 7, 140], [F(1, 5), F(1, 2048)]):
    r = radius(n, m, delta)
    assert delta * 2 ** int(2 * n * r * r) >= m
    s = r - F(1, n)
    assert delta * 2 ** int(2 * n * s * s) < m
for a in range(7):
    for b in range(7 - a):
        p = [F(a, 6), F(b, 6), F(6 - a - b, 6)]
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            assert fits(p, p, i, F(1, 2)) == (p[j] == p[k])
            assert fits(p, p, i, F(1, 3)) == (p[j] == p[k] <= p[i])
samples = json.loads(Path(__file__).with_name("panels.json").read_text())
out = family(samples, "1/20")
assert out["uniform"]["star"]
assert out["resolved"]["tree"] == [0] and not out["resolved"]["star"]
assert not out["distinct"]["cut"] and not out["distinct"]["tree"]
assert out["missing"]["row_caps"][2] == F(2, 3)
assert out["incompatible"]["inconsistent"] and "star" not in out["incompatible"]
for bad in ([], [[0] * 3] * 3, [[0, 0, -1]] * 3, [[0.2, 0, 0]] * 3, [[True, 0, 0]] * 3):
    try:
        summary(bad)
    except ValueError:
        continue
    raise AssertionError("malformed table accepted")
print("Paired quartet tests passed")
