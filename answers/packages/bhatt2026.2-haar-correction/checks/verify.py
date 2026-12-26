#!/usr/bin/env python3
"""Exact, independent checks. This is evidence, not a proof of all n."""
from fractions import Fraction as F
from functools import cache
from math import factorial, prod
import json


@cache
def shapes(n):
    if n == 1:
        return ((),)
    result = []
    for a in range(1, n // 2 + 1):
        b = n - a
        for left in shapes(a):
            for right in shapes(b):
                if a == b and left > right:
                    continue
                result.append((left, right))
    return tuple(result)


@cache
def leaves(t):
    return 1 if not t else leaves(t[0]) + leaves(t[1])


@cache
def internals(t):
    return () if not t else (leaves(t) - 1,) + internals(t[0]) + internals(t[1])


@cache
def symmetries(t):
    return 1 if not t else symmetries(t[0]) * symmetries(t[1]) * (2 if t[0] == t[1] else 1)


def caterpillar(t):
    return not t or ((not t[0] or not t[1]) and caterpillar(t[0]) and caterpillar(t[1]))


def mass(t):
    n = leaves(t)
    ks = internals(t)
    q = F(1, prod(2 ** k - 1 for k in ks))
    p = F(2 ** (n - 1), factorial(n) * prod(ks))
    return p, q


def envelope(n):
    return F(2 ** (n - 1) * prod(2 ** j - 1 for j in range(1, n)),
             factorial(n) * factorial(n - 1))


@cache
def labelled(taxa):
    """Canonical unordered rooted binary trees, distinct leaf labels, each exactly once."""
    if len(taxa) == 1:
        return (taxa[0],)
    rest = taxa[1:]
    result = []
    for mask in range(1 << len(rest)):
        a = (taxa[0],) + tuple(x for i, x in enumerate(rest) if mask & (1 << i))
        b = tuple(x for i, x in enumerate(rest) if not mask & (1 << i))
        if not b:
            continue
        for left in labelled(a):
            for right in labelled(b):
                result.append((left, right))
    return tuple(result)


def unlabel(t):
    if isinstance(t, int):
        return ()
    a, b = unlabel(t[0]), unlabel(t[1])
    # Shape enumeration orders by subtree leaf count, then lexicographic tuple order.
    return (a, b) if (leaves(a), a) <= (leaves(b), b) else (b, a)


def moment_ratios():
    """Enclose the limiting second moment relative to caterpillar mass."""
    from math import comb
    d = [1]
    z = [0, F(2)]
    for size in range(80):
        total = sum(comb(size, a)**2 * d[a] * d[size-a] * z[a+1] * z[size-a+1]
                    for a in range(size+1))
        z.append(total / (4 * d[size]))
        d.append(d[-1] * (2**(size+1) - 1))
    assert z[2] == 1 and all(z[i] <= z[i+1] for i in range(2, 81))
    assert F(80**2, 2**40) < F(1, 2)
    assert F(81**4, 2*80**4) < F(2, 3)
    assert F("9.31069473180") < z[81]
    assert 1 / z[81] - F(6 * 80**4, 2**80) > 1 / F("9.31069473182")
    return z


def check():
    ratios_by_size = moment_ratios()
    counts = {"shape_cases": 0, "normalized_laws": 0, "maximizers": 0,
              "labelled_states": 0, "kernel_entries": 0, "time_steps": 0,
              "importance_checks": 0, "caterpillar_count_checks": 0,
              "negative_controls": 0}
    for n in range(1, 14):
        ps, qs, ratios = [], [], []
        for t in shapes(n):
            p, q = mass(t)
            multiplicity = factorial(n) // symmetries(t)
            ps.append(multiplicity * p)
            qs.append(multiplicity * q)
            w = p / q
            assert w == F(2 ** (n - 1), factorial(n)) * prod(
                F(2 ** k - 1, k) for k in internals(t))
            assert w <= envelope(n)
            assert (w == envelope(n)) == caterpillar(t)
            if caterpillar(t):
                assert p == F(2 ** (n - 1), factorial(n) * factorial(n - 1))
                counts["maximizers"] += 1
            ratios.append(w)
            counts["shape_cases"] += 1
        assert sum(ps) == sum(qs) == 1
        counts["normalized_laws"] += 2
        m = envelope(n)
        lower = F(2 ** (n * (n - 1) // 2), factorial(n) * factorial(n - 1))
        assert lower <= m
        assert sum(q * w for q, w in zip(qs, ratios)) == 1
        second = sum(q * w * w for q, w in zip(qs, ratios))
        pcat = F(2 ** (n - 1), factorial(n) * factorial(n - 1))
        assert second >= pcat * m >= pcat * lower
        if n >= 2:
            cat_count = sum(factorial(n) // symmetries(t) for t in shapes(n) if caterpillar(t))
            assert cat_count == factorial(n) // 2
            assert second == ratios_by_size[n] * cat_count * pcat * m
            assert second >= cat_count * pcat * m
            assert cat_count * pcat == F(2 ** (n - 1), 2 * factorial(n - 1))
            counts["caterpillar_count_checks"] += 1
        counts["importance_checks"] += 1
        accepts = [w / m for w in ratios]
        assert all(0 <= a <= 1 for a in accepts)
        assert sum(q * a for q, a in zip(qs, accepts)) == 1 / m
        # An artificially smaller envelope must fail at an actual maximizing topology.
        bad = m * F(999, 1000)
        assert max(ratios) / bad > 1
        counts["negative_controls"] += 1
    for n in range(2, 6):
        ts = labelled(tuple(range(n)))
        counts["labelled_states"] += len(ts)
        law = [mass(unlabel(t)) for t in ts]
        p, q = [z[0] for z in law], [z[1] for z in law]
        assert sum(p) == sum(q) == 1
        m = envelope(n)
        w = [p0 / q0 for p0, q0 in law]
        kernel = []
        for i in range(len(ts)):
            row = [q[j] * min(F(1), w[j] / w[i]) for j in range(len(ts))]
            assert all(row[j] == min(p[i] * q[j], p[j] * q[i]) / p[i]
                       for j in range(len(ts)))
            row[i] += 1 - sum(row)
            assert min(row) >= 0 and sum(row) == 1
            kernel.append(row)
            counts["kernel_entries"] += len(ts)
        for j in range(len(ts)):
            assert sum(p[i] * kernel[i][j] for i in range(len(ts))) == p[j]
        x = next(i for i, t in enumerate(ts) if caterpillar(unlabel(t)))
        cat_indices = [i for i, t in enumerate(ts) if caterpillar(unlabel(t))]
        assert len(cat_indices) == factorial(n) // 2
        assert sum(q[i] * w[i] ** 2 for i in range(len(ts))) >= m * sum(p[i] for i in cat_indices)
        counts["caterpillar_count_checks"] += 1
        dist = [F(i == x) for i in range(len(ts))]
        for time in range(6):
            c = (1 - 1 / m) ** time
            expected = [c * F(j == x) + (1 - c) * p[j] for j in range(len(ts))]
            assert dist == expected
            tv = sum(abs(dist[j] - p[j]) for j in range(len(ts))) / 2
            assert tv == (1 - p[x]) * c
            dist = [sum(dist[i] * kernel[i][j] for i in range(len(ts)))
                    for j in range(len(ts))]
            counts["time_steps"] += 1
        # Reject the false chain obtained by omitting Hastings correction.
        if n >= 4:
            assert p != q
            counts["negative_controls"] += 1
    assert envelope(4) == F(7, 6)
    print(json.dumps({"status": "passed", "second_moment_enclosure": True, **counts}, indent=2))


if __name__ == "__main__":
    check()
